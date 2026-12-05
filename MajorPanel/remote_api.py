# -*- coding: utf-8 -*-
"""Mobile app API for Major Enigma Panel.

No Enigma2 imports: everything here can be tested on any machine.

  * pairing store  : the receiver is identified by its MAC address (device id); the SECRET is separate and random.
                     A copy of the pairing is kept on the HDD / USB, so a new image finds it again.
  * authentication : every request is signed with HMAC-SHA256 (client id + time + nonce + body hash);
                     every answer is signed back, so the app knows it talks to the real panel.
  * router         : small JSON API (system, plugins, install / remove jobs, notifications, RAM, backup ...).
  * QR encoder     : pure Python (byte mode, versions 1-10, levels L / M) to show the pairing code on the TV.

Protocol v1 (all bodies are JSON, UTF-8):

  request headers : X-MP-Client, X-MP-Time (unix seconds), X-MP-Nonce (hex), X-MP-Sig
  X-MP-Sig        = hex(HMAC_SHA256(secret_utf8, METHOD \\n PATH?QUERY \\n TIME \\n NONCE \\n sha256hex(body)))
  response header : X-MP-RSig = hex(HMAC_SHA256(secret_utf8, NONCE \\n sha256hex(response body)))
"""
import hashlib
import hmac
import json
import os
import re
import secrets
import subprocess
import threading
import time
import uuid
from urllib.parse import parse_qs, quote, urlsplit

API_VERSION = 1
API_PORT = 8765                         # preferred port
API_PORTS = (8765, 8790, 8791, 8792, 8793, 8794)          # tried in this order when the preferred one is taken
DISCOVERY_PORTS = (8766, 8767, 8768, 8769, 8770)           # UDP: the app asks on all of them
DISCOVERY_PORT = DISCOVERY_PORTS[0]
PORT_PREF_FILE = "/etc/enigma2/majorpanel_port.txt"       # last port that worked: the phone keeps finding us
DISCOVERY_QUERY = b"MAJORPANEL?"
PAIR_FILE = "/etc/enigma2/majorpanel_pairing.json"
MIRROR_SUBDIR = "MajorPanel"
MIRROR_FILE = "pairing.json"
PAIR_TTL = 120                  # seconds a pairing code stays valid
MAX_BODY = 1024 * 1024
MAX_SKEW = 90                   # seconds of allowed clock difference
MAX_CLIENTS = 12


# ======================================================================= device identity
def get_mac():
    """MAC of the first real network interface, 'aa:bb:cc:dd:ee:ff'."""
    try:
        names = sorted(n for n in os.listdir("/sys/class/net") if n not in ("lo", "sit0") and not n.startswith(("veth", "docker")))
        for pref in ("eth0", "wlan0"):
            if pref in names:
                names.remove(pref)
                names.insert(0, pref)
        for n in names:
            with open("/sys/class/net/%s/address" % n) as f:
                mac = f.read().strip().lower()
            if re.match(r"^([0-9a-f]{2}:){5}[0-9a-f]{2}$", mac) and mac != "00:00:00:00:00:00":
                return mac
    except Exception:
        pass
    node = uuid.getnode()
    return ":".join("%02x" % ((node >> s) & 0xFF) for s in range(40, -8, -8))


def device_id(mac=None):
    return (mac or get_mac()).replace(":", "").lower()


def mirror_dirs():
    """Writable storage roots where the pairing copy is kept (survives an image change)."""
    out = []
    try:
        for name in sorted(os.listdir("/media")):
            p = os.path.join("/media", name)
            if os.path.isdir(p) and (os.path.ismount(p) or os.path.islink(p)) and os.access(p, os.W_OK):
                out.append(os.path.join(p, MIRROR_SUBDIR))
    except OSError:
        pass
    return out


# ======================================================================= ports
def load_port_pref(path=PORT_PREF_FILE):
    try:
        with open(path) as f:
            v = int(f.read().strip())
        return v if v in API_PORTS else None
    except Exception:
        return None


def save_port_pref(port, path=PORT_PREF_FILE):
    try:
        with open(path, "w") as f:
            f.write(str(int(port)))
    except Exception:
        pass


def port_candidates(pref=None):
    """The remembered port first, then the defaults. Another service may already own 8765 on the receiver."""
    out = []
    for p in ((pref,) if pref else ()) + API_PORTS:
        if p and p not in out:
            out.append(p)
    return out


def choose_port(candidates, bind):
    """bind(port) must raise when the port is taken. Returns (port, result) of the first free one, else (None, None)."""
    for p in candidates:
        try:
            return p, bind(p)
        except Exception:
            continue
    return None, None


def unique_ids(keys):
    """Plugins with the same key (same name twice in one category) get '~2', '~3'... so every id is unique."""
    seen = {}
    out = []
    for k in keys:
        n = seen.get(k, 0) + 1
        seen[k] = n
        out.append(k if n == 1 else "%s~%d" % (k, n))
    return out


# ======================================================================= pairing store
class PairingStore:
    """Paired phones: {client_id: {name, secret, created, last}} for THIS receiver (matched by device id)."""

    def __init__(self, dev_id, path=PAIR_FILE, mirrors=mirror_dirs):
        self.dev_id = dev_id
        self.path = path
        self.mirrors = mirrors
        self.lock = threading.Lock()
        self.clients = {}
        self.load()

    # ---- persistence
    def _read(self, path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and data.get("device_id") == self.dev_id and isinstance(data.get("clients"), dict):
                out = {}
                for cid, c in data["clients"].items():
                    if (isinstance(cid, str) and re.match(r"^[0-9a-f]{8,32}$", cid) and isinstance(c, dict)
                            and isinstance(c.get("secret"), str) and re.match(r"^[0-9a-f]{64}$", c["secret"])):
                        out[cid] = {"name": str(c.get("name", ""))[:40], "secret": c["secret"],
                                    "created": int(c.get("created", 0) or 0), "last": int(c.get("last", 0) or 0)}
                return out
        except Exception:
            pass
        return None

    def load(self):
        """Primary file first; if it is gone (new image) take the newest valid mirror."""
        with self.lock:
            got = self._read(self.path)
            if got is None:
                for d in self.mirrors():
                    got = self._read(os.path.join(d, MIRROR_FILE))
                    if got is not None:
                        break
            self.clients = got or {}

    def _write(self, path, payload):
        try:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            tmp = path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(payload, f)
            try:
                os.chmod(tmp, 0o600)
            except OSError:
                pass
            os.replace(tmp, path)
            return True
        except Exception:
            return False

    def save(self):
        payload = {"device_id": self.dev_id, "clients": self.clients}
        ok = self._write(self.path, payload)
        for d in self.mirrors():
            self._write(os.path.join(d, MIRROR_FILE), payload)
        return ok

    # ---- clients
    def add(self, name):
        with self.lock:
            if len(self.clients) >= MAX_CLIENTS:                       # الأقدم استخداماً يُستبدل
                oldest = min(self.clients, key=lambda k: self.clients[k]["last"] or self.clients[k]["created"])
                self.clients.pop(oldest, None)
            cid = secrets.token_hex(8)
            secret = secrets.token_hex(32)
            now = int(time.time())
            self.clients[cid] = {"name": self.clean_name(name) or "Phone", "secret": secret, "created": now, "last": now}
        self.save()
        return cid, secret

    def secret(self, cid):
        with self.lock:
            c = self.clients.get(cid)
            return c["secret"] if c else None

    def touch(self, cid):
        with self.lock:
            c = self.clients.get(cid)
            if c and time.time() - c["last"] > 60:
                c["last"] = int(time.time())
                changed = True
            else:
                changed = False
        if changed:
            self.save()

    @staticmethod
    def clean_name(name):
        name = re.sub(r"[\x00-\x1f\x7f]", " ", str(name or "")).strip()
        return re.sub(r"\s+", " ", name)[:40]

    def rename(self, cid, name):
        """The phone chooses the name shown in the panel's list of paired devices."""
        name = self.clean_name(name)
        if not name:
            return None
        with self.lock:
            c = self.clients.get(cid)
            if not c:
                return None
            c["name"] = name
        self.save()
        return name

    def revoke(self, cid):
        with self.lock:
            gone = self.clients.pop(cid, None) is not None
        if gone:
            self.save()
        return gone

    def revoke_all(self):
        with self.lock:
            n = len(self.clients)
            self.clients = {}
        self.save()
        return n

    def listing(self):
        with self.lock:
            return [{"id": k, "name": v["name"], "created": v["created"], "last": v["last"]}
                    for k, v in sorted(self.clients.items(), key=lambda kv: -kv[1]["last"])]


# ======================================================================= pairing session (code / QR)
class Pairing:
    """One open pairing at a time: a 6 digit code valid PAIR_TTL seconds, 5 wrong tries, single use."""

    def __init__(self):
        self.code = None
        self.expires = 0.0
        self.tries = 0

    def open(self, ttl=PAIR_TTL):
        self.code = "%06d" % secrets.randbelow(1000000)
        self.expires = time.time() + ttl
        self.tries = 0
        return self.code

    def close(self):
        self.code = None
        self.expires = 0.0

    def is_open(self):
        return bool(self.code) and time.time() < self.expires

    def remaining(self):
        return max(0, int(self.expires - time.time())) if self.is_open() else 0

    def check(self, code):
        """True once for the right code. Wrong code counts a try; 5 tries close the session."""
        if not self.is_open():
            return False
        if not isinstance(code, str) or not re.match(r"^\d{6}$", code):
            self.tries += 1
        elif hmac.compare_digest(code, self.code):
            self.close()
            return True
        else:
            self.tries += 1
        if self.tries >= 5:
            self.close()
        return False


def pairing_url(dev_id, host, port, code, name):
    return "majorpanel://pair?v=%d&id=%s&host=%s&port=%d&code=%s&name=%s" % (
        API_VERSION, dev_id, host, port, code, quote(name or "Receiver", safe=""))


# ======================================================================= signatures
def body_hash(body):
    return hashlib.sha256(body or b"").hexdigest()


def sign_request(secret, method, target, ts, nonce, body):
    msg = "\n".join((method.upper(), target, str(ts), nonce, body_hash(body))).encode("utf-8")
    return hmac.new(secret.encode("utf-8"), msg, hashlib.sha256).hexdigest()


def sign_response(secret, nonce, body):
    msg = ("%s\n%s" % (nonce, body_hash(body))).encode("utf-8")
    return hmac.new(secret.encode("utf-8"), msg, hashlib.sha256).hexdigest()


# ======================================================================= job runner (install / remove in a thread)
ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]|\x1b\][^\x07]*\x07|\x1b[()][A-Za-z0-9]")
MAX_JOB_LINES = 3000


class Jobs:
    """Runs shell commands in worker threads and keeps their output for polling."""

    def __init__(self):
        self.jobs = {}
        self.lock = threading.Lock()

    def start(self, cmd, label, on_done=None):
        jid = secrets.token_hex(6)
        job = {"id": jid, "label": label, "state": "running", "rc": None, "lines": [], "started": time.time()}
        with self.lock:
            for old in [k for k, v in self.jobs.items() if v["state"] != "running" and time.time() - v["started"] > 1800]:
                self.jobs.pop(old, None)
            self.jobs[jid] = job
        t = threading.Thread(target=self._run, args=(job, cmd, on_done))
        t.daemon = True
        t.start()
        return jid

    def _run(self, job, cmd, on_done):
        rc = -1
        try:
            p = subprocess.Popen(["sh", "-c", "exec 2>&1; " + cmd], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 stdin=subprocess.DEVNULL)
            partial = ""
            for chunk in iter(lambda: p.stdout.read1(4096) if hasattr(p.stdout, "read1") else p.stdout.read(4096), b""):
                text = ANSI_RE.sub("", chunk.decode("utf-8", "ignore").replace("\r\n", "\n"))
                parts = (partial + text).split("\n")
                partial = parts.pop()
                with self.lock:
                    for ln in parts:
                        ln = ln.split("\r")[-1] if "\r" in ln else ln        # شريط التقدم: آخر حالة فقط
                        job["lines"].append(ln)
                    if len(job["lines"]) > MAX_JOB_LINES:
                        del job["lines"][:len(job["lines"]) - MAX_JOB_LINES]
            if partial:
                with self.lock:
                    job["lines"].append(partial)
            rc = p.wait()
        except Exception as e:
            with self.lock:
                job["lines"].append("error: %s" % e)
        with self.lock:
            job["rc"] = rc
            job["state"] = "done" if rc == 0 else "failed"
        if on_done:
            try:
                on_done(rc)
            except Exception:
                pass

    def any_running(self):
        with self.lock:
            return any(j["state"] == "running" for j in self.jobs.values())

    def get(self, jid, since=0):
        with self.lock:
            job = self.jobs.get(jid)
            if not job:
                return None
            total = len(job["lines"])
            since = max(0, min(int(since or 0), total))
            return {"id": jid, "label": job["label"], "state": job["state"], "rc": job["rc"],
                    "lines": job["lines"][since:since + 400], "next": min(total, since + 400), "total": total}


# ======================================================================= API
class Api:
    """backend (provided by the panel) must offer: info, plugins, start_install, start_remove, job, notifications,
    delete_notifications, ram, free_ram, clean_tmp, make_backup, list_backups, restart_gui, name, version."""

    def __init__(self, store, backend):
        self.store = store
        self.backend = backend
        self.pairing = Pairing()
        self.nonces = {}
        self.pair_fails = {}
        self.lock = threading.Lock()
        self.port = API_PORT                    # set to the port that was really bound

    # ---- public bits
    def hello(self):
        b = self.backend
        return {"app": "MajorPanel", "api": API_VERSION, "id": self.store.dev_id, "name": b.name(), "version": b.version(),
                "paired": bool(self.store.clients), "pairing": self.pairing.is_open(), "port": self.port,
                "time": int(time.time())}

    # ---- helpers
    @staticmethod
    def _lower(headers):
        return dict((str(k).lower(), str(v)) for k, v in (headers or {}).items())

    def _nonce_ok(self, cid, nonce, now):
        with self.lock:
            for k in [k for k, exp in self.nonces.items() if exp < now]:
                self.nonces.pop(k, None)
            key = cid + ":" + nonce
            if key in self.nonces:
                return False
            self.nonces[key] = now + MAX_SKEW * 2
            if len(self.nonces) > 2000:
                for k in sorted(self.nonces, key=self.nonces.get)[:500]:
                    self.nonces.pop(k, None)
            return True

    def authenticate(self, method, target, h, body, now=None):
        """Returns (client_id, secret, nonce) or (None, None, error text)."""
        now = now if now is not None else time.time()
        cid, ts, nonce, sig = h.get("x-mp-client", ""), h.get("x-mp-time", ""), h.get("x-mp-nonce", ""), h.get("x-mp-sig", "")
        if not (cid and ts and nonce and sig) or not re.match(r"^[0-9a-f]{16,64}$", nonce):
            return None, None, "missing credentials"
        try:
            ts_i = int(ts)
        except ValueError:
            return None, None, "bad time"
        if abs(now - ts_i) > MAX_SKEW:
            return None, None, "clock difference too large"
        secret = self.store.secret(cid)
        if not secret:
            return None, None, "unknown client"
        want = sign_request(secret, method, target, ts_i, nonce, body)
        if not hmac.compare_digest(want, sig.lower()):
            return None, None, "bad signature"
        if not self._nonce_ok(cid, nonce, now):
            return None, None, "replayed request"
        self.store.touch(cid)
        return cid, secret, nonce

    # ---- entry point
    def handle(self, method, target, headers, body, ip="", now=None):
        """-> (status, body bytes, extra headers). Never raises."""
        try:
            return self._handle(method.upper(), target, self._lower(headers), body or b"", ip, now)
        except Exception as e:                                   # لا نكشف تفاصيل داخلية
            return self._json(500, {"error": "internal error"}, None, None)

    def _json(self, status, obj, secret, nonce):
        raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        hdr = {"Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store"}
        if secret and nonce:
            hdr["X-MP-RSig"] = sign_response(secret, nonce, raw)
        return status, raw, hdr

    def _handle(self, method, target, h, body, ip, now):
        if len(body) > MAX_BODY:
            return self._json(413, {"error": "body too large"}, None, None)
        parts = urlsplit(target)
        path = parts.path.rstrip("/") or "/"
        query = dict((k, v[0]) for k, v in parse_qs(parts.query).items())
        # ---------- open endpoints
        if method == "GET" and path == "/api/v1/hello":
            return self._json(200, self.hello(), None, None)
        if method == "POST" and path == "/api/v1/pair":
            return self._pair(body, ip, now)
        # ---------- everything else: signed
        cid, secret, nonce = self.authenticate(method, target, h, body, now)
        if cid is None:
            return self._json(401, {"error": nonce}, None, None)

        def ok(obj, status=200):
            return self._json(status, obj, secret, nonce)

        def err(msg, status=400):
            return self._json(status, {"error": msg}, secret, nonce)

        try:
            data = json.loads(body.decode("utf-8")) if body else {}
            if not isinstance(data, dict):
                return err("JSON object expected")
        except ValueError:
            return err("invalid JSON")
        b = self.backend
        if method == "GET" and path == "/api/v1/system":
            return ok(b.info())
        if method == "GET" and path == "/api/v1/plugins":
            return ok({"plugins": b.plugins(query.get("q", ""), query.get("cat", ""))})
        if method == "POST" and path in ("/api/v1/plugins/install", "/api/v1/plugins/remove"):
            key = data.get("id")
            if not isinstance(key, str) or not key:
                return err("id required")
            res = (b.start_install(key, bool(data.get("confirm"))) if path.endswith("install")
                   else b.start_remove(key))
            if "error" in res:
                res = dict(res)
                return self._json(res.pop("status", 400), res, secret, nonce)     # error + extras (e.g. warnings)
            return ok(res, 202)
        m = re.match(r"^/api/v1/jobs/([0-9a-f]{12})$", path)
        if method == "GET" and m:
            job = b.job(m.group(1), query.get("since", "0"))
            return ok(job) if job else err("job not found", 404)
        if method == "GET" and path == "/api/v1/notifications":
            return ok({"notifications": b.notifications()})
        if method == "POST" and path == "/api/v1/notifications/delete":
            ids = data.get("ids")
            if data.get("all") is True:
                ids = None
            elif not (isinstance(ids, list) and all(isinstance(x, str) for x in ids)):
                return err("ids list or all=true required")
            return ok({"deleted": b.delete_notifications(ids)})
        if method == "GET" and path == "/api/v1/ram":
            return ok(b.ram())
        if method == "POST" and path == "/api/v1/ram/free":
            return ok(b.free_ram())
        if method == "POST" and path == "/api/v1/ram/clean_tmp":
            return ok(b.clean_tmp())
        if method == "POST" and path == "/api/v1/backup":
            return ok(b.make_backup())
        if method == "GET" and path == "/api/v1/backups":
            return ok({"backups": b.list_backups()})
        if method == "POST" and path == "/api/v1/gui/restart":
            b.restart_gui()
            return ok({"restarting": True})
        if method == "GET" and path == "/api/v1/clients":
            return ok({"clients": self.store.listing(), "me": cid})
        if method == "POST" and path == "/api/v1/clients/rename":
            new = self.store.rename(cid, data.get("name"))
            return ok({"name": new}) if new else err("name required")
        if method == "POST" and path == "/api/v1/clients/revoke":
            target_id = data.get("id")
            if data.get("all") is True:
                return ok({"revoked": self.store.revoke_all()})
            if isinstance(target_id, str) and self.store.revoke(target_id):
                return ok({"revoked": 1})
            return err("client not found", 404)
        return err("not found", 404)

    def _pair(self, body, ip, now):
        now = now if now is not None else time.time()
        with self.lock:                                         # 10 محاولات في الدقيقة لكل عنوان
            hist = [t for t in self.pair_fails.get(ip, []) if now - t < 60]
            if len(hist) >= 10:
                return self._json(429, {"error": "too many attempts"}, None, None)
        try:
            data = json.loads(body.decode("utf-8")) if body else {}
        except ValueError:
            data = {}
        code = data.get("code") if isinstance(data, dict) else None
        name = data.get("name") if isinstance(data, dict) else ""
        if not self.pairing.check(code):
            with self.lock:
                hist.append(now)
                self.pair_fails[ip] = hist
            return self._json(403, {"error": "invalid or expired code"}, None, None)
        cid, secret = self.store.add(name if isinstance(name, str) else "Phone")
        return self._json(200, {"device_id": self.store.dev_id, "device_name": self.backend.name(),
                                "client_id": cid, "secret": secret, "api": API_VERSION}, None, None)


# ======================================================================= discovery (UDP)
def discovery_reply(api):
    return json.dumps(api.hello(), ensure_ascii=False).encode("utf-8")


# ======================================================================= QR code (byte mode, v1-10, L / M)
# (total codewords, {level: (ec codewords per block, [(blocks, data codewords per block), ...])})
_QR_TABLE = {
    1: (26, {"L": (7, [(1, 19)]), "M": (10, [(1, 16)])}),
    2: (44, {"L": (10, [(1, 34)]), "M": (16, [(1, 28)])}),
    3: (70, {"L": (15, [(1, 55)]), "M": (26, [(1, 44)])}),
    4: (100, {"L": (20, [(1, 80)]), "M": (18, [(2, 32)])}),
    5: (134, {"L": (26, [(1, 108)]), "M": (24, [(2, 43)])}),
    6: (172, {"L": (18, [(2, 68)]), "M": (16, [(4, 27)])}),
    7: (196, {"L": (20, [(2, 78)]), "M": (18, [(4, 31)])}),
    8: (242, {"L": (24, [(2, 97)]), "M": (22, [(2, 38), (2, 39)])}),
    9: (292, {"L": (30, [(2, 116)]), "M": (22, [(3, 36), (2, 37)])}),
    10: (346, {"L": (18, [(2, 68), (2, 69)]), "M": (26, [(4, 43), (1, 44)])}),
}
_QR_ALIGN = {1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42],
             9: [6, 26, 46], 10: [6, 28, 50]}
_QR_FMT = {"L": 1, "M": 0}

_EXP = [0] * 512
_LOG = [0] * 256
_x = 1
for _i in range(255):
    _EXP[_i] = _x
    _LOG[_x] = _i
    _x <<= 1
    if _x & 0x100:
        _x ^= 0x11D
for _i in range(255, 512):
    _EXP[_i] = _EXP[_i - 255]


def _gf_mul(a, b):
    return 0 if a == 0 or b == 0 else _EXP[_LOG[a] + _LOG[b]]


def _rs_generator(degree):
    poly = [1]
    for i in range(degree):
        nxt = [0] * (len(poly) + 1)
        for j, c in enumerate(poly):
            nxt[j] ^= c
            nxt[j + 1] ^= _gf_mul(c, _EXP[i])
        poly = nxt
    return poly


def _rs_remainder(data, degree):
    gen = _rs_generator(degree)
    rem = list(data) + [0] * degree
    for i in range(len(data)):
        coef = rem[i]
        if coef:
            for j in range(1, len(gen)):
                rem[i + j] ^= _gf_mul(gen[j], coef)
    return rem[len(data):]


def qr_capacity(version, level):
    ec, groups = _QR_TABLE[version][1][level]
    return sum(n * d for n, d in groups)


def qr_matrix(text, level="M"):
    """Returns the QR code as a list of rows (True = dark). Raises ValueError when the text is too long."""
    data = text.encode("utf-8")
    version = None
    for v in range(1, 11):
        cc_bits = 8 if v < 10 else 16
        if 4 + cc_bits + 8 * len(data) <= qr_capacity(v, level) * 8:
            version = v
            break
    if version is None:
        raise ValueError("text too long for the QR encoder")
    cc_bits = 8 if version < 10 else 16
    bits = []

    def put(value, n):
        for i in range(n - 1, -1, -1):
            bits.append((value >> i) & 1)
    put(0b0100, 4)
    put(len(data), cc_bits)
    for byte in data:
        put(byte, 8)
    total_data = qr_capacity(version, level)
    put(0, min(4, total_data * 8 - len(bits)))
    while len(bits) % 8:
        bits.append(0)
    cw = [int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8)]
    pad = (0xEC, 0x11)
    while len(cw) < total_data:
        cw.append(pad[(len(cw) - len(bits) // 8) % 2])
    ec_len, groups = _QR_TABLE[version][1][level]
    blocks = []
    pos = 0
    for n, dcw in groups:
        for _ in range(n):
            blocks.append(cw[pos:pos + dcw])
            pos += dcw
    ecs = [_rs_remainder(b, ec_len) for b in blocks]
    final = []
    for i in range(max(len(b) for b in blocks)):
        for b in blocks:
            if i < len(b):
                final.append(b[i])
    for i in range(ec_len):
        for e in ecs:
            final.append(e[i])
    stream = []
    for byte in final:
        for i in range(7, -1, -1):
            stream.append((byte >> i) & 1)
    stream += [0] * (7 if 2 <= version <= 6 else 0)

    size = 17 + 4 * version
    best = None
    for mask in range(8):
        modules, is_fn = _qr_build(version, size, level, mask, stream)
        score = _qr_penalty(modules, size)
        if best is None or score < best[0]:
            best = (score, modules)
    return best[1]


def _qr_build(version, size, level, mask, stream):
    mod = [[False] * size for _ in range(size)]
    fn = [[False] * size for _ in range(size)]

    def setf(x, y, dark):
        if 0 <= x < size and 0 <= y < size:
            mod[y][x] = bool(dark)
            fn[y][x] = True

    def finder(cx, cy):
        for dy in range(-4, 5):
            for dx in range(-4, 5):
                dist = max(abs(dx), abs(dy))
                setf(cx + dx, cy + dy, dist not in (2, 4))
    finder(3, 3)
    finder(size - 4, 3)
    finder(3, size - 4)
    for i in range(8, size - 8):                                  # timing: between the finder patterns only
        setf(6, i, i % 2 == 0)
        setf(i, 6, i % 2 == 0)
    centers = _QR_ALIGN[version]
    for ci, cy in enumerate(centers):
        for cj, cx in enumerate(centers):
            if (ci == 0 and cj == 0) or (ci == 0 and cj == len(centers) - 1) or (ci == len(centers) - 1 and cj == 0):
                continue
            for dy in range(-2, 3):
                for dx in range(-2, 3):
                    setf(cx + dx, cy + dy, max(abs(dx), abs(dy)) != 1)
    # format bits
    data = (_QR_FMT[level] << 3) | mask
    rem = data
    for _ in range(10):
        rem = (rem << 1) ^ ((rem >> 9) * 0x537)
    fbits = ((data << 10) | rem) ^ 0x5412

    def bit(v, i):
        return (v >> i) & 1
    for i in range(0, 6):
        setf(8, i, bit(fbits, i))
    setf(8, 7, bit(fbits, 6))
    setf(8, 8, bit(fbits, 7))
    setf(7, 8, bit(fbits, 8))
    for i in range(9, 15):
        setf(14 - i, 8, bit(fbits, i))
    for i in range(0, 8):
        setf(size - 1 - i, 8, bit(fbits, i))
    for i in range(8, 15):
        setf(8, size - 15 + i, bit(fbits, i))
    setf(8, size - 8, True)
    if version >= 7:
        rem = version
        for _ in range(12):
            rem = (rem << 1) ^ ((rem >> 11) * 0x1F25)
        vbits = (version << 12) | rem
        for i in range(18):
            a, b_ = size - 11 + i % 3, i // 3
            setf(a, b_, bit(vbits, i))
            setf(b_, a, bit(vbits, i))
    # data
    k = 0
    right = size - 1
    while right >= 1:
        if right == 6:
            right = 5
        for vert in range(size):
            for j in range(2):
                x = right - j
                upward = ((right + 1) & 2) == 0
                y = size - 1 - vert if upward else vert
                if not fn[y][x] and k < len(stream):
                    mod[y][x] = bool(stream[k])
                    k += 1
        right -= 2
    # mask
    masks = (lambda x, y: (x + y) % 2 == 0, lambda x, y: y % 2 == 0, lambda x, y: x % 3 == 0,
             lambda x, y: (x + y) % 3 == 0, lambda x, y: (x // 3 + y // 2) % 2 == 0,
             lambda x, y: x * y % 2 + x * y % 3 == 0, lambda x, y: (x * y % 2 + x * y % 3) % 2 == 0,
             lambda x, y: ((x + y) % 2 + x * y % 3) % 2 == 0)
    f = masks[mask]
    for y in range(size):
        for x in range(size):
            if not fn[y][x] and f(x, y):
                mod[y][x] = not mod[y][x]
    return mod, fn


def _qr_penalty(m, size):
    score = 0
    lines = [row for row in m] + [[m[y][x] for y in range(size)] for x in range(size)]
    pat1 = [True, False, True, True, True, False, True, False, False, False, False]
    pat2 = [False, False, False, False, True, False, True, True, True, False, True]
    for line in lines:
        run = 1
        for i in range(1, size):
            if line[i] == line[i - 1]:
                run += 1
            else:
                if run >= 5:
                    score += 3 + run - 5
                run = 1
        if run >= 5:
            score += 3 + run - 5
        for i in range(size - 10):
            seg = line[i:i + 11]
            if seg == pat1 or seg == pat2:
                score += 40
    for y in range(size - 1):
        for x in range(size - 1):
            if m[y][x] == m[y][x + 1] == m[y + 1][x] == m[y + 1][x + 1]:
                score += 3
    dark = sum(sum(1 for v in row if v) for row in m)
    score += 10 * int(abs(dark * 100 / float(size * size) - 50) / 5)
    return score


def qr_png_raw(matrix, module_px=8, quiet=4):
    """(width, height, raw) for the panel's write_png_rgba(): black modules on white, with the quiet zone."""
    n = len(matrix)
    side = (n + 2 * quiet) * module_px
    white = b"\xff\xff\xff\xff"
    black = b"\x00\x00\x00\xff"
    blank = b"\x00" + white * side
    rows = []
    for _ in range(quiet * module_px):
        rows.append(blank)
    for y in range(n):
        line = white * (quiet * module_px)
        for x in range(n):
            line += (black if matrix[y][x] else white) * module_px
        line += white * (quiet * module_px)
        rows.extend([b"\x00" + line] * module_px)
    for _ in range(quiet * module_px):
        rows.append(blank)
    return side, side, b"".join(rows)
