# -*- coding: utf-8 -*-
# ---------------------------------------------------------------------------
#  Major Enigma Panel  -  لوحة أوامر لينوكس بواجهة عصرية لـ Enigma2 (OpenATV 7.6 / 8)
#  Python 3 only.  يقرأ ملف الأوامر من GitHub ويعرضه بعرض List وبعدة ثيمات.
#  الصور المدمجة موجودة في الملف assets.py (تُحمَّل عند فتح البانل فقط).
#  V12: INSTALLED دقيق (لقطة قبل/بعد) + Uninstall، المفضلة، شارة NEW، فرز وتصفية،
#       حارس الأوامر الخطرة، وقائمة تثبيت متعدد بالتتابع في التيرمنال.
# ---------------------------------------------------------------------------
import base64
import collections
import gc
import hashlib
import glob
import json
import os
import re
import shlex
import shutil
import ssl
import struct
import subprocess
import sys
import textwrap
import threading
import time
import traceback
import zlib
from weakref import ref
from urllib.request import Request, urlopen

from enigma import (eConsoleAppContainer, eListboxPythonMultiContent, getDesktop, gFont,
                    ePoint, eSize, eTimer, RT_HALIGN_CENTER, RT_HALIGN_LEFT, RT_HALIGN_RIGHT,
                    RT_VALIGN_CENTER, RT_VALIGN_TOP)
from Components.ActionMap import ActionMap
from Components.Label import Label
from Components.MenuList import MenuList
from Components.MultiContent import MultiContentEntryPixmapAlphaBlend, MultiContentEntryText
try:
    from Components.MultiContent import MultiContentEntryProgress
except ImportError:                                       # صور قديمة بلا عنصر Progress
    MultiContentEntryProgress = None
from Components.Pixmap import Pixmap
from Plugins.Plugin import PluginDescriptor
from Screens.ChoiceBox import ChoiceBox
from Screens.MessageBox import MessageBox
from Screens.Screen import Screen
from Screens.Standby import TryQuitMainloop
from Screens.VirtualKeyBoard import VirtualKeyBoard
from skin import parseColor
from Tools.LoadPixmap import LoadPixmap
from Tools.Notifications import AddNotification
from twisted.internet.threads import deferToThread

from .lstparser import parse_commands
from . import remote_api
from .plugin_features import (MAX_PLUGIN_IMAGE_BYTES, added_plugin_keys,
                              square_frame_png, frame_png, is_newer_version, normalize_plugin_image_map,
                              plugin_key, plugin_names_by_key, validate_plugin_png)

try:
    from enigma import BT_SCALE
except ImportError:
    BT_SCALE = 0
try:
    from enigma import RT_WRAP
except ImportError:
    RT_WRAP = 0

try:    # تشغيل الأوامر على طرفية حقيقية (pty) لتظهر الخطوات مثل التيرمنال
    import codecs
    import fcntl
    import pty
    import select
    import signal
    import subprocess
    import termios
    import threading
    HAVE_PTY = True
except Exception:
    HAVE_PTY = False

# ============================ الإعدادات / SETTINGS ===========================
# كل الروابط تُبنى من هذا المتغير الواحد - لتغيير المستودع عدّل السطر التالي فقط
# (وعدّل نفس العنوان في أول installer.sh)
GITHUB_RAW = "https://raw.githubusercontent.com/major79879/Major-Enigma-Panel/refs/heads/main"
COMMANDS_URL = GITHUB_RAW + "/MP_Commands.lst"            # ملف الأوامر
PLUGIN_DIR = os.path.dirname(os.path.abspath(__file__))
TITLE = "Major Enigma Panel"
CREDIT = "By John Kamel"
# تحديث البانل نفسه (إعادة التثبيت) - ملف installer.sh موجود في جذر المستودع (خارج مجلد MajorPanel)
INSTALLER_URL = GITHUB_RAW + "/installer.sh"
PLUGIN_VERSION = "4.6"                                        # رقم إصدار هذه النسخة (يظهر V12) - غيّره مع كل إصدار
VERSION_URL = GITHUB_RAW + "/Version.txt"                    # ملف الإصدار على GitHub: يحوي رقماً فقط مثل 12
PLUGIN_IMAGES_URL = GITHUB_RAW + "/MajorPanel/pluginImages.json"
UPDATE_CMD = 'wget -q --no-check-certificate -O - "%s" | /bin/sh -s norestart' % INSTALLER_URL
SETTINGS_FILE = "/etc/enigma2/majorpanel_settings.json"      # عرض البانل + الثيم المختار
RUN_LOG = "/tmp/majorpanel_run.log"                          # سجل تشخيصي لشاشة التنفيذ
ASSET_DIR = "/tmp/majorpanel"                                # صور مؤقتة صغيرة تُحذف عند إغلاق البانل
ERROR_LOG = "/tmp/majorpanel_error.log"
FAV_FILE = "/etc/enigma2/majorpanel_favs.json"               # المفضلة (مفاتيح الأسماء فقط)
CMD_CACHE_FILE = "/etc/enigma2/majorpanel_commands.lst"      # آخر نسخة محفوظة من ملف الأوامر (تُحدَّث عند الدخول فقط)
SEEN_FILE = "/etc/enigma2/majorpanel_seen.json"              # أسماء ما رآه المستخدم (لشارة NEW) - ليست نسخة من ملف الأوامر
NEW_FILE = "/etc/enigma2/majorpanel_new.json"                # مفاتيح الإضافات الجديدة التي لم يدخل المستخدم قائمة New لرؤيتها بعد
NOTIFICATION_STATE_FILE = "/etc/enigma2/majorpanel_notifications.json"
DEFAULT_POSTER_PATH = os.path.join(PLUGIN_DIR, "poster.png")
PLUGIN_IMAGE_CACHE_PATH = os.path.join(ASSET_DIR, "plugin_image.png")
NOTIFICATION_INTERVAL_MS = 6 * 60 * 60 * 1000
NEW_CAT = "New"                                              # اسم قائمة الإضافات الجديدة (تظهر أسفل All)
AUTORAM_MODES = ("off", "low", "30min")
AUTORAM_LABELS = {"off": "Off", "low": "When low", "30min": "Every 30 min"}
DEFAULT_SETTINGS = {"view": "list", "theme": "blue_fire", "anim": False, "mainmenu": True, "splash": True,
                    "autoupdate": True, "notifications": True, "updatecheck": True, "backupdir": "", "updatealert": True,
                    "pkgrefresh": True, "autoram": "off", "remote": False}
# ============================================================================

# ---- مصدر واحد لتعريف الثيمات (يُستخدم في plugin.py وفي توليد الصور) ----
_BTN = dict(red="#F43F6E", green="#12C97F", yellow="#F4C800", blue="#2F7CFF")
_OKS = dict(ok="#34E3A0", bad="#FF4D6D", warn="#FFC53D")

THEMES = {
    "classic": dict(
        name="Night Blue", modern=False,
        bg="#0E1117", card="#161B22", card2="#1C2330", line="#30363D", text="#E6EDF3", muted="#8B949E",
        accent="#58A6FF", second="#3FB950", sel="#1F6FEB", hdr="#1F6FEB", term="#0A0D12",
        red="#DA3633", green="#238636", yellow="#9E6A03", blue="#1F6FEB",
        ok="#3FB950", bad="#F85149", warn="#D29922",
        stops=None, title_set=None, sel_key=None),
    "neon_blue": dict(
        name="Neon Blue", modern=True,
        bg="#050B1E", card="#0B1634", card2="#0E1D42", line="#1D3B66", text="#E8F1FF", muted="#7F95B8",
        accent="#19D3FF", second="#34E3A0", sel="#0D4C8C", hdr="#19D3FF", term="#030816",
        stops=((25, 211, 255), (47, 124, 255), (139, 92, 255), (224, 61, 255), (255, 79, 163)),
        title_set="cool", sel_key="neon_blue",
        fill=((9, 44, 96), (15, 74, 136)), border=(25, 211, 255), **_BTN, **_OKS),
    "orange": dict(
        name="Orange & Black", modern=True,
        bg="#0A0604", card="#170F0A", card2="#22160E", line="#4A2F18", text="#FFF2E3", muted="#B39578",
        accent="#FF8A1F", second="#FFC857", sel="#5A3008", hdr="#FF8A1F", term="#070402",
        stops=((255, 205, 64), (255, 150, 30), (255, 96, 40), (255, 50, 80), (230, 30, 130)),
        title_set="warm", sel_key="orange",
        fill=((64, 32, 4), (118, 62, 10)), border=(255, 138, 31), **_BTN, **_OKS),
    "yellow": dict(
        name="Dark Grey & Yellow", modern=True,
        bg="#0D0E11", card="#17191E", card2="#20232A", line="#3B3E48", text="#F6F5EE", muted="#9C9FA8",
        accent="#FFD21F", second="#FFE57A", sel="#5A4A08", hdr="#FFD21F", term="#08090B",
        stops=((255, 240, 90), (255, 210, 31), (255, 170, 30), (255, 120, 40), (255, 80, 70)),
        title_set="warm", sel_key="yellow",
        fill=((58, 48, 8), (110, 92, 12)), border=(255, 210, 31), **_BTN, **_OKS),
    "green": dict(
        name="Green & Black", modern=True,
        bg="#030A06", card="#09150F", card2="#0F1E17", line="#17392A", text="#E6FFF2", muted="#78A68E",
        accent="#2BFF88", second="#B6FF5C", sel="#0B5A33", hdr="#2BFF88", term="#020805",
        stops=((46, 255, 136), (120, 255, 100), (190, 255, 70), (255, 235, 70), (255, 140, 50)),
        title_set="green", sel_key="green",
        fill=((6, 60, 34), (10, 100, 56)), border=(43, 255, 136), **_BTN, **_OKS),
    "purple": dict(
        name="Purple & Pink", modern=True,
        bg="#08040F", card="#130A26", card2="#1B0F36", line="#33205C", text="#F3EBFF", muted="#9A86C0",
        accent="#B866FF", second="#FF6EC7", sel="#4A1A8A", hdr="#B866FF", term="#05020B",
        stops=((120, 100, 255), (184, 102, 255), (236, 80, 230), (255, 79, 163), (255, 110, 110)),
        title_set="cool", sel_key="purple",
        fill=((46, 14, 90), (86, 26, 150)), border=(184, 102, 255), **_BTN, **_OKS),
    "red": dict(
        name="Red & Black", modern=True,
        bg="#0A0406", card="#180A10", card2="#22111A", line="#45161F", text="#FFECEF", muted="#B58A93",
        accent="#FF2D55", second="#FFA3B5", sel="#7A0F28", hdr="#FF2D55", term="#070204",
        stops=((255, 150, 70), (255, 70, 60), (255, 30, 85), (230, 20, 140), (180, 30, 210)),
        title_set="warm", sel_key="red",
        fill=((86, 10, 26), (140, 16, 44)), border=(255, 45, 85), **_BTN, **_OKS),
    "aqua": dict(
        name="Aqua & Mint", modern=True,
        bg="#031013", card="#081E24", card2="#0C2A32", line="#12485A", text="#E6FFFF", muted="#7BAFB8",
        accent="#00F0D0", second="#7DFFB0", sel="#07555C", hdr="#00F0D0", term="#020C0E",
        stops=((0, 240, 208), (0, 200, 255), (90, 160, 255), (160, 120, 255), (255, 100, 200)),
        title_set="green", sel_key="aqua",
        fill=((6, 66, 72), (10, 108, 112)), border=(0, 240, 208), **_BTN, **_OKS),
    "blue_fire": dict(
        name="Blue Fire", modern=True,
        bg="#050A1C", card="#0A1430", card2="#0E1B3F", line="#223A6E", text="#EAF2FF", muted="#8397BC",
        accent="#2FA8FF", second="#FF9A3D", sel="#14346E", hdr="#2FA8FF", term="#030715",
        stops=((30, 150, 255), (90, 120, 255), (170, 100, 230), (255, 130, 90), (255, 170, 50)),
        title_set="dual", sel_key="blue_fire",
        fill=((6, 22, 60), (30, 18, 30)), border=(47, 168, 255), **_BTN, **_OKS),
    "twilight": dict(
        name="Twilight", modern=True,
        bg="#090717", card="#130F2E", card2="#1A1440", line="#342B6B", text="#F0EEFF", muted="#9490C4",
        accent="#8F86FF", second="#FFB347", sel="#2E2470", hdr="#8F86FF", term="#05040E",
        stops=((90, 120, 255), (150, 100, 255), (220, 100, 200), (255, 140, 90), (255, 190, 70)),
        title_set="dual", sel_key="twilight",
        fill=((16, 12, 52), (36, 18, 36)), border=(143, 134, 255), **_BTN, **_OKS),
    "ember_night": dict(
        name="Ember Night", modern=True,
        bg="#080A18", card="#131528", card2="#1B1D38", line="#3A3560", text="#FFF3E8", muted="#A99EB5",
        accent="#FF9F43", second="#4DB2FF", sel="#5A3410", hdr="#FF9F43", term="#04050E",
        stops=((255, 159, 67), (255, 110, 80), (200, 90, 170), (110, 110, 240), (77, 178, 255)),
        title_set="dual", sel_key="ember_night",
        fill=((38, 18, 6), (8, 20, 56)), border=(255, 159, 67), **_BTN, **_OKS),
    "ocean_sun": dict(
        name="Ocean Sunset", modern=True,
        bg="#04101A", card="#08202E", card2="#0C2B3C", line="#1A4A60", text="#E8FAFF", muted="#7FAEC0",
        accent="#1FD1C6", second="#FF8A65", sel="#0C4A5C", hdr="#1FD1C6", term="#020A10",
        stops=((31, 209, 198), (60, 150, 240), (150, 110, 240), (255, 120, 150), (255, 150, 90)),
        title_set="cool", sel_key="ocean_sun",
        fill=((4, 34, 46), (40, 18, 24)), border=(31, 209, 198), **_BTN, **_OKS),
    "aurora": dict(
        name="Aurora", modern=True,
        bg="#040F10", card="#08202A", card2="#0D2C38", line="#1C4A5C", text="#E8FFFB", muted="#7FB0B0",
        accent="#4DF0C0", second="#9B8CFF", sel="#0B4A4A", hdr="#4DF0C0", term="#020A0C",
        stops=((77, 240, 192), (60, 200, 255), (110, 150, 255), (170, 120, 255), (255, 130, 200)),
        title_set="green", sel_key="aurora",
        fill=((4, 40, 36), (24, 12, 52)), border=(77, 240, 192), **_BTN, **_OKS),
    "royal_gold": dict(
        name="Royal Gold", modern=True,
        bg="#060A18", card="#0E1630", card2="#141E40", line="#2E3A66", text="#FFF7E0", muted="#9AA3BD",
        accent="#F5C451", second="#5AA9FF", sel="#3A3010", hdr="#F5C451", term="#03060F",
        stops=((245, 196, 81), (255, 160, 60), (255, 120, 90), (120, 140, 255), (90, 170, 255)),
        title_set="warm", sel_key="royal_gold",
        fill=((8, 16, 46), (44, 34, 8)), border=(245, 196, 81), **_BTN, **_OKS),
    "sakura": dict(
        name="Sakura Neon", modern=True,
        bg="#12060E", card="#1E0C18", card2="#2A1121", line="#5A2547", text="#FFEAF4", muted="#C493AE",
        accent="#FF5FA2", second="#FFC46B", sel="#6A1F47", hdr="#FF5FA2", term="#0B0309",
        stops=((255, 95, 162), (255, 130, 140), (255, 170, 110), (255, 200, 107), (255, 226, 150)),
        title_set="warm", sel_key="sakura",
        fill=((54, 12, 36), (40, 20, 26)), border=(255, 95, 162), **_BTN, **_OKS),
    "glacier": dict(
        name="Glacier", modern=True,
        bg="#050C14", card="#0A1826", card2="#0E2236", line="#24476A", text="#EAF7FF", muted="#88A9C4",
        accent="#7DE3FF", second="#B8A6FF", sel="#124E78", hdr="#7DE3FF", term="#030811",
        stops=((125, 227, 255), (110, 190, 255), (150, 160, 255), (184, 166, 255), (220, 190, 255)),
        title_set="cool", sel_key="glacier",
        fill=((8, 38, 64), (24, 24, 56)), border=(125, 227, 255), **_BTN, **_OKS),
    "crimson_gold": dict(
        name="Crimson Gold", modern=True,
        bg="#0D0505", card="#1A0A0A", card2="#261010", line="#5A2222", text="#FFF1E6", muted="#C09A86",
        accent="#FF6A3D", second="#FFC83D", sel="#6B1D12", hdr="#FF6A3D", term="#080303",
        stops=((240, 60, 90), (255, 100, 70), (255, 150, 50), (255, 200, 61), (255, 226, 120)),
        title_set="warm", sel_key="crimson_gold",
        fill=((60, 10, 16), (52, 34, 8)), border=(240, 60, 90), **_BTN, **_OKS),
    "violet_storm": dict(
        name="Violet Storm", modern=True,
        bg="#0A0618", card="#140D2C", card2="#1B1240", line="#3C2A7A", text="#F1EBFF", muted="#A094CC",
        accent="#B26BFF", second="#4DC8FF", sel="#3A1F8A", hdr="#B26BFF", term="#06030F",
        stops=((178, 107, 255), (140, 110, 255), (90, 140, 255), (77, 200, 255), (100, 235, 230)),
        title_set="cool", sel_key="violet_storm",
        fill=((36, 14, 80), (10, 36, 72)), border=(178, 107, 255), **_BTN, **_OKS),
    "cyber_lime": dict(
        name="Cyber Lime", modern=True,
        bg="#070D06", card="#0F1A0C", card2="#162512", line="#345A22", text="#F1FFE6", muted="#98B88A",
        accent="#B6F23A", second="#3AD6C8", sel="#3E6A10", hdr="#B6F23A", term="#040803",
        stops=((182, 242, 58), (120, 230, 90), (58, 214, 200), (60, 170, 255), (110, 130, 255)),
        title_set="green", sel_key="cyber_lime",
        fill=((30, 58, 10), (8, 44, 50)), border=(182, 242, 58), **_BTN, **_OKS),
    "graphite": dict(
        name="Graphite", modern=False,
        bg="#121416", card="#1A1D21", card2="#22262B", line="#343A41", text="#E9ECEF", muted="#9AA3AD",
        accent="#4FD1C5", second="#F6AD55", sel="#2C7A7B", hdr="#2C7A7B", term="#0C0E10",
        red="#D9534F", green="#2F9E6B", yellow="#B7832F", blue="#2C7A7B",
        ok="#4FD1A1", bad="#F26D6D", warn="#E5B14A",
        stops=None, title_set=None, sel_key=None),
    "midnight_indigo": dict(
        name="Midnight Indigo", modern=False,
        bg="#0F1220", card="#171B30", card2="#1E2340", line="#343C66", text="#E6E9FB", muted="#98A0C8",
        accent="#8B9CFF", second="#7EE0B5", sel="#3A4AA8", hdr="#4C5FD5", term="#0A0D18",
        red="#D6506B", green="#2FA37A", yellow="#BE8F2E", blue="#4C5FD5",
        ok="#6EE0AE", bad="#FF6B86", warn="#E8C15A",
        stops=None, title_set=None, sel_key=None),
    "forest": dict(
        name="Forest", modern=False,
        bg="#0C1511", card="#131F19", card2="#1A2A22", line="#2B4538", text="#E4F1EA", muted="#8CAA9B",
        accent="#56D39B", second="#E6C45A", sel="#1F7A57", hdr="#1F8F63", term="#08100C",
        red="#CF4F4A", green="#2E9E62", yellow="#B8912A", blue="#2F7F9E",
        ok="#56D39B", bad="#F26B66", warn="#E6C45A",
        stops=None, title_set=None, sel_key=None),
    "warm_slate": dict(
        name="Warm Slate", modern=False,
        bg="#14161A", card="#1C2027", card2="#252A33", line="#3A414D", text="#F0EDE8", muted="#A7A39B",
        accent="#F0B445", second="#6FB7FF", sel="#8A5E12", hdr="#C98A1C", term="#0E1013",
        red="#D4524A", green="#3AA06A", yellow="#C98A1C", blue="#3C7FD0",
        ok="#5CCB8A", bad="#F0675E", warn="#F0B445",
        stops=None, title_set=None, sel_key=None),
    "rose_dusk": dict(
        name="Rose Dusk", modern=False,
        bg="#16101A", card="#1F1725", card2="#291E31", line="#433050", text="#F3E9F4", muted="#AE98B5",
        accent="#F08BB4", second="#8FD3C8", sel="#8E3A66", hdr="#B04B80", term="#0F0A13",
        red="#D9507F", green="#3BA38F", yellow="#C08B3A", blue="#7A6AD0",
        ok="#7ED9B7", bad="#FF6F9A", warn="#F2C265",
        stops=None, title_set=None, sel_key=None),
    # ---- V13: ثيمات مسطّحة هادئة (بلا توهج، تباين مريح للقراءة) ----
    "slate_calm": dict(
        name="Slate Calm", modern=False,
        bg="#171B21", card="#1F252D", card2="#272F39", line="#394352", text="#DFE5EC", muted="#9AA6B5",
        accent="#86AFDB", second="#DDBB8F", sel="#36597F", hdr="#36597F", term="#12161B",
        red="#B0504D", green="#357C57", yellow="#8F6B1E", blue="#36597F",
        ok="#7CC79B", bad="#E48080", warn="#DDB86E",
        stops=None, title_set=None, sel_key=None),
    "sage_stone": dict(
        name="Sage Stone", modern=False,
        bg="#161B18", card="#1E2521", card2="#27302B", line="#36443C", text="#DEE6E0", muted="#97A89D",
        accent="#8DC09F", second="#DCC88C", sel="#365F4B", hdr="#3F6E57", term="#111613",
        red="#B0504D", green="#357C57", yellow="#8F6B1E", blue="#386885",
        ok="#86CBA2", bad="#E48484", warn="#DCC27A",
        stops=None, title_set=None, sel_key=None),
    "mocha_cream": dict(
        name="Mocha Cream", modern=False,
        bg="#1B1816", card="#252120", card2="#2F2A28", line="#473F3A", text="#EAE2DA", muted="#AA9F94",
        accent="#D6AB7E", second="#A3BFA5", sel="#68492F", hdr="#7A5638", term="#151210",
        red="#B0504D", green="#3E7C54", yellow="#946E20", blue="#4C6F8C",
        ok="#8CCB9F", bad="#E58A82", warn="#E0B870",
        stops=None, title_set=None, sel_key=None),
    "plum_mist": dict(
        name="Plum Mist", modern=False,
        bg="#1A171F", card="#231F2B", card2="#2C2736", line="#433C54", text="#E4E0EB", muted="#A49DB3",
        accent="#B6A5DA", second="#DDB6A4", sel="#4F4379", hdr="#5F5190", term="#141218",
        red="#B0506A", green="#387D5B", yellow="#8F6B22", blue="#51579B",
        ok="#86CBA8", bad="#E78397", warn="#DEBA75",
        stops=None, title_set=None, sel_key=None),
    "sea_glass": dict(
        name="Sea Glass", modern=False,
        bg="#141B1E", card="#1B2528", card2="#233136", line="#33474D", text="#DDE7E9", muted="#91A8AD",
        accent="#7EBBBB", second="#DDB48B", sel="#2F5F66", hdr="#35707A", term="#10161A",
        red="#B0504D", green="#357D5B", yellow="#8F6C1E", blue="#33647D",
        ok="#84CBA4", bad="#E38383", warn="#DDB870",
        stops=None, title_set=None, sel_key=None),
    "terracotta": dict(
        name="Terracotta Ash", modern=False,
        bg="#1C1817", card="#262120", card2="#302A29", line="#4A4040", text="#EBE2E0", muted="#AC9E9C",
        accent="#DB9A8F", second="#9DBCB4", sel="#6C3F39", hdr="#7E4A43", term="#161211",
        red="#B04C48", green="#3E7D58", yellow="#916C1F", blue="#4B6F8A",
        ok="#8BCBA0", bad="#E58585", warn="#DFB972",
        stops=None, title_set=None, sel_key=None),
    # ---- V14: ثيمات Modern فاتحة ومريحة للعين (كتابة غامقة واضحة) ----
    "soft_sky": dict(
        name="Soft Sky Blue", modern=True, light=True,
        bg="#E6EFF9", card="#FFFFFF", card2="#F1F6FC", line="#C3D5EA", text="#12202F", muted="#52657A",
        accent="#1F66C9", second="#0E8466", sel="#CFE2F8", hdr="#1F66C9", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#12202F", selfg="#12202F", selsub="#0B4A94",
        stops=((31, 102, 201), (20, 140, 200), (20, 160, 160), (60, 170, 110), (200, 160, 40)),
        title_set=None, sel_key="soft_sky",
        fill=((214, 230, 249), (178, 208, 243)), border=(31, 102, 201)),
    "mint_breeze": dict(
        name="Mint Green", modern=True, light=True,
        bg="#E4F3EC", card="#FFFFFF", card2="#EFF9F4", line="#BADBC9", text="#10261C", muted="#4F6B5C",
        accent="#0B8A5E", second="#B5650F", sel="#C9EBD9", hdr="#0B8A5E", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#10261C", selfg="#10261C", selsub="#8A4C08",
        stops=((11, 138, 94), (20, 160, 120), (90, 170, 80), (190, 160, 40), (210, 110, 40)),
        title_set=None, sel_key="mint_breeze",
        fill=((208, 238, 222), (170, 226, 198)), border=(11, 138, 94)),
    "warm_sand": dict(
        name="Warm Sand", modern=True, light=True,
        bg="#F4ECDD", card="#FFFCF5", card2="#FAF4E8", line="#DACCB3", text="#2A1F14", muted="#6B5B48",
        accent="#B5640F", second="#2D7569", sel="#F1DDBB", hdr="#B5640F", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#2A1F14", selfg="#2A1F14", selsub="#1F5B51",
        stops=((181, 100, 15), (200, 130, 20), (190, 160, 40), (110, 150, 90), (45, 117, 105)),
        title_set=None, sel_key="warm_sand",
        fill=((244, 224, 190), (236, 204, 150)), border=(181, 100, 15)),
    "lavender": dict(
        name="Lavender", modern=True, light=True,
        bg="#EDE9F8", card="#FFFFFF", card2="#F5F2FC", line="#CDC4E6", text="#1F1636", muted="#5E5578",
        accent="#6446CC", second="#C23F8B", sel="#DCD3F6", hdr="#6446CC", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#1F1636", selfg="#1F1636", selsub="#9A2D69",
        stops=((100, 70, 204), (130, 90, 210), (180, 90, 200), (200, 80, 160), (200, 100, 100)),
        title_set=None, sel_key="lavender",
        fill=((224, 215, 247), (200, 186, 242)), border=(100, 70, 204)),
    "rose_petal": dict(
        name="Rose Petal", modern=True, light=True,
        bg="#F9EBEE", card="#FFFFFF", card2="#FDF3F5", line="#E8C6CE", text="#35151F", muted="#7A5560",
        accent="#C73566", second="#2F8585", sel="#F6D3DC", hdr="#C73566", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#35151F", selfg="#35151F", selsub="#1F6464",
        stops=((199, 53, 102), (215, 80, 110), (220, 120, 100), (190, 150, 70), (47, 133, 133)),
        title_set=None, sel_key="rose_petal",
        fill=((249, 220, 228), (242, 192, 208)), border=(199, 53, 102)),
    "aqua_pearl": dict(
        name="Aqua Pearl", modern=True, light=True,
        bg="#E3F3F4", card="#FFFFFF", card2="#EEF9FA", line="#B6D9DC", text="#0F2A2E", muted="#4C6E73",
        accent="#0A8794", second="#CB6A2B", sel="#C5E8EB", hdr="#0A8794", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#0F2A2E", selfg="#0F2A2E", selsub="#9A4C17",
        stops=((10, 135, 148), (20, 160, 170), (60, 170, 140), (180, 160, 50), (203, 106, 43)),
        title_set=None, sel_key="aqua_pearl",
        fill=((204, 236, 239), (166, 224, 229)), border=(10, 135, 148)),
    "peach_cream": dict(
        name="Peach Cream", modern=True, light=True,
        bg="#FBEEE4", card="#FFFDFA", card2="#FEF5EE", line="#EBCDB8", text="#33190D", muted="#7A5C4A",
        accent="#D45A22", second="#3E70C0", sel="#F9D9C3", hdr="#D45A22", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#33190D", selfg="#33190D", selsub="#2A5497",
        stops=((212, 90, 34), (225, 120, 50), (225, 160, 60), (150, 150, 110), (62, 112, 192)),
        title_set=None, sel_key="peach_cream",
        fill=((251, 225, 207), (246, 200, 172)), border=(212, 90, 34)),
    "cloud_grey": dict(
        name="Cloud Grey", modern=True, light=True,
        bg="#ECEFF3", card="#FFFFFF", card2="#F4F6F9", line="#CBD2DB", text="#18202B", muted="#5A6676",
        accent="#3E63A8", second="#B8681F", sel="#D5DEEC", hdr="#3E63A8", term="#10151B",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#18202B", selfg="#18202B", selsub="#8F4C12",
        stops=((62, 99, 168), (80, 120, 180), (100, 140, 170), (170, 150, 90), (184, 104, 31)),
        title_set=None, sel_key="cloud_grey",
        fill=((218, 226, 240), (192, 206, 232)), border=(62, 99, 168)),
    # ---- V14: ثيمات Classic جديدة (داكنة هادئة + فاتحة) ----
    "amber_steel": dict(
        name="Amber & Steel", modern=False, light=False,
        bg="#0D0D0F", card="#171719", card2="#1F2024", line="#36383E", text="#EDE7DB", muted="#9C978F",
        accent="#FFB000", second="#86A2BF", sel="#3E4F63", hdr="#4A5E75", term="#08080A",
        red="#C8504A", green="#35946A", yellow="#B07D12", blue="#4A6785",
        ok="#7FD19A", bad="#E5806E", warn="#F2B83A",
        stops=None, title_set=None, sel_key=None),
    "olive_cream": dict(
        name="Olive & Cream", modern=False, light=False,
        bg="#171A10", card="#212515", card2="#2B301C", line="#444B2D", text="#F4ECD2", muted="#AEAC8C",
        accent="#EEEE9A", second="#DCCB8E", sel="#4E5B2A", hdr="#66763A", term="#10130A",
        red="#B9524A", green="#5F8F3E", yellow="#A8892A", blue="#5B7F8F",
        ok="#A9D98A", bad="#E88A74", warn="#EBD27A",
        stops=None, title_set=None, sel_key=None),
    "navy_canary": dict(
        name="Navy & Canary", modern=False, light=False,
        bg="#0B1323", card="#131F35", card2="#1A2A47", line="#2F4468", text="#F3F5FB", muted="#94A3BF",
        accent="#FFEE88", second="#8FB3E6", sel="#24407A", hdr="#2E4F93", term="#070D19",
        red="#C9505E", green="#2F9B73", yellow="#B79B1C", blue="#3563B5",
        ok="#7ED8A6", bad="#F08A8A", warn="#FFE36B",
        stops=None, title_set=None, sel_key=None),
    "forest_orange": dict(
        name="Forest & Orange", modern=False, light=False,
        bg="#0D1910", card="#15251A", card2="#1D3223", line="#355642", text="#EBF3E5", muted="#94AF9B",
        accent="#FF9A3D", second="#A5D6A0", sel="#20603C", hdr="#2C7D4E", term="#08110B",
        red="#C65048", green="#2F8F5A", yellow="#B5791E", blue="#3B7D8F",
        ok="#8EDB9E", bad="#F08672", warn="#F6B04A",
        stops=None, title_set=None, sel_key=None),
    "paper_white": dict(
        name="Paper White", modern=False, light=True,
        bg="#F2F0EB", card="#FFFFFF", card2="#F8F6F2", line="#D6D0C4", text="#1F2328", muted="#626872",
        accent="#2F67B0", second="#A8680F", sel="#CBDDF3", hdr="#2F67B0", term="#10151B",
        red="#D0424F", green="#2C9468", yellow="#BF8410", blue="#2F73C9",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#1F2328", selfg="#1F2328", selsub="#8A5208",
        stops=None, title_set=None, sel_key=None),
    "sage_light": dict(
        name="Sage Light", modern=False, light=True,
        bg="#E9EFE9", card="#F8FBF7", card2="#F1F6F0", line="#C4D5C7", text="#17261D", muted="#566A5C",
        accent="#2A7551", second="#A85F18", sel="#C6E3D0", hdr="#2A7551", term="#10151B",
        red="#D0424F", green="#2C9468", yellow="#BF8410", blue="#2F73C9",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#17261D", selfg="#17261D", selsub="#8A4C0E",
        stops=None, title_set=None, sel_key=None),
    "cream_latte": dict(
        name="Cream Latte", modern=False, light=True,
        bg="#F5EDE0", card="#FFFBF3", card2="#FAF3E7", line="#DDCDB5", text="#2B2118", muted="#6C5B49",
        accent="#935428", second="#397670", sel="#EAD2B6", hdr="#935428", term="#10151B",
        red="#D0424F", green="#2C9468", yellow="#BF8410", blue="#2F73C9",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#2B2118", selfg="#2B2118", selsub="#2A5E58",
        stops=None, title_set=None, sel_key=None),
    "powder_blue": dict(
        name="Powder Blue", modern=False, light=True,
        bg="#E8EEF5", card="#F9FBFE", card2="#F1F5FA", line="#C5D3E3", text="#17202B", muted="#556579",
        accent="#33679E", second="#B5701F", sel="#C6D9EE", hdr="#33679E", term="#10151B",
        red="#D0424F", green="#2C9468", yellow="#BF8410", blue="#2F73C9",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#17202B", selfg="#17202B", selsub="#8A5212",
        stops=None, title_set=None, sel_key=None),
    "lilac_grey": dict(
        name="Lilac Grey", modern=False, light=True,
        bg="#EDEAF2", card="#FBFAFD", card2="#F4F2F8", line="#D0C9E0", text="#221D33", muted="#5F5878",
        accent="#63539F", second="#AE5473", sel="#D8D0EC", hdr="#63539F", term="#10151B",
        red="#D0424F", green="#2C9468", yellow="#BF8410", blue="#2F73C9",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#221D33", selfg="#221D33", selsub="#8A3A56",
        stops=None, title_set=None, sel_key=None),
    # ---- V15: ثيمات Dark Mode جديدة (4 Classic مسطّحة + 4 Modern نيون) ----
    "pitch_black": dict(
        name="Pitch Black", modern=False, light=False,
        bg="#0C0C0C", card="#121212", card2="#171718", line="#232324", text="#ECEFF1", muted="#8E949B",
        accent="#E8EAED", second="#8AB4F8", sel="#3F4444", hdr="#3F4444", term="#090909",
        red="#D9534F", green="#2F9E6B", yellow="#B7832F", blue="#2C7A7B",
        ok="#4FD1A1", bad="#F26D6D", warn="#E5B14A",
        stops=None, title_set=None, sel_key=None),
    "midnight_ink": dict(
        name="Midnight Ink", modern=False, light=False,
        bg="#0A0C14", card="#0F111E", card2="#141728", line="#22273F", text="#E6E9FB", muted="#98A0C8",
        accent="#9FB0FF", second="#7EE0B5", sel="#273168", hdr="#333F84", term="#07080F",
        red="#D6506B", green="#2FA37A", yellow="#BE8F2E", blue="#4C5FD5",
        ok="#6EE0AE", bad="#FF6B86", warn="#E8C15A",
        stops=None, title_set=None, sel_key=None),
    "deep_teal": dict(
        name="Deep Teal", modern=False, light=False,
        bg="#070D0D", card="#0C1313", card2="#101A1A", line="#1B2A2B", text="#E4F1EA", muted="#8CAA9B",
        accent="#4FD8C8", second="#F2C75C", sel="#13434C", hdr="#134F59", term="#050A0A",
        red="#CF4F4A", green="#2E9E62", yellow="#B8912A", blue="#2F7F9E",
        ok="#56D39B", bad="#F26B66", warn="#E6C45A",
        stops=None, title_set=None, sel_key=None),
    "espresso": dict(
        name="Espresso Dark", modern=False, light=False,
        bg="#0C0E0F", card="#111417", card2="#161A1E", line="#22282D", text="#F0EDE8", muted="#A7A39B",
        accent="#F2B05C", second="#8EC5FF", sel="#502B0E", hdr="#753F15", term="#080A0B",
        red="#D4524A", green="#3AA06A", yellow="#C98A1C", blue="#3C7FD0",
        ok="#5CCB8A", bad="#F0675E", warn="#F0B445",
        stops=None, title_set=None, sel_key=None),
    "midnight_neon": dict(
        name="Midnight Neon", modern=True, light=False,
        bg="#030710", card="#070D1D", card2="#091124", line="#122238", text="#E8F1FF", muted="#7F95B8",
        accent="#19D3FF", second="#34E3A0", sel="#0B2C4D", hdr="#19D3FF", term="#02050C",
        stops=((25, 211, 255), (47, 124, 255), (139, 92, 255), (224, 61, 255), (255, 79, 163)),
        title_set="cool", sel_key="midnight_neon",
        fill=((7, 26, 53), (12, 42, 75)), border=(25, 211, 255), **_BTN, **_OKS),
    "amoled_orchid": dict(
        name="Amoled Orchid", modern=True, light=False,
        bg="#0A030D", card="#130718", card2="#1B0A23", line="#361743", text="#F1EBFF", muted="#A094CC",
        accent="#F76BFF", second="#4D75FF", sel="#3B114C", hdr="#F76BFF", term="#060208",
        stops=((247, 107, 255), (208, 110, 255), (117, 90, 255), (77, 117, 255), (100, 177, 235)),
        title_set="cool", sel_key="amoled_orchid",
        fill=((37, 8, 44), (7, 5, 40)), border=(247, 107, 255), **_BTN, **_OKS),
    "dark_ruby": dict(
        name="Dark Ruby", modern=True, light=False,
        bg="#070304", card="#0E0607", card2="#15090B", line="#321319", text="#FFF1E6", muted="#C09A86",
        accent="#FF433D", second="#FFA13D", sel="#3B0A0E", hdr="#FF433D", term="#040202",
        stops=((240, 60, 126), (255, 70, 77), (255, 109, 50), (255, 161, 61), (255, 199, 120)),
        title_set="warm", sel_key="dark_ruby",
        fill=((33, 5, 14), (29, 14, 4)), border=(240, 60, 126), **_BTN, **_OKS),
    "matrix_green": dict(
        name="Matrix Dark", modern=True, light=False,
        bg="#030705", card="#070E0A", card2="#0A140E", line="#13321C", text="#F1FFE6", muted="#98B88A",
        accent="#41F23A", second="#3A81D6", sel="#093A0F", hdr="#41F23A", term="#020403",
        stops=((65, 242, 58), (90, 230, 149), (58, 129, 214), (73, 60, 255), (182, 110, 255)),
        title_set="green", sel_key="matrix_green",
        fill=((6, 32, 11), (4, 10, 28)), border=(65, 242, 58), **_BTN, **_OKS),
    # ---- Mandarin Cream: بطاقات كريمي مطفي + خلفية أزرق داكن + تحديد برتقالي Mandarin ----
    "mandarin_cream": dict(
        name="Mandarin Cream", modern=False, light=True,
        bg="#0F2447", card="#EFE9D8", card2="#E5DDC8", line="#C8BEA3", text="#15294A", muted="#5E6A7E",
        accent="#C96800", second="#1F4E8F", sel="#F8BC70", hdr="#F28A12", term="#0B1A33",
        red="#C9444F", green="#2C8F66", yellow="#B5780F", blue="#2F6FC0",
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#10244A", selfg="#10244A", selsub="#3A2A10",
        stops=None, title_set=None, sel_key=None, border=(214, 108, 0),
        onbg=dict(hi="#F6EFE0", text="#E9E2D0", muted="#A9B8D0", acc="#FFA83A", second="#9CC3FF", warn="#FFC266")),
    "mandarin_cream_m": dict(
        name="Mandarin Cream", modern=True, light=True,
        bg="#0F2447", card="#EFE9D8", card2="#E5DDC8", line="#C8BEA3", text="#15294A", muted="#5E6A7E",
        accent="#C96800", second="#1F4E8F", sel="#F4C27F", hdr="#E27800", term="#0B1A33",
        **_BTN,
        ok="#1E8A5A", bad="#C23A4B", warn="#A8690A",
        hi="#10244A", selfg="#10244A", selsub="#6B3A00",
        stops=((214, 108, 0), (236, 150, 30), (214, 90, 60), (48, 96, 176), (20, 52, 112)),
        title_set=None, sel_key="mandarin_cream_m",
        fill=((252, 232, 200), (244, 200, 140)), border=(214, 108, 0),
        onbg=dict(hi="#F6EFE0", text="#E9E2D0", muted="#A9B8D0", acc="#FFA83A", second="#9CC3FF", warn="#FFC266")),
    # ---- Ultra Neon: ألوان نيون مضيئة (سماوي / بنفسجي / وردي / ذهبي) على خلفية بنفسجية داكنة ----
    "ultra_neon": dict(
        name="Ultra Neon", modern=True,
        bg="#0A0620", card="#150C34", card2="#1D1245", line="#3A2A80", text="#E6F4FF", muted="#8EA2D6",
        accent="#26E6FF", second="#C78BFF", sel="#2A1B66", hdr="#26E6FF", term="#06031A",
        stops=((0, 225, 255), (80, 160, 255), (170, 100, 255), (255, 90, 200), (255, 175, 70)),
        title_set="neon", sel_key="ultra_neon",
        fill=((8, 30, 70), (60, 25, 40)), border=(38, 230, 255), **_BTN, **_OKS),
}
for _th in THEMES.values():                  # حقول اللون الإضافية (الثيمات الفاتحة تغيّرها)
    _th.setdefault("light", False)
    _th.setdefault("hi", "#FFFFFF")          # لون النص البارز (العناوين / الساعة)
    _th.setdefault("selfg", "#FFFFFF")       # لون نص الصف المحدد
    _th.setdefault("selsub", "#DDEEFF")      # لون النص الثانوي في الصف المحدد
MODERN_ORDER = ["blue_fire", "twilight", "ember_night", "ocean_sun", "aurora", "royal_gold",
                "sakura", "glacier", "crimson_gold", "violet_storm", "cyber_lime",
                "neon_blue", "orange", "yellow", "green", "purple", "red", "aqua",
                "soft_sky", "mint_breeze", "warm_sand", "lavender", "rose_petal", "aqua_pearl", "peach_cream", "cloud_grey",
                "midnight_neon", "amoled_orchid", "dark_ruby", "matrix_green", "mandarin_cream_m", "ultra_neon"]
CLASSIC_ORDER = ["classic", "graphite", "midnight_indigo", "forest", "warm_slate", "rose_dusk",
                 "slate_calm", "sage_stone", "mocha_cream", "plum_mist", "sea_glass", "terracotta",
                 "amber_steel", "olive_cream", "navy_canary", "forest_orange", "paper_white", "sage_light", "cream_latte", "powder_blue", "lilac_grey",
                 "pitch_black", "midnight_ink", "deep_teal", "espresso", "mandarin_cream"]

_state = dict(DEFAULT_SETTINGS)


def load_settings():
    """Reads theme / animation / menu settings from disk into _state and returns it."""
    data = {}
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        pass
    theme = data.get("theme", DEFAULT_SETTINGS["theme"])
    view = data.get("view", DEFAULT_SETTINGS["view"])
    _state["view"] = view if view in ("list", "grid") else DEFAULT_SETTINGS["view"]
    _state["theme"] = theme if theme in THEMES else DEFAULT_SETTINGS["theme"]
    _state["anim"] = bool(data.get("anim", DEFAULT_SETTINGS["anim"]))
    _state["mainmenu"] = bool(data.get("mainmenu", DEFAULT_SETTINGS["mainmenu"]))
    _state["splash"] = bool(data.get("splash", DEFAULT_SETTINGS["splash"]))
    _state["autoupdate"] = bool(data.get("autoupdate", DEFAULT_SETTINGS["autoupdate"]))
    _state["notifications"] = bool(data.get("notifications", DEFAULT_SETTINGS["notifications"]))
    _state["updatecheck"] = bool(data.get("updatecheck", DEFAULT_SETTINGS["updatecheck"]))
    _state["updatealert"] = bool(data.get("updatealert", DEFAULT_SETTINGS["updatealert"]))
    _state["pkgrefresh"] = bool(data.get("pkgrefresh", DEFAULT_SETTINGS["pkgrefresh"]))
    mode = data.get("autoram", "off")
    _state["autoram"] = mode if mode in AUTORAM_MODES else "off"
    _state["remote"] = bool(data.get("remote", DEFAULT_SETTINGS["remote"]))
    bdir = data.get("backupdir", "")
    _state["backupdir"] = bdir if isinstance(bdir, str) and bdir.startswith("/") else ""
    return _state


def save_settings(theme, anim=False, mainmenu=True, splash=True, view="list", autoupdate=True, notifications=True,
                  updatecheck=None, backupdir=None, updatealert=None, pkgrefresh=None, autoram=None, remote=None):
    if remote is None:
        remote = _state.get("remote", False)
    if autoram is None:
        autoram = _state.get("autoram", "off")
    if autoram not in AUTORAM_MODES:
        autoram = "off"
    if pkgrefresh is None:
        pkgrefresh = _state.get("pkgrefresh", True)
    if updatealert is None:
        updatealert = _state.get("updatealert", True)
    if updatecheck is None:
        updatecheck = _state.get("updatecheck", True)
    if backupdir is None:
        backupdir = _state.get("backupdir", "")
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump({"view": view, "theme": theme, "anim": bool(anim), "mainmenu": bool(mainmenu), "splash": bool(splash),
                       "autoupdate": bool(autoupdate), "notifications": bool(notifications),
                       "updatecheck": bool(updatecheck), "backupdir": backupdir or "",
                       "updatealert": bool(updatealert), "pkgrefresh": bool(pkgrefresh), "autoram": autoram,
                       "remote": bool(remote)}, f)
        _state["updatealert"] = bool(updatealert)
        _state["pkgrefresh"] = bool(pkgrefresh)
        _state["autoram"] = autoram
        _state["remote"] = bool(remote)
        _state["notifications"] = bool(notifications)
        _state["updatecheck"] = bool(updatecheck)
        _state["backupdir"] = backupdir or ""
        return True
    except Exception:
        return False


def menu_enabled():
    """Show the panel in the image's main Menu?  (Settings -> Main Menu)"""
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            return bool(json.load(f).get("mainmenu", True))
    except Exception:
        return DEFAULT_SETTINGS["mainmenu"]


def release_actions(actionmap):
    """Unbind an ActionMap ONLY if the framework has not already done it. A second unbind of the same
    keys while the screen below (the TV infobar) is being re-bound can leave the remote's arrow keys dead."""
    try:
        if getattr(actionmap, "execActive", False):
            actionmap.execEnd()
    except Exception as e:
        dlog_error("release_actions: %s" % e)


def safe(fn):
    """Key handler wrapper: an exception inside a key press must never break the screen (it is logged)."""
    def wrapper(*args, **kwargs):
        try:
            return fn(*args, **kwargs)
        except Exception:
            dlog_error("key handler %s failed:\n%s" % (getattr(fn, "__name__", "?"), traceback.format_exc()))
    return wrapper


def T():
    """Current theme dict."""
    return THEMES.get(_state["theme"]) or THEMES["neon_blue"]


def tc():
    t = T()
    ob = t.get("onbg") or {}                      # ألوان النص المرسوم مباشرة فوق الخلفية (خارج البطاقات)
    return dict(bg=t["bg"], card=t["card"], card2=t["card2"], line=t["line"], text=t["text"], muted=t["muted"],
                acc=t["accent"], second=t["second"], sel=t["sel"], hdr=t["hdr"], term=t["term"],
                red=t["red"], green=t["green"], yellow=t["yellow"], blue=t["blue"],
                ok=t["ok"], bad=t["bad"], warn=t["warn"],
                hi=t["hi"], selfg=t["selfg"], selsub=t["selsub"], light=t["light"],
                ohi=ob.get("hi", t["hi"]), otext=ob.get("text", t["text"]), omuted=ob.get("muted", t["muted"]),
                oacc=ob.get("acc", t["accent"]), osecond=ob.get("second", t["second"]), owarn=ob.get("warn", t["warn"]))


def selfg():
    return int(T()["selfg"].lstrip("#"), 16)


def selsub():
    return int(T()["selsub"].lstrip("#"), 16)


_W = max(getDesktop(0).size().width(), 1280)
_H = max(getDesktop(0).size().height(), 720)
SC = _W / 1920.0


def s(v):
    """Scale a 1920x1080 design value to the current desktop resolution."""
    return int(round(v * SC))


def rect(x, y, w, h):
    return 'position="%d,%d" size="%d,%d"' % (s(x), s(y), s(w), s(h))


def hexint(h):
    return int(h.lstrip("#"), 16)


def ring_hex(th):
    """'#RRGGBB' of the theme's emblem ring - used by the version number and the INSTALL / INSTALLED badge."""
    b = th.get("border")
    if b:
        return "#%02X%02X%02X" % tuple(b)
    return th["accent"]


def setColor(widget, hexcolor):
    try:
        widget.instance.setForegroundColor(parseColor(hexcolor))
    except Exception:
        pass


def dlog(msg):
    """Tiny diagnostic log (/tmp/majorpanel_run.log) - helps to debug the execution screen."""
    try:
        with open(RUN_LOG, "a", encoding="utf-8") as f:
            f.write("%s  %s\n" % (time.strftime("%H:%M:%S"), msg))
    except Exception:
        pass


# ------------------------------ تحميل البيانات ومعلومات الجهاز -----------------
def _fetch_bytes(url, timeout=20):
    ctx = ssl._create_unverified_context()      # بعض الصور بدون شهادات CA
    sep = "&" if "?" in url else "?"
    req = Request(url + sep + "t=%d" % int(time.time()),
                  headers={"User-Agent": "MajorPanel/1.0", "Cache-Control": "no-cache"})
    return urlopen(req, timeout=timeout, context=ctx).read()


def _fetch(url, timeout=20):
    return _fetch_bytes(url, timeout).decode("utf-8", "ignore")


def read_cache():
    """Saved copy of the commands file ('' when there is none or it is damaged)."""
    text = read_file(CMD_CACHE_FILE, "")
    return text if "+++" in text else ""


def write_cache(text):
    """Saves the commands file (atomic; skipped when identical, to spare the flash)."""
    try:
        if read_file(CMD_CACHE_FILE, None) == text.strip():
            return
        tmp = CMD_CACHE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(tmp, CMD_CACHE_FILE)
    except Exception as e:
        dlog_error("write_cache: %s" % e)


def load_online():
    """Runs in a worker thread. Returns (text, 'online') or raises."""
    raw = _fetch_bytes(COMMANDS_URL, timeout=8)
    text = raw.decode("utf-8", "ignore")
    if "+++" not in text:
        raise ValueError("bad file")
    write_cache(text)
    _online["ts"] = time.time()
    return text, "online"


def read_file(path, default=""):
    try:
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            return f.read().strip()
    except Exception:
        return default


def _boxinfo(*keys):
    try:
        from Components.SystemInfo import BoxInfo
    except Exception:
        return ""
    for k in keys:
        try:
            v = BoxInfo.getItem(k)
            if v:
                return str(v)
        except Exception:
            pass
    return ""


def _branding(*names):
    try:
        import boxbranding
    except Exception:
        return ""
    for n in names:
        try:
            v = getattr(boxbranding, n)()
            if v:
                return str(v)
        except Exception:
            pass
    return ""


def get_box_details():
    """Returns (display title, image info text, [ids used to find the box picture])."""
    brand = _boxinfo("displaybrand", "machinebrand", "brand") or _branding("getMachineBrand")
    name = _boxinfo("displaymodel", "machinename", "model") or _branding("getMachineName")
    build_id = (_boxinfo("machinebuild", "model") or _branding("getBoxType")
                or read_file("/proc/stb/info/boxtype") or read_file("/proc/stb/info/model"))
    if not name:
        name = build_id
    if brand and name and brand.lower() not in name.lower():
        title = "%s %s" % (brand, name)
    else:
        title = name or "Enigma2"

    distro = _boxinfo("distro") or _branding("getImageDistro") or "OpenATV"
    if distro.lower() == "openatv":
        distro = "OpenATV"
    version = _boxinfo("imageversion") or _branding("getImageVersion")
    build = _boxinfo("imagebuild") or _branding("getImageBuild")
    image = distro
    if version:
        image += " " + version
    if build:
        image += "  (build %s)" % build
    return title, image, [build_id, _boxinfo("model"), name, title]


def get_cpu():
    """CPU line: chipset / SoC (+ architecture and number of cores), e.g. 'BCM72604 | ARMv8 | 4 cores'."""
    info = read_file("/proc/cpuinfo")
    cores = len(re.findall(r"^processor\s*:", info, re.M))

    def field(*keys):
        for key in keys:
            m = re.search(r"^%s\s*:\s*(.+)$" % re.escape(key), info, re.M | re.I)
            if m and m.group(1).strip():
                return m.group(1).strip()
        return ""

    chip = _boxinfo("socfamily", "chipset") or read_file("/proc/stb/info/chipset") or field("Hardware")
    if not chip:
        model = field("cpu model")                                  # MIPS: "Broadcom BMIPS5000 V1.0"
        chip = re.sub(r"^broadcom\s+", "", model, flags=re.I)
    chip = chip.strip().upper()
    if re.match(r"^\d{4}\w*$", chip):                               # "7252S" -> "BCM7252S"
        chip = "BCM" + chip
    try:
        machine = os.uname().machine.lower()
    except Exception:
        machine = ""
    arch = {"aarch64": "ARMv8", "armv8l": "ARMv8", "armv7l": "ARMv7", "armv7": "ARMv7", "mips": "MIPS",
            "mipsel": "MIPS"}.get(machine, machine.upper())
    parts = [p for p in (chip, arch) if p]
    if cores:
        parts.append("%d core%s" % (cores, "" if cores == 1 else "s"))
    return " | ".join(parts) or "Unknown"


def png_size(path):
    try:
        with open(path, "rb") as f:
            head = f.read(24)
        if head[:8] == b"\x89PNG\r\n\x1a\n":
            return struct.unpack(">II", head[16:24])
    except Exception:
        pass
    return None


def find_box_image(ids):
    names = []
    for i in ids:
        if not i:
            continue
        for n in (i, i.lower(), i.replace(" ", "").lower(), i.replace(" ", "_").lower()):
            if n not in names:
                names.append(n)
    dirs = ["/usr/share/enigma2/receivers", "/usr/share/enigma2/boxes",
            "/usr/share/enigma2/skin_default/receivers", os.path.join(PLUGIN_DIR, "boxes")]
    try:
        from Tools.Directories import resolveFilename, SCOPE_GUISKIN
        dirs.insert(0, resolveFilename(SCOPE_GUISKIN, "receivers"))
    except Exception:
        pass
    for n in names:
        for d in dirs:
            p = os.path.join(d, n + ".png")
            if os.path.isfile(p):
                return p
    for n in names:                         # بحث أوسع داخل مجلدات السكن
        for pattern in ("/usr/share/enigma2/*/%s.png", "/usr/share/enigma2/*/*/%s.png"):
            hits = glob.glob(pattern % n)
            if hits:
                return hits[0]
    default = os.path.join(PLUGIN_DIR, "boxes", "default.png")
    return default if os.path.isfile(default) else _default_box_image()


def get_meminfo():
    """(used MB, total MB)"""
    info = {}
    for line in read_file("/proc/meminfo").splitlines():
        k, _, v = line.partition(":")
        try:
            info[k] = int(v.split()[0])
        except Exception:
            pass
    total = info.get("MemTotal", 0)
    avail = info.get("MemAvailable")
    if avail is None:
        avail = info.get("MemFree", 0) + info.get("Buffers", 0) + info.get("Cached", 0)
    return max(total - avail, 0) / 1024.0, total / 1024.0


def get_ip():
    """IPv4 address of the receiver: eth0 first, then any other active interface."""
    import socket
    try:
        import fcntl as _fcntl
        try:
            names = sorted(os.listdir("/sys/class/net"), key=lambda n: (n != "eth0", n))
        except OSError:
            names = []
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            for name in names:
                if name == "lo":
                    continue
                try:
                    raw = _fcntl.ioctl(sock.fileno(), 0x8915,                  # SIOCGIFADDR
                                       struct.pack("256s", name[:15].encode()))[20:24]
                    ip = socket.inet_ntoa(raw)
                except OSError:
                    continue
                if not ip.startswith(("127.", "0.")):
                    return ip
        finally:
            sock.close()
    except Exception:
        pass
    try:                                        # بديل: عنوان المصدر للمسار الافتراضي
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            sock.connect(("8.8.8.8", 80))       # UDP: لا يُرسل أي شيء فعلياً
            return sock.getsockname()[0]
        finally:
            sock.close()
    except Exception:
        return None


def fmt_size(nbytes):
    gb = nbytes / (1024.0 ** 3)
    if gb >= 1000:
        return "%.2f TB" % (gb / 1024.0)
    return "%d GB" % round(gb)


def fmt_pair(used, total):
    """'359 / 916 GB' (or TB) - same look as the RAM line."""
    if total / (1024.0 ** 3) >= 1000:
        return "%.2f / %.2f TB" % (used / 1024.0 ** 4, total / 1024.0 ** 4)
    return "%d / %d GB" % (round(used / 1024.0 ** 3), round(total / 1024.0 ** 3))


def get_hdd():
    """First mounted external disk (USB / SATA, /dev/sdX) or None."""
    found = []
    for line in read_file("/proc/mounts").splitlines():
        parts = line.split()
        if len(parts) >= 3 and re.match(r"^/dev/sd[a-z]+\d*$", parts[0]):
            found.append((parts[0], parts[1].replace("\\040", " "), parts[2]))
    if not found:
        return None
    dev, mount, fstype = next((m for m in found if m[1] == "/media/hdd"), found[0])
    try:
        st = os.statvfs(mount)
    except Exception:
        return None
    used = (st.f_blocks - st.f_bfree) * st.f_frsize
    free = st.f_bavail * st.f_frsize
    base = re.sub(r"\d+$", "", os.path.basename(dev))
    model = " ".join(read_file("/sys/block/%s/device/%s" % (base, k)) for k in ("vendor", "model")).strip()
    return {"mount": mount, "fstype": fstype, "used": used, "free": free,
            "total": used + free, "model": model}


# ------------------------------ الصور المدمجة --------------------------------
# assets.py كبير (صور base64): نستخرج منه فقط ما يلزم الثيم والعرض المختارين إلى /tmp،
# ثم نحذف الوحدة من الذاكرة فوراً. وعند إغلاق البانل يُحذف مجلد /tmp/majorpanel بالكامل.
_icon_cache = {}


def asset_path(name):
    return os.path.join(ASSET_DIR, name + ".png")


def pix(name):
    """Pixmap of an extracted asset (None if missing)."""
    p = asset_path(name)
    try:
        return LoadPixmap(p) if os.path.isfile(p) else None
    except Exception:
        return None


_timing_t = {"t0": 0.0}


def timing(label, reset=False):
    """Diagnostics: if the file /tmp/majorpanel_timing exists, phases are logged to the error log."""
    try:
        if not os.path.exists("/tmp/majorpanel_timing"):
            return
        now = time.time()
        if reset:
            _timing_t["t0"] = now
        dlog_error("timing  %-26s +%.2fs" % (label, now - _timing_t["t0"]))
    except Exception:
        pass


_assets_state = {"sig": None, "view": None}        # what is currently extracted in ASSET_DIR
_reopen = {}                                       # set while the panel reopens itself (view / theme change)
_online = {"ts": 0.0}                              # last successful download of the command list


def release_assets():
    """Drop the big assets module from RAM."""
    try:
        pkg = sys.modules.get(__package__)
        if pkg is not None and hasattr(pkg, "assets"):
            delattr(pkg, "assets")
        sys.modules.pop((__package__ or "") + ".assets", None)
    except Exception:
        pass
    gc.collect()


def cleanup_assets():
    _assets_state["sig"] = None
    _icon_cache.clear()
    shutil.rmtree(ASSET_DIR, ignore_errors=True)
    gc.collect()


def dlog_error(msg):
    try:
        with open(ERROR_LOG, "a", encoding="utf-8") as f:
            f.write("%s  %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg))
    except Exception:
        pass


def _put(name, data):
    with open(asset_path(name), "wb") as f:
        f.write(base64.b64decode(data))


def write_png_rgba(path, w, h, raw):
    def chunk(tag, data):
        c = struct.pack(">I", len(data)) + tag + data
        return c + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(raw, 1)) + chunk(b"IEND", b""))
    with open(path, "wb") as f:
        f.write(png)


def make_light_title(mask_b64, stops, frames):
    """Light Modern themes: the panel name is drawn as a flowing gradient made from the theme's own colours
    (no glow, which is invisible on a light card). The text shape is a small 520x84 alpha mask kept in assets.py;
    frames f00.. are written to ASSET_DIR (12 for the Animation setting, 1 otherwise)."""
    W, H = 520, 84
    raw = zlib.decompress(base64.b64decode(mask_b64))
    rows = []
    for y in range(H):
        row = raw[y * W:(y + 1) * W]
        rows.append([(x, v) for x, v in enumerate(row) if v])
    pal = [tuple(c) for c in stops] + [tuple(stops[0])]        # cyclic: the last colour flows back to the first
    n = len(pal) - 1
    for k in range(frames):
        ph = k / float(frames)
        cols = []
        for x in range(W):
            u = (((x / float(W)) + ph) % 1.0) * n
            i = min(int(u), n - 1)
            fr = u - i
            c0, c1 = pal[i], pal[i + 1]
            cols.append(bytes(int(c0[j] + (c1[j] - c0[j]) * fr) for j in range(3)))
        data = []
        for y in range(H):
            line = bytearray(W * 4)
            for x, v in rows[y]:
                o = x * 4
                line[o:o + 3] = cols[x]
                line[o + 3] = v
            data.append(b"\x00" + bytes(line))
        write_png_rgba(asset_path("f%02d" % k), W, H, b"".join(data))


BYLINE_W, BYLINE_H = 240, 44


def _gradient_mask_png(name, W, H, mask_b64, stops=None, solid=None):
    """Writes ASSET_DIR/<name>.png: the alpha mask painted with the theme gradient (stops) or one colour (solid).
    Row based: empty rows are skipped and only the columns that hold text are touched."""
    raw = zlib.decompress(base64.b64decode(mask_b64))
    rows = [raw[y * W:(y + 1) * W] for y in range(H)]
    x0, x1 = W, -1
    for row in rows:
        body = row.strip(b"\x00")
        if body:
            x0 = min(x0, len(row) - len(row.lstrip(b"\x00")))
            x1 = max(x1, len(row.rstrip(b"\x00")) - 1)
    if x1 < 0:
        x0, x1 = 0, W - 1
    cols = []
    for x in range(W):
        if stops:
            n = len(stops) - 1
            u = min(max((x - x0) / float(max(1, x1 - x0)), 0.0), 1.0) * n
            k = min(int(u), n - 1)
            fr = u - k
            c0, c1 = stops[k], stops[k + 1]
            cols.append(bytes(int(c0[q] + (c1[q] - c0[q]) * fr) for q in range(3)))
        else:
            cols.append(bytes(solid))
    empty = b"\x00" * (W * 4 + 1)
    data = []
    for row in rows:
        if not row.strip(b"\x00"):
            data.append(empty)
            continue
        line = bytearray(W * 4)
        for x in range(len(row) - len(row.lstrip(b"\x00")), len(row.rstrip(b"\x00"))):
            v = row[x]
            if v:
                o = x * 4
                line[o:o + 3] = cols[x]
                line[o + 3] = v
        data.append(b"\x00" + bytes(line))
    write_png_rgba(asset_path(name), W, H, b"".join(data))


def make_byline(mask_b64, th):
    """'By John Kamel' in a bold-italic script style. Modern: the theme gradient; Classic: the theme colour."""
    _gradient_mask_png("by_img", BYLINE_W, BYLINE_H, mask_b64, stops=th.get("stops"),
                       solid=_hex_rgb(ring_hex(th)))


def make_pill_texts(masks, th):
    """Modern themes: the words INSTALL / INSTALLED / UPDATE as images coloured with the theme gradient
    (list rows 180x44 -> pt_*_l, Grid badge 230x52 -> pt_*_g)."""
    stops = th.get("stops")
    if not stops:
        return
    sizes = {"l": (180, 44), "g": (230, 52)}
    for key, mask_b64 in masks.items():
        word, kind = key.rsplit("_", 1)
        W, H = sizes[kind]
        code = {"INSTALL": "insta", "INSTALLED": "insd", "UPDATE": "upd"}.get(word, word.lower())
        _gradient_mask_png("pt_%s_%s" % (code, kind), W, H, mask_b64, stops=stops)


def pill_text_color(th):
    """INSTALL / INSTALLED text colour in the Grid view (the pill sits on the screen background)."""
    return (th.get("onbg") or {}).get("acc") or ring_hex(th)


def prep_assets(theme_key, anim, splash=False, view="list"):
    """Extracts only the pictures needed for this theme / animation setting.
    When only the VIEW changed (List <-> Grid) the common pictures (logo, title, bars, pills, texts) are kept and only the
    view specific ones are written, which makes the switch much faster."""
    try:
        from . import assets as a
    except Exception as e:
        dlog_error("assets.py not available: %s" % e)
        return False
    ok = False
    sig = (theme_key, bool(anim))
    light = (_assets_state["sig"] == sig and _assets_state["view"] != view and os.path.isdir(ASSET_DIR))
    try:
        _icon_cache.clear()
        th = THEMES.get(theme_key) or THEMES["neon_blue"]
        if not light:
            shutil.rmtree(ASSET_DIR, ignore_errors=True)
            os.makedirs(ASSET_DIR, exist_ok=True)
            _put("logo", a.LOGO)
            if splash:
                _put("splash", a.SPLASH)
            _put("box_default", a.DEFAULT_BOX)
            if th["modern"] and th.get("light"):
                make_light_title(a.TITLE_MASK, th["stops"], 12 if anim else 1)
            if th["modern"] and not th.get("light"):
                glow = a.LOGO_GLOW
                if anim:
                    for i, g in enumerate(glow):
                        _put("lg%d" % i, g)
                else:
                    _put("lg_static", glow[min(3, len(glow) - 1)])
                fam = a.TITLE[th["title_set"]]
                _put("tglow", fam["glow"])
                for i, fr in enumerate(fam["frames"] if anim else fam["frames"][:1]):
                    _put("f%02d" % i, fr)
            seg = a.SEG[theme_key]
            _put("seg_off", seg["off"])
            for i, d_ in enumerate(seg["on"]):
                _put("seg_on%d" % i, d_)
            _put("pill", a.PILLS[theme_key]["off"])
            _put("pill_g", a.PILLS[theme_key].get("grid") or a.PILLS[theme_key]["off"])
            try:
                make_byline(a.BYLINE_MASK, th)
            except Exception as e:
                dlog_error("byline: %s" % e)
            try:
                make_pill_texts(a.PILL_TEXT, th)
            except Exception as e:
                dlog_error("pill texts: %s" % e)
        # ---- view specific pictures ----
        wanted = ("tile", "tile_bg") if view == "grid" else ("cats", "items")
        for kind, data in (a.SEL.get(theme_key) or {}).items():
            if kind in wanted:
                _put("sel_%s_%s" % (kind, theme_key), data)
        for size in ((64, 96) if view == "grid" else (48,)):
            for key, data in getattr(a, "ICONS%d" % size).items():
                _put("ic%d_%s" % (size, key), data)
        with open(asset_path("plugin_square_frame"), "wb") as f:
            cols = th.get("stops") or _hex_rgb(ring_hex(th))
            f.write(frame_png(232, 160, cols, thickness=8) if view == "grid"      # مستطيل بانر
                    else square_frame_png(120, cols, thickness=6))
        if view == "grid":
            _put("emblem", a.EMBLEM[theme_key])
        _assets_state["sig"] = sig
        _assets_state["view"] = view
        ok = True
    except Exception as e:
        _assets_state["sig"] = None
        dlog_error("prep_assets failed: %s" % e)
    del a
    release_assets()
    return ok


def _default_box_image():
    p = asset_path("box_default")
    return p if os.path.isfile(p) else None


# ------------------------------ أيقونات الأقسام ------------------------------
# الكلمة (جزء من اسم القسم، بحروف صغيرة) -> اسم الأيقونة. الترتيب مهم.
ICON_RULES = (
    ("fast", "bolt"), ("panel", "panel"), ("tool", "tools"), ("cam", "key"),
    ("audio", "audio"), ("sub", "cc"), ("epg", "epg"), ("iptv", "tv"),
    ("skin", "skin"), ("setting", "settings"), ("media", "media"),
    ("channel", "dish"), ("picon", "picon"), ("boot", "power"), ("logo", "power"),
    ("image", "disc"), ("spinner", "spinner"), ("feed", "rss"),
    ("backup", "backup"), ("restore", "restore"), ("other", "puzzle"),
)


def icon_key(cat_name):
    n = cat_name.lower()
    if n == "all":
        return "all"
    if n == "favorites":
        return "star"
    if n == "new":
        return "bolt"
    if n == "updates":
        return "spinner"
    if n.startswith("search:"):
        return "search"
    for word, icon in ICON_RULES:
        if word in n:
            return icon
    return "grid"


def get_icon(cat_name, size=48):
    """Pixmap of a category icon (48 px).
    A file icons/<name>.png next to plugin.py overrides the built-in one."""
    key = icon_key(cat_name)
    if key == "star":
        return badge_pix("star_big")
    ck = (key, size)
    if ck not in _icon_cache:
        ptr = None
        try:
            own = os.path.join(PLUGIN_DIR, "icons", key + ".png")
            ptr = LoadPixmap(own) if os.path.isfile(own) else pix("ic%d_%s" % (size, key))
        except Exception:
            ptr = None
        _icon_cache[ck] = ptr
    return _icon_cache[ck]


# ------------------------------ مساعدات الـ Skin ------------------------------
BAR_SEGS = 30


BOLD_FONT = None
BOLD_PATHS = (os.path.join(PLUGIN_DIR, "fonts", "Bold.ttf"),
              os.path.join(PLUGIN_DIR, "fonts", "DejaVuSans-Bold.ttf"),
              "/usr/share/fonts/nmsbd.ttf",
              "/usr/share/fonts/NotoSans-Bold.ttf",
              "/usr/share/fonts/LiberationSans-Bold.ttf",
              "/usr/share/fonts/DejaVuSans-Bold.ttf",
              "/usr/share/fonts/ttf-dejavu/DejaVuSans-Bold.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
              "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf")


def register_bold_font():
    """Registers a Bold font once (used for the panel name in the header). Falls back to 'Regular' if none is found."""
    global BOLD_FONT
    if BOLD_FONT is not None:
        return BOLD_FONT
    BOLD_FONT = "Regular"
    try:
        from enigma import addFont
    except Exception:
        return BOLD_FONT
    for path in BOLD_PATHS:
        if not os.path.isfile(path):
            continue
        try:
            try:
                addFont(path, "MajorBold", 100, False, 0)
            except TypeError:
                addFont(path, "MajorBold", 100, False)
            BOLD_FONT = "MajorBold"
            break
        except Exception as e:
            dlog("bold font failed (%s): %s" % (path, e))
    return BOLD_FONT


def wid(name, r, font=None, fg=None, bg=None, halign=None, valign=None, z=2, extra="", transparent=True, face="Regular"):
    a = ['<widget name="%s" %s' % (name, rect(*r))]
    if font:
        a.append('font="%s;%d"' % (face, s(font)))
    if fg:
        a.append('foregroundColor="%s"' % fg)
    a.append('backgroundColor="%s"' % (bg or T()["card"]))
    if transparent:
        a.append('transparent="1"')
    if halign:
        a.append('halign="%s"' % halign)
    if valign:
        a.append('valign="%s"' % valign)
    a.append('zPosition="%d"' % z)
    if extra:
        a.append(extra)
    return " ".join(a) + "/>"


def box(r, color, radius=0, z=0):
    return '<eLabel %s backgroundColor="%s"%s zPosition="%d"/>' % (
        rect(*r), color, (' cornerRadius="%d"' % s(radius)) if radius else "", z)


def pixw(name, r, z=2):
    return '<widget name="%s" %s alphatest="blend" scale="1" zPosition="%d"/>' % (name, rect(*r), z)


def setVisible(widget, on):
    try:
        inst = widget.instance
        if inst:
            inst.show() if on else inst.hide()
    except Exception:
        pass


def noNativeKeys(screen):
    """Our screens move their lists from their own ActionMap, so the lists must not also grab the remote's
    arrow keys natively (an experiment against arrow keys staying dead in other screens after the panel)."""
    total = off = 0
    has = False
    try:
        for v in screen.values():
            inst = getattr(v, "instance", None)
            if inst is not None and hasattr(inst, "setSelectionEnable"):          # a list widget
                total += 1
                if hasattr(inst, "allowNativeKeys"):
                    has = True
                    try:
                        inst.allowNativeKeys(False)
                        off += 1
                    except Exception as e:
                        dlog_error("allowNativeKeys: %s" % e)
    except Exception as e:
        dlog_error("noNativeKeys: %s" % e)
    dlog("native keys off for %d of %d lists (allowNativeKeys available: %s)" % (off, total, has))


def barw(name, r, bg, z=3):
    """A one-row list used as a neon bar (the segments are pictures drawn by the list)."""
    return ('<widget name="%s" %s backgroundColor="%s" backgroundColorSelected="%s" scrollbarMode="showNever" '
            'transparent="0" zPosition="%d"/>' % (name, rect(*r), bg, bg, z))


def _hex_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def make_rounded_sel(path, w, h, bg_hex, fill_hex, inset=5, radius=16, border=2.0, light=False):
    """Writes an opaque PNG (w x h): the card color with a rounded, filled selection bar and a lighter thin edge -
    the Classic themes' version of the Modern themes' rounded selection. Only the corner rows are computed."""
    bg, fill = _hex_rgb(bg_hex), _hex_rgb(fill_hex)
    if light:                                                  # light themes: a darker thin edge
        edge = tuple(int(c * 0.72) for c in fill)
    else:
        edge = tuple(min(255, int(c + (255 - c) * 0.38)) for c in fill)
    cx, cy = w / 2.0, h / 2.0
    hw, hh = w / 2.0 - inset, h / 2.0 - inset

    def pixel(x, y):
        qx = abs(x + 0.5 - cx) - (hw - radius)
        qy = abs(y + 0.5 - cy) - (hh - radius)
        d = (max(qx, 0.0) ** 2 + max(qy, 0.0) ** 2) ** 0.5 + min(max(qx, qy), 0.0) - radius
        a = min(1.0, max(0.0, 0.5 - d))
        tt = min(1.0, max(0.0, d + border + 0.5))
        return bytes(int(bg[i] * (1 - a) + (fill[i] * (1 - tt) + edge[i] * tt) * a + 0.5) for i in range(3))

    edge_w = inset + radius                                   # columns that are not constant
    def row(y):
        left = [pixel(x, y) for x in range(edge_w)]
        mid = pixel(w // 2, y)
        return b"".join(left) + mid * (w - 2 * edge_w) + b"".join(reversed(left))
    plain = None
    rows = []
    for y in range(h):
        if y < edge_w or y >= h - edge_w:
            rows.append(b"\x00" + row(y))
        else:
            if plain is None:
                plain = b"\x00" + row(y)
            rows.append(plain)
    raw = b"".join(rows)

    def chunk(tag, data):
        c = struct.pack(">I", len(data)) + tag + data
        return c + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))
    with open(path, "wb") as f:
        f.write(png)


def sel_attr(kind, w, h):
    """selectionPixmap attribute (rounded selection) for a list. Pictures are pixel-exact (1920 wide desktops
    only): Modern themes use the neon pictures from assets.py, Classic themes get a rounded bar made on the fly."""
    t = T()
    if s(w) != w:
        return ""
    p = asset_path("sel_%s_%s" % (kind, _state["theme"]))
    if not os.path.isfile(p):
        if t["modern"]:
            return ""
        try:
            make_rounded_sel(p, w, h, t["card"], t["sel"], light=t.get("light", False))
        except Exception as e:
            dlog_error("classic selection: %s" % e)
            return ""
    return ' selectionPixmap="%s"' % p


def device_layout(y0, pic_h):
    """Vertical layout (design px) of the receiver-info block inside a card starting at y0."""
    L = {}
    y = y0 + 13
    L["model"] = (y, 40); y += 42
    L["pic"] = (y, pic_h); y += pic_h + 2
    L["image"] = (y, 28); y += 28
    L["py"] = (y, 28); y += 28
    L["ip"] = (y, 30); y += 32
    L["cpu"] = (y, 30); y += 36
    L["ram"] = (y, 30); y += 32
    L["ram_track"] = (y, 10); y += 20
    L["hdd"] = (y, 30); y += 32
    L["hdd_track"] = (y, 10)
    return L


def device_xml(L, x=1340, width=510):
    c = tc()
    out = [
        wid("b_model", (x, L["model"][0], width, L["model"][1]), font=30, fg=c["hi"], halign="center", valign="center"),
        pixw("box_pic", (x, L["pic"][0], width, L["pic"][1])),
        wid("b_image", (x, L["image"][0], width, L["image"][1]), font=22, fg=c["muted"], halign="center", valign="center"),
        wid("b_py", (x, L["py"][0], width, L["py"][1]), font=22, fg=c["second"], halign="center", valign="center"),
        wid("b_ip", (x, L["ip"][0], width, L["ip"][1]), font=24, fg=c["acc"], halign="center", valign="center"),
        wid("b_cpu", (x, L["cpu"][0], width, L["cpu"][1]), font=24, fg=c["text"], halign="center", valign="center"),
        wid("b_ram", (x, L["ram"][0], width, L["ram"][1]), font=24, fg=c["text"], halign="center", valign="center"),
        barw("ram_bar", (x, L["ram_track"][0], width, 10), c["card"]),
        wid("b_hdd", (x, L["hdd"][0], width, L["hdd"][1]), font=24, fg=c["text"], halign="center", valign="center"),
        barw("hdd_bar", (x, L["hdd_track"][0], width, 10), c["card"]),
    ]
    return "\n".join(out)


def header_xml():
    t = T()
    c = tc()
    out = [
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        wid("title", (156, 20, 520, 70), font=46, fg=(c["acc"] if t["modern"] else ring_hex(t)), valign="center",
            face=register_bold_font()),
        pixw("title_glow", (146, 13, 520, 84)),
        pixw("title_img", (146, 13, 520, 84), z=3),
        pixw("logo_glow", (34, 5, 100, 100)),
        pixw("logo_img", (34, 5, 100, 100), z=3),
        wid("credit", (686, 20, 400, 70), font=24, fg=c["muted"], valign="center", extra='noWrap="1"'),
        pixw("credit_img", (686, 33, BYLINE_W, BYLINE_H), z=3),
        wid("h_ver", (925, 20, 160, 70), font=36, fg=ring_hex(t), halign="center", valign="center"),
        pixw("cart_img", (1100, 27, 64, 56), z=3),                       # عربة التثبيت المتعدد
        wid("cart_n", (1116, 36, 36, 26), font=22, fg=c["acc"], halign="center", valign="center", z=4),
        wid("h_server", (1190, 20, 266, 70), font=28, fg=c["warn"], halign="left", valign="center", extra='noWrap="1"'),
        pixw("bell_img", (1466, 27, 64, 56), z=3),                       # مركز الإشعارات
        wid("bell_n", (1512, 18, 34, 30), font=20, fg="#FFFFFF", bg="#E5384F", halign="center", valign="center", z=4,
            transparent=False, extra='cornerRadius="%d"' % s(15)),
        pixw("dn_img", (1628, 8, 56, 56), z=3),                          # شمس نهاراً / هلال ليلاً
        wid("clock", (1560, 4, 300, 62), font=52, fg=c["hi"], halign="right", valign="center"),
        wid("date", (1440, 66, 420, 36), font=24, fg=c["muted"], halign="right", valign="center"),
    ]
    return "\n".join(out)


def buttons_xml(hint_extra=""):
    c = tc()
    out = []
    for name, x, w, col in (("key_red", 40, 440, c["red"]), ("key_green", 500, 440, c["green"]),
                            ("key_yellow", 960, 440, c["yellow"]), ("key_blue", 1420, 460, c["blue"])):
        out.append('<widget name="%s" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" '
                   'cornerRadius="%d" halign="center" valign="center" zPosition="2"/>' % (
                       name, rect(x, 955, w, 66), s(30), col, s(16)))
    out.append(wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"))
    return "\n".join(out)


# --------------------------------- الشاشة الأساسية ---------------------------
SERVER_OFFLINE_MSG = u"تعذّر الاتصال بالسيرفر - تم عرض النسخة المحفوظة | Offline - showing the saved copy"
SERVER_OFFLINE_NOCACHE_MSG = u"تعذّر الاتصال بسيرفر البانل - تحقق من الإنترنت | Cannot connect to panel server"

# سياقات الأزرار المعتادة فقط. (لا نربط سياقات وضع التلفاز مثل InfobarChannelSelection حتى لا نؤثر
# على أزرار الاتجاهات بعد الخروج من البانل)
ACTION_CONTEXTS = ["OkCancelActions", "ColorActions", "DirectionActions", "NavigationActions",
                   "EPGSelectActions", "MenuActions", "NumberActions"]


class PanelBase(Screen):
    NO_NATIVE = False                   # Grid: القوائم لا تلتقط أسهم الريموت بنفسها
    shown = ""                          # نص الأوامر المعروض حالياً (محفوظ أو من السيرفر)
    fetching = False
    """Everything shared by the panel screens: header, clock, server state, device info
    (RAM / HDD / IP ...), animated title, loading the commands, search, install, settings."""
    DEV = device_layout(575, 72)          # lower-right card
    PIC = (1340, DEV["pic"][0], 510, DEV["pic"][1])      # always the same area the layout reserved
    HINT = ""

    def __init__(self, session):
        self.t = T()
        self.skin = self.buildSkin()
        Screen.__init__(self, session)
        self.setTitle(TITLE)
        self.allcats = []       # [(cat, [items])]
        self.cats = []          # current view (all or search results)
        self.catIdx = 0
        self.query = ""
        self.barKey = {}
        self.segPix = None
        self.titleFrames = []
        self.glowFrames = []
        self.titleIdx = 0
        self.glowIdx = 0
        self.tick = 0
        self.page = 0               # صفحة الأزرار الملونة: 0 = الأساسية ، 1 = المفضلة / تحديد / فلتر / إزالة
        self.serverState = "connecting"
        self.itemByKey = {}
        self._pending = None
        self._lastRun = []
        self.pluginImageWidget = None
        self.pluginImageFrameWidget = None
        self.pluginImageMap = {}
        self.pluginImageMapReady = False
        self.pluginImageKey = None
        self.pluginImageToken = 0
        self.pluginImagePixmap = None
        self.posterPixmap = None

        for name in ("title", "credit", "h_ver", "h_server", "clock", "date", "b_model", "b_image", "b_py", "b_ip",
                     "b_cpu", "b_ram", "b_hdd", "cart_n", "bell_n"):
            self[name] = Label("")
        self["title"].setText(TITLE)
        self["credit"].setText(CREDIT)
        self["h_ver"].setText(u"V" + PLUGIN_VERSION)
        for name in ("title_glow", "title_img", "logo_glow", "logo_img", "box_pic", "cart_img", "dn_img", "credit_img", "bell_img"):
            self[name] = Pixmap()
        for prefix in ("ram", "hdd"):
            self["%s_bar" % prefix] = MenuList([], content=eListboxPythonMultiContent)
            self["%s_bar" % prefix].l.setItemHeight(s(10))
        self["key_red"] = Label(u"خروج | Exit")
        self["key_green"] = Label(u"تثبيت | Install")
        self["key_yellow"] = Label(u"بحث | Search")
        self["key_blue"] = Label(u"تحديث الأوامر | Refresh")
        self["hint"] = Label(self.HINT)
        self.createViewWidgets()

        keys = {
            "ok": self.askInstall,
            "cancel": self.exit,
            "red": self.keyRed, "green": self.keyGreen,     # الصفحة 0: خروج / تثبيت   الصفحة 1: مفضلة / تحديد
            "yellow": self.keyYellow, "blue": self.keyBlue,  # الصفحة 0: بحث / تحديث    الصفحة 1: فلتر / إزالة
            "menu": self.openSettings,                  # الإعدادات
            "info": self.openInfo,                      # معلومات الجهاز (التحديث من Settings -> Update panel)
            "left": self.keyLeft, "right": self.keyRight,
            "up": self.keyUp, "down": self.keyDown,
            "pageUp": self.prevCat, "pageDown": self.nextCat,
            "1": self.toggleFav, "2": self.cycleFilter,     # اختصارات تعمل في أي صفحة
            "3": self.toggleMark, "4": self.askUninstall,
            "0": self.openDescription,
            "5": self.openDescription,
            "6": self.openNotifs,                       # مركز الإشعارات
            "7": self.openRam,                          # مراقب الرام
            "8": self.quickFreeRam,                     # تفريغ الرام فوراً
        }
        self["actions"] = ActionMap(ACTION_CONTEXTS, dict((k, safe(v)) for k, v in keys.items()), -1)

        self.closing = False
        self.tickCount = 0
        self.tickTimer = self.makeTimer(self.onTick)        # مؤقت واحد: الساعة كل 2 ثانية والإحصاءات كل 4
        self.titleTimer = self.makeTimer(self.titleTick)    # للحركة فقط (اختياري)
        self.flashTimer = self.makeTimer(self.restoreHint)  # رسالة قصيرة في سطر المساعدة
        self.updTimer = self.makeTimer(self.pollUpdates)    # نتيجة فحص التحديثات تصل من خيط خلفي
        self.onClose.append(self.releaseAll)
        self.onExecBegin.append(self.resumeTitle)
        self.onExecEnd.append(self.pauseTitle)
        self.onLayoutFinish.append(self.start)

    def makeTimer(self, callback):
        tm = eTimer()
        try:
            tm.callback.append(callback)
        except AttributeError:
            if not hasattr(self, "_tconn"):
                self._tconn = []
            self._tconn.append(tm.timeout.connect(callback))
        return tm

    # ---- to be provided by the views ----
    def buildSkin(self):
        raise NotImplementedError

    def createViewWidgets(self):
        pass

    def buildView(self, keepCat=None):
        pass

    def currentItem(self):
        return None

    def keyLeft(self):
        pass

    def keyRight(self):
        pass

    def keyUp(self):
        pass

    def keyDown(self):
        pass

    def onCatChanged(self):
        pass

    def markNewSeen(self):
        """Landing on the New list = the user saw it; from now it disappears once the panel is closed and reopened."""
        if self.curCatName() == NEW_CAT:
            try:
                clear_new_pending()
            except Exception as e:
                dlog_error("clear_new: %s" % e)

    def selIndex(self):
        return 0

    def placeIndex(self, idx):
        pass

    def stepNext(self):
        pass

    def refreshInstalled(self):
        pass

    def loadPluginImages(self):
        screen_ref = ref(self)

        def loaded(image_map):
            screen = screen_ref()
            if screen is not None:
                screen.pluginImageMapLoaded(image_map)
            return None

        def failed(failure):
            screen = screen_ref()
            if screen is not None:
                screen.pluginImageMapFailed(failure)
            return None

        deferToThread(fetch_plugin_image_map).addCallbacks(loaded, failed)

    def defaultPluginPixmap(self):
        if self.posterPixmap is None:
            try:
                self.posterPixmap = LoadPixmap(DEFAULT_POSTER_PATH)
                if not self.posterPixmap:
                    raise IOError("could not load poster.png")
            except Exception as e:
                dlog_error("default plugin poster: %s" % e)
        return self.posterPixmap

    def pluginImageMapLoaded(self, image_map):
        if self.closing:
            return
        self.pluginImageMap = image_map
        self.pluginImageMapReady = True
        self.updatePluginImage(self.currentItem(), force=True)

    def pluginImageMapFailed(self, failure):
        if self.closing:
            return
        self.pluginImageMapReady = True
        try:
            dlog_error("plugin image map: %s" % failure.getErrorMessage())
        except Exception:
            dlog_error("plugin image map could not be loaded")
        self.updatePluginImage(self.currentItem(), force=True)

    def setPluginPixmap(self, pixmap):
        if not self.pluginImageWidget:
            return
        try:
            instance = self[self.pluginImageWidget].instance
            if instance is None:
                return
            if pixmap:
                instance.setPixmap(pixmap)
                instance.show()
            else:
                instance.hide()
            if self.pluginImageFrameWidget:
                setVisible(self[self.pluginImageFrameWidget], bool(pixmap))
        except Exception as e:
            dlog_error("plugin image widget: %s" % e)

    def updatePluginImage(self, item, force=False):
        key = item_key(item) if item else None
        if key == self.pluginImageKey and not force:
            return
        self.pluginImageToken += 1
        token = self.pluginImageToken
        self.pluginImageKey = key
        if not item:
            self.pluginImagePixmap = None
            self.posterPixmap = None
            self.setPluginPixmap(None)
            return
        if not self.pluginImageMapReady:
            self.pluginImagePixmap = self.defaultPluginPixmap()
            self.setPluginPixmap(self.pluginImagePixmap)
            return
        url = self.pluginImageMap.get(key)
        if not url:
            self.pluginImagePixmap = self.defaultPluginPixmap()
            self.setPluginPixmap(self.pluginImagePixmap)
            return
        self.pluginImagePixmap = None
        self.posterPixmap = None
        self.setPluginPixmap(None)
        screen_ref = ref(self)

        def downloaded(data):
            screen = screen_ref()
            if (screen is not None and not screen.closing
                    and token == screen.pluginImageToken and key == screen.pluginImageKey):
                screen.pluginImageDownloaded(data, key, token)
            return None

        def failed(failure):
            screen = screen_ref()
            if (screen is not None and not screen.closing
                    and token == screen.pluginImageToken and key == screen.pluginImageKey):
                screen.pluginImageFailedForItem(failure, key, token)
            return None

        deferToThread(fetch_plugin_image, url).addCallbacks(downloaded, failed)

    def pluginImageDownloaded(self, data, key, token):
        if self.closing or token != self.pluginImageToken or key != self.pluginImageKey:
            return
        try:
            os.makedirs(ASSET_DIR, exist_ok=True)
            tmp = PLUGIN_IMAGE_CACHE_PATH + ".tmp"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, PLUGIN_IMAGE_CACHE_PATH)
            pixmap = LoadPixmap(PLUGIN_IMAGE_CACHE_PATH)
            if not pixmap:
                raise IOError("could not decode plugin image")
            self.pluginImagePixmap = pixmap
            self.posterPixmap = None
            self.setPluginPixmap(pixmap)
        except Exception as e:
            dlog_error("plugin image display: %s" % e)
            self.pluginImagePixmap = self.defaultPluginPixmap()
            self.setPluginPixmap(self.pluginImagePixmap)

    def pluginImageFailedForItem(self, failure, key, token):
        if self.closing or token != self.pluginImageToken or key != self.pluginImageKey:
            return
        try:
            dlog_error("plugin image download: %s" % failure.getErrorMessage())
        except Exception:
            dlog_error("plugin image download failed")
        self.pluginImagePixmap = self.defaultPluginPixmap()
        self.setPluginPixmap(self.pluginImagePixmap)

    def openDescription(self):
        item = self.currentItem()
        if not item:
            return
        try:
            image = self.pluginImagePixmap or self.posterPixmap or self.defaultPluginPixmap()
            self.session.open(PluginDescriptionScreen, item, image)
        except Exception:
            dlog_error("open plugin description:\n%s" % traceback.format_exc())

    # ----------------------------- بدء التشغيل -------------------------------
    def start(self):
        timing("panel start")
        try:
            prune_panel_notifs()
        except Exception as e:
            dlog_error("prune panel notification: %s" % e)
        if self.NO_NATIVE:
            noNativeKeys(self)
        self.fromReopen = bool(_reopen.pop("keep", False))
        if self.fromReopen:
            _installed["upd"] = {}              # جرد النظام يبقى كما هو، وحالة التحديثات تُحسب من جديد
        else:
            reset_installed_cache()
        if self.pluginImageFrameWidget:
            frame = pix("plugin_square_frame")
            if frame:
                self[self.pluginImageFrameWidget].instance.setPixmap(frame)
                self[self.pluginImageFrameWidget].instance.hide()
        self.loadPluginImages()
        self.updateButtons()
        self.loadSegments()
        self.loadTitle()
        self.showBoxInfo()
        self.updateStats()
        self.updateClock()
        self.updateBell()
        self.tickTimer.start(2000, False)
        self.refresh(initial=True)

    def onTick(self):
        self.tickCount += 1
        self.updateClock()
        if self.tickCount % 3 == 1:
            self.updateBell()
        if self.tickCount % 2 == 0:
            self.updateStats()

    def releaseAll(self):
        """On close: stop and DISCONNECT the timers (so the screen can be freed), unbind the keys
        explicitly (nothing may stay bound after the panel is closed) and free pictures / data."""
        self.closing = True
        for tm in (self.tickTimer, self.titleTimer, self.flashTimer, self.updTimer):
            try:
                tm.stop()
                del tm.callback[:]
            except Exception:
                pass
        self._tconn = []
        release_actions(self["actions"])
        try:
            self.freeMemory()
        except Exception as e:
            dlog_error("freeMemory: %s" % e)

    def freeMemory(self):
        """Release pictures and data as soon as the screen closes."""
        self.pluginImageToken += 1
        self.pluginImageKey = None
        self.pluginImageMap = {}
        self.pluginImageMapReady = False
        self.segPix = None
        self.titleFrames = []
        self.glowFrames = []
        self.pluginImagePixmap = None
        self.posterPixmap = None
        self.allcats = []
        self.cats = []
        gc.collect()

    def updateClock(self):
        self["clock"].setText(time.strftime("%H:%M"))
        self["date"].setText(time.strftime("%A %d %B"))
        self.updateDayNight()

    def updateDayNight(self):
        """Sun icon from 06:00 to 17:59, crescent moon otherwise (light themes get deeper colours)."""
        try:
            h = time.localtime().tm_hour
            name = ("sun" if 6 <= h < 18 else "moon") + ("_l" if self.t.get("light") else "")
            if getattr(self, "dayIcon", None) == name:
                return
            inst = self["dn_img"].instance
            if inst is None:
                return
            ptr = badge_pix(name)
            if ptr:
                inst.setPixmap(ptr)
                inst.show()
                self.dayIcon = name
        except Exception as e:
            dlog_error("updateDayNight: %s" % e)

    # ---------------------- اللوجو واسم البانل المتحرك -----------------------
    def loadTitle(self):
        anim = _state["anim"]
        try:
            logo = pix("logo")
            if logo and self["logo_img"].instance:
                self["logo_img"].instance.setPixmap(logo)
                self["logo_img"].instance.show()
            by = pix("by_img")
            if by and self["credit_img"].instance:
                self["credit_img"].instance.setPixmap(by)
                self["credit_img"].instance.show()
                self["credit"].hide()
            if self.t["modern"] and self.t.get("light"):
                frames = [pix("f%02d" % i) for i in range(12 if anim else 1)]
                if frames and all(frames) and self["title_img"].instance:
                    self["title_img"].instance.setPixmap(frames[0])
                    self["title_img"].instance.show()
                    self["title"].hide()
                    if anim:
                        self.titleFrames = frames
            elif self.t["modern"]:
                names = ["lg%d" % i for i in range(5)] if anim else ["lg_static"]
                glow = [pix(n) for n in names]
                if glow and all(glow) and self["logo_glow"].instance:
                    self["logo_glow"].instance.setPixmap(glow[min(3, len(glow) - 1)])
                    self["logo_glow"].instance.show()
                    if anim:
                        self.glowFrames = glow
                frames = [pix("f%02d" % i) for i in range(12 if anim else 1)]
                tglow = pix("tglow")
                if tglow and frames and all(frames) and self["title_img"].instance:
                    self["title_glow"].instance.setPixmap(tglow)
                    self["title_glow"].instance.show()
                    self["title_img"].instance.setPixmap(frames[0])
                    self["title_img"].instance.show()
                    self["title"].hide()
                    if anim:
                        self.titleFrames = frames
        except Exception as e:
            dlog_error("loadTitle: %s" % e)
            self.titleFrames = []
            self.glowFrames = []
        self.resumeTitle()

    def titleTick(self):
        self.tick += 1
        if self.titleFrames:
            self.titleIdx = (self.titleIdx + 1) % len(self.titleFrames)
            self["title_img"].instance.setPixmap(self.titleFrames[self.titleIdx])
        if self.glowFrames and self.tick % 2 == 0:      # نبض هادئ لتوهج اللوجو
            n = len(self.glowFrames)
            self.glowIdx = (self.glowIdx + 1) % (2 * n - 2)
            self["logo_glow"].instance.setPixmap(
                self.glowFrames[self.glowIdx if self.glowIdx < n else 2 * n - 2 - self.glowIdx])

    def pauseTitle(self):
        self.titleTimer.stop()

    def resumeTitle(self):
        if _state["anim"] and (self.titleFrames or self.glowFrames):
            self.titleTimer.start(90, False)

    # ----------------------------- تحميل الأوامر -----------------------------
    def refresh(self, initial=False):
        """initial=True (عند الدخول): تُعرض النسخة المحفوظة فوراً ثم يُحدَّث من السيرفر في الخلفية."""
        if getattr(self, "fetching", False):
            return
        self.fetching = True
        if not hasattr(self, "shown"):
            self.shown = ""                             # لم تكن تُهيَّأ قبل الاستخدام (AttributeError عند عدم وجود نسخة محفوظة)
        if initial:
            cached = read_cache()
            if cached:
                self.shown = cached
                self.setData(cached)
                if getattr(self, "fromReopen", False) and time.time() - _online["ts"] < 300:
                    self.fetching = False               # تم التحميل منذ دقائق: لا نعيده عند تبديل العرض فقط
                    self.setServer("online")
                    return
        self.setServer("connecting")
        d = deferToThread(load_online)
        d.addCallback(self.onlineOK)
        d.addErrback(self.onlineFail)

    def onlineOK(self, result):
        self.fetching = False
        if self.closing:
            return
        text, src = result
        self.setServer("online")
        try:
            if text.strip() != self.shown.strip():      # لا نعيد بناء القائمة إن لم يتغير شيء
                self.shown = text
                self.setData(text)
        except Exception:
            # خطأ في بناء القائمة لا يعني أن السيرفر Offline (كان يصل لـ onlineFail عبر Twisted)
            dlog_error("onlineOK/setData:\n%s" % traceback.format_exc())

    def onlineFail(self, failure):
        self.fetching = False
        if self.closing:
            return
        try:
            dlog_error("load_online failed: %s" % failure.getErrorMessage())   # السبب الفعلي لـ Offline
        except Exception:
            pass
        if not self.shown:                              # لا نسخة معروضة: نجرّب المحفوظة
            cached = read_cache()
            if cached:
                self.shown = cached
                self.setData(cached)
        self.setServer("offline")

    def setServer(self, state):
        """state: online | offline | connecting  (shown at the top as: Server: Online ...)"""
        label, color = {"online": ("Online", self.t["ok"]),
                        "offline": ("Offline", self.t["bad"]),
                        "connecting": ("Connecting...", self.t["warn"])}[state]
        self.serverState = state
        self["h_server"].setText("Server:  " + label)
        setColor(self["h_server"], color)
        if state == "offline":
            self["hint"].setText(SERVER_OFFLINE_MSG if getattr(self, "shown", "") else SERVER_OFFLINE_NOCACHE_MSG)
            setColor(self["hint"], self.t["bad"])
        else:
            self["hint"].setText(self.hintText())
            setColor(self["hint"], (self.t.get("onbg") or {}).get("muted", self.t["muted"]))

    def setData(self, text):
        try:
            data = parse_commands(text)
        except Exception as e:
            self["hint"].setText("Parse error: %s" % e)
            return
        keepCat = self.cats[self.catIdx][0] if self.cats else None
        self.allcats = data
        self.indexItems()
        self.noteSeen()
        self.buildView(keepCat)
        timing("data shown")
        self.beginUpdateScan()

    def beginUpdateScan(self):
        if not updates_enabled():
            return
        self._scanDue = time.time() + 8                 # بعد استقرار الفتح: لا نزاحم تحميل الواجهة
        try:
            self.updTimer.start(2500, False)
        except Exception:
            pass

    def pollUpdates(self):
        if self.closing:
            return
        if not updates_enabled() or (_upd["done"] and _upd["applied"]):
            self.updTimer.stop()
            return
        if not _upd["started"]:
            if time.time() >= getattr(self, "_scanDue", 0):
                start_update_scan()
            return
        if not _upd["done"] or _upd["applied"]:
            return
        _upd["applied"] = True
        self.updTimer.stop()
        snap = (frozenset(_upd["pkgs"]), tuple(sorted(_upd["vers"].items())))
        if snap == _upd.get("snap"):                    # نفس النتيجة السابقة: لا حاجة لإعادة بناء القوائم
            return
        _upd["snap"] = snap
        _installed["upd"] = {}
        try:
            it = self.currentItem()
            self.rebuild(item_key(it) if it else None, self.selIndex())
            pairs = compute_plugin_updates(self.allcats)
            n = len(pairs)
            add_update_notifs(pairs)
            self.updateBell()
            if n:
                self.flash(u"%d update(s) available  -  see 'Updates'" % n)
        except Exception as e:
            dlog_error("pollUpdates: %s" % e)

    def categoriesFor(self, keepCat=None):
        """Applies favorites, the sort / filter mode and the search query; fills self.cats and self.catIdx."""
        mode = FILTERS[_ui["filter"]][0]
        check = installed_checker() if mode in ("todo", "done") else None

        def prep(items):
            if mode == "todo":
                return [it for it in items if not check(it)]
            if mode == "done":
                return [it for it in items if check(it)]
            if mode == "az":
                return sorted(items, key=lambda it: it["name"].lower())
            return list(items)

        if self.query:
            q = self.query.lower()
            hits = [it for c, items in self.allcats for it in items
                    if q in (u"%s %s %s %s" % (it["name"], it["author"], it["desc"], c)).lower()]
            self.cats = [(u"Search: %s" % self.query, prep(hits))]
        else:
            everything = [it for _, items in self.allcats for it in items]
            favs = load_favs()
            self.cats = []
            fav_items = prep([it for it in everything if item_key(it) in favs])
            if fav_items:
                self.cats.append((FAV_CAT, fav_items))              # المفضلة أعلى الأقسام
            if everything:
                self.cats.append(("All", prep(everything)))
            new_items = prep([it for it in everything if item_key(it) in _ui["new"]])
            if new_items:
                self.cats.append((NEW_CAT, new_items))              # New أسفل All، تظهر فقط عند وجود إضافات جديدة
            if updates_enabled():
                toks = [(it, update_info(it)) for it in everything]
                upd_items = prep([it for it, tok in toks if tok])
                flush_installed_hashes()
                try:                                                 # إشعارات تحديث لإضافات تم تحديثها: تُحذف تلقائياً
                    prune_update_notifs(dict((item_key(it), tok) for it, tok in toks if tok))
                except Exception as e:
                    dlog_error("prune notifications: %s" % e)
                if upd_items:
                    self.cats.append((UPD_CAT, upd_items))          # Updates: الإضافات المثبتة التي لها نسخة أحدث
            for c, items in self.allcats:
                p = prep(items)
                if p or mode in ("all", "az"):                      # الفلتر يخفي الأقسام الفارغة
                    self.cats.append((c, p))
        self.catIdx = 0
        if keepCat:
            for i, (n, _) in enumerate(self.cats):
                if n == keepCat:
                    self.catIdx = i
                    break

    # ------------------------- معلومات الجهاز --------------------------------
    def showBoxInfo(self):
        try:
            title, image, ids = get_box_details()
        except Exception:
            title, image, ids = "Enigma2", "", []
        self["b_model"].setText(title)
        self["b_image"].setText(image)
        self["b_py"].setText("Python %d.%d.%d" % tuple(sys.version_info[:3]))
        try:
            self["b_cpu"].setText("CPU   %s" % get_cpu())
        except Exception as e:
            dlog_error("get_cpu: %s" % e)
        try:
            path = find_box_image(ids)
            if path:
                self.setBoxPicture(path)
        except Exception:
            pass

    def setBoxPicture(self, path):
        inst = self["box_pic"].instance
        ptr = LoadPixmap(path)
        if not inst or not ptr:
            return
        px, py, pw, ph = self.PIC
        maxw, maxh = s(pw), s(ph)
        size = png_size(path) or (maxw, maxh)
        ratio = min(maxw / float(size[0]), maxh / float(size[1]))
        w, h = max(1, int(size[0] * ratio)), max(1, int(size[1] * ratio))
        try:
            inst.setScale(1)
        except Exception:
            pass
        inst.resize(eSize(w, h))
        inst.move(ePoint(s(px) + (maxw - w) // 2, s(py) + (maxh - h) // 2))
        inst.setPixmap(ptr)
        inst.show()

    def loadSegments(self):
        n = BAR_SEGS if self.t["stops"] else 3
        on = [pix("seg_on%d" % i) for i in range(n)]
        self.segPix = {"off": pix("seg_off"), "on": on}
        for prefix in ("ram", "hdd"):
            lst = self["%s_bar" % prefix]
            try:
                lst.instance.setSelectionEnable(0)
            except Exception:
                pass

    def setBar(self, prefix, pct):
        """Neon LED bar: the lit segments always show the full theme gradient (start -> end colour).
        In the Classic theme all lit segments take one color that follows the usage level.
        Drawn by ONE list widget per bar (no per-segment widgets)."""
        pixs = self.segPix
        if not pixs or not pixs["off"]:
            return
        on = 0 if pct <= 0 else max(1, int(round(BAR_SEGS * min(pct, 100.0) / 100.0)))
        level = -1 if self.t["stops"] else (0 if pct < 75 else (1 if pct < 90 else 2))
        key = (on, level)
        if self.barKey.get(prefix) == key:
            return
        self.barKey[prefix] = key
        pitch = 510.0 / BAR_SEGS
        row = [prefix]
        for i in range(BAR_SEGS):
            if i < on:
                if level < 0:                       # Modern: the lit part spans the WHOLE theme gradient
                    n_on = len(pixs["on"])
                    gi = int(round(i * (n_on - 1) / float(max(1, on - 1)))) if on > 1 else 0
                    ptr = pixs["on"][min(n_on - 1, gi)]
                else:
                    ptr = pixs["on"][level]
            else:
                ptr = pixs["off"]
            if ptr:
                row.append(MultiContentEntryPixmapAlphaBlend(
                    pos=(s(i * pitch), 0), size=(max(2, s(pitch - 3)), s(10)), png=ptr, flags=BT_SCALE))
        self["%s_bar" % prefix].setList([row])

    def updateStats(self):
        try:                                            # عنوان IP
            ip = get_ip()
            if ip:
                self["b_ip"].setText("IP Address   %s" % ip)
                setColor(self["b_ip"], self.t["accent"])
            else:
                self["b_ip"].setText("IP Address   Not connected")
                setColor(self["b_ip"], self.t["muted"])
        except Exception:
            pass
        try:                                            # الرام
            used, total = get_meminfo()
            if total:
                pct = used * 100.0 / total
                self["b_ram"].setText("RAM   %d / %d MB   (%d%%)" % (used, total, pct))
                self.setBar("ram", pct)
        except Exception:
            pass
        try:                                            # الهارد الخارجي
            hdd = get_hdd()
            if hdd and hdd["total"]:
                pct = hdd["used"] * 100.0 / hdd["total"]
                label = "USB" if "usb" in hdd["mount"].lower() else "HDD"
                self["b_hdd"].setText("%s   %s   (%d%%)" % (label, fmt_pair(hdd["used"], hdd["total"]), pct))
                self.setBar("hdd", pct)
            else:
                self["b_hdd"].setText("HDD   Not connected")
                self.setBar("hdd", 0)
        except Exception:
            pass
        self.extraStats()

    def extraStats(self):
        pass

    # ----------------------------- التنقل بين الأقسام ------------------------
    def prevCat(self):
        self.moveCat(-1)

    def nextCat(self):
        self.moveCat(1)

    def moveCat(self, step):
        if len(self.cats) < 2:
            return
        self.catIdx = (self.catIdx + step) % len(self.cats)
        self.onCatChanged()

    # ----------------------------- البحث -------------------------------------
    def search(self):
        self.session.openWithCallback(self.searchDone, VirtualKeyBoard,
                                      title=u"Search (leave empty to clear)", text=self.query)

    def searchDone(self, text=None):
        if text is None:
            return
        self.query = text.strip()
        self.buildView()

    # ----------------------------- تنفيذ -------------------------------------
    def askInstall(self):
        it = self.currentItem()
        if not it:
            return
        if updates_enabled() and update_available(it):
            ask(self.session, self.confirmed, u"%s\n\nيوجد تحديث. تحديث الآن؟\nUpdate available. Update now?" % it["name"])
        else:
            ask(self.session, self.confirmed, u"%s\n\nتنفيذ التثبيت الآن؟\nInstall now?" % it["name"])

    def confirmed(self, answer):
        it = self.currentItem()
        if answer and it:
            self.guardRun([it])

    def guardRun(self, items):
        """Extra confirmation (cursor on No) when a command looks destructive, then runs the items."""
        bad = []
        for it in items:
            found = scan_danger(it.get("cmd", ""))
            if found:
                bad.append((it, found))
        if not bad:
            self.runNow(items)
            return
        ask(self.session, lambda ans: self.runNow(items) if ans else None,
            danger_text(bad), default=False, warn=True)

    def runNow(self, items):
        self._lastRun = list(items)
        self.hide()                         # يظهر الفيديو خلف نافذة التيرمنال
        run_items(self.session, items, VERB_INSTALL, self.afterRun)

    def afterRun(self, *args):
        ran = [item_key(it) for it in self._lastRun]
        self._lastRun = []
        if self.closing:
            return
        try:
            self.show()
        except Exception:
            pass
        reset_installed_cache()
        if updates_enabled():
            _upd["started"] = False
            _upd["applied"] = False
            self.beginUpdateScan()                      # بعد 8 ثوانٍ وبأقل أولوية
            self._bellN = None
        _ui["queue"][:] = [k for k in _ui["queue"] if k not in ran]
        try:
            self.updateButtons()
            it = self.currentItem()
            self.rebuild(item_key(it) if it else None, self.selIndex())
        except Exception as e:
            dlog_error("afterRun: %s\n%s" % (e, traceback.format_exc()))

    # ----------------------- الأزرار الملونة (صفحتان) ------------------------
    def keyRed(self):
        self.exit()

    def keyGreen(self):
        self.askQueue() if _ui["queue"] else self.askInstall()

    def keyYellow(self):
        self.search()

    def keyBlue(self):
        self.refresh()

    def hintText(self):
        return self.HINT

    def updateButtons(self):
        n = len(_ui["queue"])
        labels = (u"خروج | Exit",
                  (u"تثبيت (%d) | Install (%d)" % (n, n)) if n else u"تثبيت | Install",
                  u"بحث | Search",
                  u"تحديث الأوامر | Refresh")
        for name, text in zip(("key_red", "key_green", "key_yellow", "key_blue"), labels):
            self[name].setText(text)
        self.updateCart(n)

    def updateBell(self):
        """Bell in the header: grey when empty, gold with a red counter when there are notifications."""
        try:
            n = notif_count()
            if n == getattr(self, "_bellN", None):
                return
            self._bellN = n
            inst = self["bell_img"].instance
            if inst is not None:
                ptr = badge_pix("bell_on" if n else "bell_off")
                if ptr:
                    inst.setPixmap(ptr)
                    inst.show()
            self["bell_n"].setText((u"%d" % n) if n < 100 else u"99+")
            setVisible(self["bell_n"], bool(n))
        except Exception as e:
            dlog_error("updateBell: %s" % e)

    def openRam(self):
        self.session.open(RamScreen)

    def quickFreeRam(self):
        before, after = free_ram()
        self.flash(u"RAM released:  free %d -> %d MB    available %d -> %d MB" % (
            before["free"], after["free"], before["avail"], after["avail"]))

    def openNotifs(self):
        self.session.openWithCallback(lambda *a: self.updateBell(), NotificationsScreen)

    def updateCart(self, n):
        """Shopping cart in the header: grey when empty, gold with the number of selected plugins inside otherwise."""
        try:
            self["cart_n"].setText((u"%d" % n if n < 100 else u"99+") if n else u"")
            inst = self["cart_img"].instance
            if inst is not None:
                ptr = badge_pix("cart_on" if n else "cart_off")
                if ptr:
                    inst.setPixmap(ptr)
        except Exception as e:
            dlog_error("updateCart: %s" % e)

    def flash(self, text, color=None):
        """Short message in the hint line (back to the normal hint after a moment)."""
        if self.closing:
            return
        self["hint"].setText(text)
        setColor(self["hint"], color or (self.t.get("onbg") or {}).get("acc", self.t["accent"]))
        self.flashTimer.start(2600, True)

    def restoreHint(self):
        if not self.closing:
            self.setServer(self.serverState)

    # ----------------------- المفضلة / التحديد / الفلتر ----------------------
    def curCatName(self):
        return self.cats[self.catIdx][0] if self.cats else None

    def curItems(self):
        return self.cats[self.catIdx][1] if self.cats else []

    def filterTag(self):
        return (u"  ·  %s" % FILTERS[_ui["filter"]][1]) if _ui["filter"] else u""

    def indexItems(self):
        self.itemByKey = dict((item_key(it), it) for _, items in self.allcats for it in items)

    def noteSeen(self):
        """NEW badge: items that were not in the list the last time it was loaded."""
        keys = set(self.itemByKey)
        if not keys:
            return
        try:
            added = note_seen(keys)
        except Exception as e:
            dlog_error("note_seen: %s" % e)
            return
        _ui["new"] |= added                                     # added = الجديد المحفوظ سابقاً + الجديد الآن
        _ui["new"] &= keys

    def rebuild(self, keepKey=None, keepIdx=0):
        """Rebuilds the lists (favorites / filter / install state changed) and puts the selection back."""
        self.buildView(self.curCatName())
        items = self.curItems()
        idx = None
        if keepKey:
            for i, it in enumerate(items):
                if item_key(it) == keepKey:
                    idx = i
                    break
        if idx is None:
            idx = min(max(keepIdx, 0), max(len(items) - 1, 0))
        if items and idx > 0:
            self.placeIndex(idx)

    def toggleFav(self):
        it = self.currentItem()
        if not it:
            return
        on = toggle_fav(it)
        self.flash(u"Added to Favorites" if on else u"Removed from Favorites")
        self.rebuild(item_key(it), self.selIndex())

    def cycleFilter(self):
        it = self.currentItem()
        _ui["filter"] = (_ui["filter"] + 1) % len(FILTERS)
        self.updateButtons()
        self.rebuild(item_key(it) if it else None, self.selIndex())
        self.flash(u"Filter: %s" % FILTERS[_ui["filter"]][1])

    # ----------------------- التثبيت المتعدد --------------------------------
    def queueItems(self):
        keep = [k for k in _ui["queue"] if k in self.itemByKey]
        _ui["queue"][:] = keep
        return [self.itemByKey[k] for k in keep]

    def toggleMark(self):
        it = self.currentItem()
        if not it:
            return
        key = item_key(it)
        if key in _ui["queue"]:
            _ui["queue"].remove(key)
        else:
            _ui["queue"].append(key)
        n = len(_ui["queue"])
        self.updateButtons()
        self.refreshInstalled()
        self.stepNext()
        self.flash(u"Selected for install: %d     (green button installs them)" % n if n
                   else u"Selection is empty")

    def askQueue(self):
        items = self.queueItems()
        if not items:
            self.updateButtons()
            return
        shown = u"\n".join(u"%d. %s" % (i + 1, it["name"]) for i, it in enumerate(items[:8]))
        if len(items) > 8:
            shown += u"\n... +%d" % (len(items) - 8)
        title = (u"تثبيت %d إضافات بالتتابع؟\nInstall %d selected plugins one after another?\n\n%s"
                 % (len(items), len(items), shown))
        self.session.openWithCallback(
            self.queueChoice, ChoiceBox, title=title,
            list=[(u"تثبيت المحدد الآن | Install now", "go"),
                  (u"مسح التحديد | Clear selection", "clear"),
                  (u"رجوع | Back", "back")])

    def queueChoice(self, choice):
        if not choice:
            return
        if choice[1] == "go":
            items = self.queueItems()
            if items:
                self.guardRun(items)
        elif choice[1] == "clear":
            _ui["queue"][:] = []
            self.updateButtons()
            self.refreshInstalled()
            self.flash(u"Selection cleared")

    # ----------------------- الإزالة ----------------------------------------
    def askUninstall(self):
        it = self.currentItem()
        if not it:
            return
        info = uninstall_info(it)
        if not info:
            self.flash(u"لا توجد هذه الإضافة على الجهاز   |   Plugin not found on the receiver",
                       self.t["bad"])
            return
        self._pending = it
        names = [u"pkg: " + x for x in info["pkgs"]] + [u"dir: " + os.path.basename(d) for d in info["dirs"]]
        shown = u"\n".join(u"  - %s" % n for n in names[:6])
        if len(names) > 6:
            shown += u"\n  ... +%d" % (len(names) - 6)
        ask(self.session, self.confirmUninstall,
            u"%s\n\nحذف الإضافة بالكامل (دون المكتبات)؟\nUninstall this plugin completely (libraries are kept)?\n\n%s" % (it["name"], shown), default=False)

    def confirmUninstall(self, answer):
        it, self._pending = self._pending, None
        if not answer or not it:
            return
        info = uninstall_info(it)
        if not info:
            return
        item = dict(it)
        item["cmd"] = build_uninstall_cmd(info)
        self._lastRun = []
        self.hide()
        run_items(self.session, [item], VERB_UNINSTALL, self.afterRun, "uninstall")

    # ------------------------- الإعدادات وتحديث البانل -----------------------
    def openSettings(self):
        self.session.openWithCallback(self.settingsDone, SettingsScreen)

    def settingsDone(self, changed=False):
        if changed:
            self.close("reopen")            # يعيد فتح البانل بالعرض والثيم الجديدين

    def openInfo(self):
        try:
            self.session.open(MajorPanelInfo)
        except Exception:
            err = traceback.format_exc()
            dlog_error("openInfo failed:\n%s" % err)
            self.flash(u"تعذّر فتح معلومات الجهاز | Device info failed - see /tmp/majorpanel_error.log", T()["bad"])
            try:
                self.session.open(MessageBox, u"Device info error:\n" + err[-400:], MessageBox.TYPE_ERROR)
            except Exception:
                pass

    def askUpdate(self):
        self.session.openWithCallback(
            self.confirmUpdate, MessageBox,
            u"تحديث Major Enigma Panel بالكامل (إعادة التثبيت)؟\nUpdate / reinstall the whole panel now?",
            MessageBox.TYPE_YESNO)

    def confirmUpdate(self, answer):
        if answer:
            self.hide()
            run_item(self.session, update_item(), VERB_UPDATE, self.afterRun)

    def exit(self):
        if self.closing:
            return
        self.closing = True
        self.close()


# --------------------------------- ما ثُبّت فعلاً / المفضلة / NEW ---------------------
# ملفات الحالة (كلها في /etc/enigma2). لا يُخزَّن أي نص أوامر هنا: فقط مفاتيح الأسماء ومسارات ما ثُبّت.
INSTALLED_FILE = "/etc/enigma2/majorpanel_installed.json"     # ما ثبّتته البانل فعلاً (مجلدات وحزم)
PLUGIN_BASES = ("/usr/lib/enigma2/python/Plugins/Extensions",
                "/usr/lib/enigma2/python/Plugins/SystemPlugins")
OPKG_STATUS_FILES = ("/var/lib/opkg/status", "/usr/lib/opkg/status")
PLUGIN_PKG_PREFIX = "enigma2-plugin-"
ACTION_WORDS = ("update", "remove", "uninstall", "delete", "clean", "fix", "restore", "backup", "reset", "restart", "install")
FAV_CAT = "Favorites"
FILTERS = (("all", u"All"), ("az", u"Sort A-Z"), ("todo", u"Not installed"), ("done", u"Installed"))
_PKG_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9+._-]*$")
_STATUS_RE = re.compile(r"\binstall\b.*\binstalled\b")
_PKG_PREFIX_RE = re.compile(r"^enigma2-plugin-(extensions|systemplugins|softcams|skins|picons|settings|drivers|channel-settings)?-?")
_installed = {"data": None, "sys": None, "res": {}, "upd": {}, "dirty": False}
_ui = {"filter": 0, "queue": [], "new": set()}        # حالة الواجهة: تبقى عند إعادة فتح البانل وتُمسح عند الخروج


def _norm(text):
    return re.sub(r"[^a-z0-9]", "", (text or "").lower())


def item_key(it):
    return plugin_key(it.get("cat"), it.get("name"))


def _read_json(path, default=None):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def _write_json(path, data):
    """Atomic write (temp file + rename): a power cut can never leave a half-written file."""
    tmp = path + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f)
        os.replace(tmp, path)
        return True
    except Exception as e:
        dlog_error("write %s: %s" % (path, e))
        try:
            os.remove(tmp)
        except OSError:
            pass
        return False


# ---- أيقونات صغيرة مدمجة (PNG): نجمة المفضلة + علامة الاختيار + نجمة القسم ----
BADGES = {
    "bell_off": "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",
    "bell_on": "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",
    "sun": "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",
    "moon": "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",
    "sun_l": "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",
    "moon_l": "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",
    "star_big": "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",
    "star_small": "iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAAE9ElEQVR42rWXT2hd1RbGf2vvfZJ7I4lVTB10ID4dCA60Ji1NTbm9gpiJ2sHzHyhFhDd7OHk8O5HbzFScCI4c6FCwIjhRxEESm6Zq//BGD0RUFBW1/kFpk3tzzt6fg3PuzQ29TXJbei4Hzj2s8621v7XW/taGq7gkDEArB/bo7ME7+t8Ne7mr+YjjrdKZhXdJblErB+rXEsRwq3/nMQ+gT2endP6Q9P/D0ucHHxGYFhrh+jMw+Uu1ep5mxEGRRLRnDMSF3RoWzobNvRnSdwfq/Bi+JLM9JInERUbjnXbv6V+6NteHgcWGFxg/hocYD3vIUyQpMhHG6YRHBMZiw1+/FFzYLQNhOlqVnAAjCkhPGYjDh9N1SYFaOJsnaeXAHkL4EqiT2Kh7R8TSXTa98pWEMyNdEwMCE5hU3jw85SWM4P/JRKgjFRhWLkKR8RAo3BMC41xpK1UYWyzU9QxbOKnlpJarqJGBzKp7+lxuhkj2DOsJsA1QmaOTAD1pbNiaVRiURdnFL32Vfm3bij87lTG2a4LfOoma7sG5BXKpWn0/ZWLEGUV6kA7nqHsPF/+06XP5Vp1hOtu4haJ4n8w65EqV6a0YoSqxDLipfFYds9oVmkw4jKQOslUcIP5A5BggCoyfkURmjlyjhPBowFNQ2Dq31pr8npfZSqLnRECssphs43lQQUfA2SjBRhHg7aaerQHO7kbAzRl8317EU/SgdPbQS4y4F2jHSCJh+IoB6N/jbZvOUR8/Vv0rMSIOR8171tPLNn3y2EYRtnA2ffIYq8VRMrdOzWVICcMBDuv7bd/Y/bYOwyElai4jc+usFkdt+uSxbiFat+VYaHhrLhU6NbOPenibmr+Dv/ICs3Bt6qWCiSzQjl+xVjxl958+o4VGoLkUDbTRcs2lQguNYPefPsNPmmEtfsiukQCK6GocAyiyaySwFj/kJ810nVtzqei2pg2SW3v8RFlqZ2Zfoe7/w2oUaQf5768DB4x5Yy2+yr7l/xqoi73tVqwWjuNgRtLns88S7A1yuSG0I5FZotC/bP/yW1KFN3/59jwQ0OZJnMCkliPmC0RZr5Z3Rr4RZcR8QWo5TmCDnG+thpMNw+aFhSOMBw+KOxSvrjZ4LBzB5sVkw4aX4570WpOozXtBf641gBVVEm3W3G5Ssi114H8P3sDa6jeMuMnL9n8pEpzHgDxFzPymwDIz1tMF6mO3270fX7qSHgxm4MRj5ftOe4q6nyRPqedcCCkykXmi/qBIF7gx80ixx4Zh5ClR95N02lObMHcUQHfwlJrUHHSHCynizbgx83TSRxjTxLiXdnqficwTzJBiFUSi5kqMfswdBbDYHav0AEVPlQrGgyfwFxfjv23vJ3O2f/lrO/jpD7b3kyNczJ/D8ysTFRtA+a0e2Iy5TQ1s5H9mN23/NY4a4BkPsFZ8xGp63mZXvuj2NscRtMxsPunUzG3U/GvUw6NcimXQkQ61+I8rTcwDGKhy1Q4zjLk6Ne/JrFz1fctzNrvyhRYawYxk86Ry8plP1Tb+rU0tl2wEfqXmA2O+TjvMbMLeMoDFbq40x+SoI08fcCnut30nX5dwauGsuVRcRmVzqeiOdbb/1JusFtN04ntMjjjQ3GbsrQ8fDkCfzc7p/KEXe++HOHb12+r8oRf12excP/bQJ2G1hv+wq/fXIOMtdzWHzUFsdCftQdffEA6R8f6qf9UAAAAASUVORK5CYII=",
    "cart_off": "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",
    "cart_on": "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",
    "check_small": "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",
}


def badge_pix(name):
    ck = ("badge", name)
    if ck not in _icon_cache:
        ptr = None
        try:
            os.makedirs(ASSET_DIR, exist_ok=True)
            p = os.path.join(ASSET_DIR, "bd_%s.png" % name)
            if not os.path.isfile(p):
                with open(p, "wb") as f:
                    f.write(base64.b64decode(BADGES[name]))
            ptr = LoadPixmap(p)
        except Exception as e:
            dlog_error("badge %s: %s" % (name, e))
        _icon_cache[ck] = ptr
    return _icon_cache[ck]


# ---- المفضلة ----
_favs = {"keys": None}


def load_favs():
    if _favs["keys"] is None:
        raw = _read_json(FAV_FILE, {})
        keys = raw.get("keys", []) if isinstance(raw, dict) else []
        _favs["keys"] = set(k for k in keys if isinstance(k, str))
    return _favs["keys"]


def toggle_fav(it):
    """Adds / removes the item from the favorites file. Returns True when it is now a favorite."""
    keys = load_favs()
    key = item_key(it)
    if key in keys:
        keys.discard(key)
        on = False
    else:
        keys.add(key)
        on = True
    _write_json(FAV_FILE, {"keys": sorted(keys)})
    return on


# ---- شارة NEW ----
def note_seen(keys):
    """keys = every item key of the list just loaded. Returns the keys that are still 'new': those that appeared since
    the last load PLUS those found earlier that the user has not opened the New list for yet (kept in NEW_FILE, so a
    plugin added in the morning is still marked after closing and reopening the panel until New is entered).
    Nothing on the very first run: it only builds the baseline. Only item NAMES are stored, never the commands file."""
    keys = set(keys)
    raw = _read_json(SEEN_FILE, None)
    old = None
    if isinstance(raw, dict) and isinstance(raw.get("keys"), list):
        old = set(k for k in raw["keys"] if isinstance(k, str))
    added = (keys - old) if old is not None else set()
    if old != keys:
        _write_json(SEEN_FILE, {"keys": sorted(keys)})
    praw = _read_json(NEW_FILE, None)
    pending = set()
    if isinstance(praw, dict) and isinstance(praw.get("keys"), list):
        pending = set(k for k in praw["keys"] if isinstance(k, str))
    pending = (pending | added) & keys                       # ما اختفى من ملف الأوامر يسقط من القائمة
    if praw is None or set(praw.get("keys", [])) != pending:
        _write_json(NEW_FILE, {"keys": sorted(pending)})
    return pending


def clear_new_pending():
    """The user entered the New list: it will not come back after the panel is closed (only for newer plugins)."""
    praw = _read_json(NEW_FILE, None)
    if isinstance(praw, dict) and praw.get("keys"):
        _write_json(NEW_FILE, {"keys": []})


# ---- ما ثُبّت فعلاً: لقطة قبل/بعد لمجلدات الإضافات والحزم ----
def safe_plugin_dir(path):
    """A plugin folder we are allowed to record / delete: a direct child of Extensions or SystemPlugins."""
    return (isinstance(path, str) and os.path.dirname(path) in PLUGIN_BASES
            and os.path.basename(path) not in ("", ".", ".."))


def read_dirs():
    found = set()
    for base in PLUGIN_BASES:
        try:
            with os.scandir(base) as entries:
                for e in entries:
                    if not e.name.startswith(".") and e.is_dir():
                        found.add(os.path.join(base, e.name))
        except OSError:
            pass
    return found


def read_packages():
    """Names of the installed opkg packages (streams the status file line by line - light on RAM)."""
    names = set()
    path = next((p for p in OPKG_STATUS_FILES if os.path.isfile(p)), None)
    if not path:
        return names
    try:
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            pkg = None
            for line in f:
                if line.startswith("Package:"):
                    pkg = line[8:].strip()
                elif line.startswith("Status:"):
                    if pkg and _STATUS_RE.search(line):
                        names.add(pkg)
                    pkg = None
    except Exception as e:
        dlog_error("read_packages: %s" % e)
    return names


def snapshot_system():
    return read_dirs(), read_packages()


def names_of(dirs, pkgs):
    names = set()
    for d in dirs:
        n = _norm(os.path.basename(d))
        if len(n) >= 3:
            names.add(n)
    for p in pkgs:
        n = _norm(_PKG_PREFIX_RE.sub("", p.lower()))
        if len(n) >= 3:
            names.add(n)
    return names


def name_match(it, names):
    """Matches an item to a plugin already on the box by name (folder names + installed package names)."""
    n = _norm(it.get("name"))
    if len(n) < 3:
        return False
    if n in names:
        return True
    if n.startswith(ACTION_WORDS):          # "Update X" / "Remove X" are actions, not the plugin itself
        return False
    for x in names:
        short, long_ = (n, x) if len(n) <= len(x) else (x, n)
        if len(short) >= 6 and short in long_ and len(short) >= 0.75 * len(long_):
            return True
    return False


def load_installed():
    """{"keys": soft records (set), "items": {key: {"dirs": [...], "pkgs": [...], "ts": n}}} - cached."""
    if _installed["data"] is None:
        raw = _read_json(INSTALLED_FILE, {})
        raw = raw if isinstance(raw, dict) else {}
        keys = set(k for k in raw.get("keys", []) if isinstance(k, str))
        items = {}
        src = raw.get("items")
        for k, rec in (src.items() if isinstance(src, dict) else []):
            if not isinstance(rec, dict):
                continue
            dirs = [d for d in rec.get("dirs", []) if safe_plugin_dir(d)]
            pkgs = [p for p in rec.get("pkgs", []) if isinstance(p, str) and _PKG_RE.match(p)]
            items[k] = {"dirs": dirs, "pkgs": pkgs, "ts": int(rec.get("ts", 0) or 0)}
        hashes = raw.get("hashes")
        hashes = dict((k, v) for k, v in (hashes.items() if isinstance(hashes, dict) else [])
                      if isinstance(k, str) and isinstance(v, str))
        _installed["data"] = {"keys": keys, "items": items, "hashes": hashes}
    return _installed["data"]


def save_installed():
    d = load_installed()
    _write_json(INSTALLED_FILE, {"keys": sorted(d["keys"]), "items": d["items"], "hashes": d["hashes"]})
    _installed["dirty"] = False


def system_state():
    """(folders, packages, normalized names) of the box - cached until the panel is reopened / a run ends."""
    if _installed["sys"] is None:
        dirs, pkgs = snapshot_system()
        _installed["sys"] = (dirs, pkgs, names_of(dirs, pkgs))
    return _installed["sys"]


def reset_installed_cache():
    _installed["data"] = None
    _installed["sys"] = None
    _installed["res"] = {}
    _installed["upd"] = {}


def removable_pkgs(rec):
    """Packages that belong to the plugin itself (enigma2-plugin-*). Libraries pulled in as dependencies are
    left alone; a record with no plugin package and no folder falls back to all of its packages."""
    plug = [p for p in rec["pkgs"] if p.startswith(PLUGIN_PKG_PREFIX)]
    if plug:
        return plug
    return [] if rec["dirs"] else list(rec["pkgs"])


def record_alive(rec, dirs, pkgs):
    return any(d in dirs for d in rec["dirs"]) or any(p in pkgs for p in removable_pkgs(rec))


# ============================ كشف التحديثات ============================
UPDATES_FILE = "/etc/enigma2/majorpanel_updates.json"     # آخر نتيجة فحص (حزم opkg القابلة للترقية)
UPD_CAT = "Updates"
_upd = {"pkgs": set(), "vers": {}, "done": False, "busy": False, "started": False, "applied": True}


def updates_enabled():
    return bool(_state.get("updatecheck", True))


def cmd_hash(it):
    return hashlib.md5((it.get("cmd") or "").encode("utf-8", "ignore")).hexdigest()[:12]


def _scan_upgradable():
    """Thread: refreshes the opkg lists (at most every 12 h) and reads `opkg list-upgradable`."""
    names = set()
    vers = {}
    try:
        st = _read_json(UPDATES_FILE, {})
        st = st if isinstance(st, dict) else {}
        now = time.time()
        low = ["nice", "-n", "19"] if shutil.which("nice") else []          # أقل أولوية: لا يبطّئ الواجهة
        if (_state.get("pkgrefresh", True) and now - float(st.get("update_ts", 0) or 0) > 24 * 3600
                and mem_available_mb() >= 100):
            try:                                    # تحديث قوائم الحزم كي يكون كشف تحديثات الحزم دقيقاً
                subprocess.run(low + ["opkg", "update"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               timeout=120)
            except Exception:
                pass
            st["update_ts"] = now                   # مرة كل 24 ساعة فقط، حتى لو فشل (لا نعيد المحاولة فوراً)
        r = subprocess.run(low + ["opkg", "list-upgradable"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           timeout=60)
        for line in r.stdout.decode("utf-8", "ignore").splitlines():
            parts = line.split(" - ")
            name = parts[0].strip()
            if name and _PKG_RE.match(name):
                names.add(name)
                vers[name] = parts[2].strip()[:40] if len(parts) >= 3 else ""
        st["pkgs"] = sorted(names)
        st["vers"] = vers
        st["ts"] = now
        _write_json(UPDATES_FILE, st)
    except Exception as e:
        dlog_error("update scan: %s" % e)
    _upd["pkgs"] = names
    _upd["vers"] = vers
    _upd["done"] = True
    _upd["busy"] = False
    _upd["applied"] = False


def mem_available_mb():
    """Free RAM in MB (MemAvailable, or free + cached on old kernels); 9999 when unknown."""
    try:
        vals = {}
        with open("/proc/meminfo") as f:
            for line in f:
                k, _, v = line.partition(":")
                if k in ("MemAvailable", "MemFree", "Cached"):
                    vals[k] = int(v.split()[0])
        if "MemAvailable" in vals:
            return vals["MemAvailable"] // 1024
        return (vals.get("MemFree", 0) + vals.get("Cached", 0)) // 1024
    except Exception:
        return 9999


def background_plugin_updates(cats):
    """Worker thread (panel closed): [(key, name, token)] of installed plugins that have an update.
    Light by design: opkg is asked at most once a day and only when there is enough free RAM, and every cache
    this builds is dropped at the end, so nothing stays resident between the checks."""
    out = []
    if not updates_enabled() or _panel_open:
        return None                              # لم يُحسب شيء: لا إضافة ولا حذف
    try:
        st = _read_json(UPDATES_FILE, {})
        age = time.time() - float((st.get("ts", 0) if isinstance(st, dict) else 0) or 0)
        if age > 24 * 3600 and mem_available_mb() >= 100:
            _scan_upgradable()
        else:
            load_update_cache()
        for it, tok in compute_plugin_updates(cats):
            out.append((item_key(it), it["name"], tok))
    except Exception as e:
        dlog_error("background plugin updates: %s" % e)
        out = None
    finally:
        reset_installed_cache()
        _upd["started"] = False                  # the panel will rescan by itself next time it opens
        _upd["loaded"] = False
        _upd["pkgs"] = set()
        _upd["vers"] = {}
        _upd["snap"] = None
    return out


def load_update_cache():
    """Last scan result from disk (cheap, once per session) so the badges are right at the first draw."""
    if _upd.get("loaded"):
        return
    _upd["loaded"] = True
    st = _read_json(UPDATES_FILE, {})
    if isinstance(st, dict):
        _upd["pkgs"] = set(p for p in st.get("pkgs", []) if isinstance(p, str) and _PKG_RE.match(p))
        sv = st.get("vers")
        _upd["vers"] = dict((k, v) for k, v in (sv.items() if isinstance(sv, dict) else [])
                            if isinstance(k, str) and isinstance(v, str))


def start_update_scan():
    """Rescans in a background thread (once per panel session; the panel only reads opkg's local lists)."""
    if not updates_enabled() or _upd["started"]:
        return
    _upd["started"] = True
    _upd["done"] = False
    load_update_cache()
    _upd["busy"] = True
    try:
        th = threading.Thread(target=_scan_upgradable)
        th.daemon = True
        th.start()
    except Exception as e:
        _upd["busy"] = False
        dlog_error("update thread: %s" % e)


def update_info(it):
    """'' when there is no update, else a token that changes with every new version:
    'pkg:<package>:<new version>' (opkg says it can be upgraded) or 'cmd:<hash>' (the install command changed
    in the online list since the panel last installed / saw it)."""
    if not updates_enabled():
        return ""
    load_update_cache()
    key = item_key(it)
    cache = _installed["upd"]
    if key in cache:
        return cache[key]
    tok = ""
    try:
        if installed_checker()(it):
            db = load_installed()
            if _upd["pkgs"]:                    # لا يوجد حزم قابلة للترقية: نتجاوز البحث عن حزم الإضافة
                dirs, pkgs, _names = system_state()
                rec = db["items"].get(key)
                plist = removable_pkgs(rec) if rec else discover_plugin(it, dirs, pkgs)[1]
                for p in plist:
                    if p in _upd["pkgs"]:
                        tok = "pkg:%s:%s" % (p, _upd["vers"].get(p, ""))
                        break
            cur = cmd_hash(it)
            old = db["hashes"].get(key)
            if old is None:
                db["hashes"][key] = cur             # أول مرة نراه: نعتبر النسخة الحالية هي الأساس
                _installed["dirty"] = True
            elif old != cur and not tok:
                tok = "cmd:%s" % cur
    except Exception as e:
        dlog_error("update_info: %s" % e)
    cache[key] = tok
    return tok


def update_available(it):
    return bool(update_info(it))


def compute_plugin_updates(cats):
    """[(item, token)] for every installed item of the given [(category, items)] that has an update."""
    if not updates_enabled():
        return []
    _installed["upd"] = {}
    out = []
    for _cat, items in cats:
        for it in items:
            tok = update_info(it)
            if tok:
                out.append((it, tok))
    flush_installed_hashes()
    return out


def flush_installed_hashes():
    if _installed["dirty"]:
        save_installed()


# ============================ مركز الإشعارات ============================
NOTIFS_FILE = "/etc/enigma2/majorpanel_notifs.json"
NOTIF_MAX = 60
_notifs = {"data": None}


def _notifs_data():
    if _notifs["data"] is None:
        raw = _read_json(NOTIFS_FILE, {})
        raw = raw if isinstance(raw, dict) else {}
        items = []
        for x in (raw.get("items") if isinstance(raw.get("items"), list) else []):
            if isinstance(x, dict) and isinstance(x.get("id"), str) and isinstance(x.get("title"), str):
                items.append({"id": x["id"][:160], "type": str(x.get("type", ""))[:8], "title": x["title"][:120],
                              "text": str(x.get("text", ""))[:200], "ts": int(x.get("ts", 0) or 0)})
        seen = raw.get("seen") if isinstance(raw.get("seen"), list) else []
        _notifs["data"] = {"items": items, "seen": [s_ for s_ in seen if isinstance(s_, str)][-400:]}
    return _notifs["data"]


def _notifs_save():
    d = _notifs_data()
    _write_json(NOTIFS_FILE, {"items": d["items"], "seen": d["seen"][-400:]})


def load_notifs():
    return list(_notifs_data()["items"])


def notif_count():
    return len(_notifs_data()["items"])


def add_notif(nid, kind, title, text):
    """Adds one notification (newest first). An id that was ever added is not added again, even after the user
    deleted it. Returns True when it is new."""
    d = _notifs_data()
    if nid in d["seen"]:
        return False
    d["seen"].append(nid)
    d["items"].insert(0, {"id": nid, "type": kind, "title": title, "text": text, "ts": int(time.time())})
    del d["items"][NOTIF_MAX:]
    _notifs_save()
    return True


def remove_notifs(ids):
    d = _notifs_data()
    ids = set(ids)
    d["items"] = [x for x in d["items"] if x["id"] not in ids]
    _notifs_save()


def prune_update_notifs(valid):
    """valid: {item key: update token} of the updates that are STILL pending. Removes the 'upd' notifications of
    plugins that were updated (or removed) meanwhile, so the list cleans itself."""
    gone = []
    for x in _notifs_data()["items"]:
        if x["type"] == "upd":
            parts = x["id"].split(":", 2)                # upd : <item key> : <token>
            if len(parts) == 3 and valid.get(parts[1]) != parts[2]:
                gone.append(x["id"])
    if gone:
        remove_notifs(gone)
    return len(gone)


def prune_panel_notifs():
    """Drops the 'panel update available' notification once the installed panel is that version or newer."""
    gone = []
    for x in _notifs_data()["items"]:
        if x["type"] == "panel":
            ver = x["id"].split(":", 1)[1] if ":" in x["id"] else ""
            if not is_newer_version(ver, PLUGIN_VERSION):
                gone.append(x["id"])
    if gone:
        remove_notifs(gone)
    return len(gone)


def add_update_notifs_raw(triples):
    """triples: [(item key, name, token)] -> notifications; returns the names that were really new."""
    fresh = []
    for key, name, tok in triples:
        if add_notif("upd:%s:%s" % (key, tok), "upd", name, u"A newer version is available | يتوفر إصدار أحدث"):
            fresh.append(name)
    return fresh


def add_update_notifs(pairs):
    """pairs: [(item, token)] -> notifications; returns the names that were really new."""
    fresh = []
    for it, tok in pairs:
        if add_notif("upd:%s:%s" % (item_key(it), tok), "upd", it["name"], u"A newer version is available | يتوفر إصدار أحدث"):
            fresh.append(it["name"])
    return fresh


# ============================ النسخ الاحتياطي ============================
BACKUP_PREFIX = "MajorPanel_backup_"
BACKUP_KEEP = 5
BACKUP_FILES = (("settings", SETTINGS_FILE), ("favs", FAV_FILE), ("installed", INSTALLED_FILE),
                ("seen", SEEN_FILE), ("new", NEW_FILE))
BACKUP_INTERNAL = "/etc/enigma2/majorpanel_backups"


def backup_locations():
    """[(folder, label)]: internal flash + every mounted writable storage under /media."""
    out = [(BACKUP_INTERNAL, u"Internal  (/etc/enigma2)")]
    try:
        for name in sorted(os.listdir("/media")):
            p = os.path.join("/media", name)
            if os.path.isdir(p) and (os.path.ismount(p) or os.path.islink(p)) and os.access(p, os.W_OK):
                out.append((os.path.join(p, "MajorPanel"), u"%s  (/media/%s)" % (name.upper(), name)))
    except OSError:
        pass
    return out


def backup_label(folder):
    for path, label in backup_locations():
        if path == folder:
            return label
    return u"%s  (not found)" % folder


def list_backups(folder):
    try:
        names = [n for n in os.listdir(folder) if n.startswith(BACKUP_PREFIX) and n.endswith(".json")]
    except OSError:
        return []
    return sorted(names, reverse=True)              # الاسم يحمل التاريخ: الأحدث أولاً


def make_backup(folder):
    """Writes MajorPanel_backup_<date>.json (settings, favorites, install records ...). Returns (path, file count)."""
    data = {"app": "MajorPanel", "format": 1, "created": int(time.time()), "files": {}}
    for key, path in BACKUP_FILES:
        v = _read_json(path, None)
        if v is not None:
            data["files"][key] = v
    os.makedirs(folder, exist_ok=True)
    target = os.path.join(folder, BACKUP_PREFIX + time.strftime("%Y%m%d_%H%M%S") + ".json")
    if not _write_json(target, data):
        raise IOError("cannot write to %s" % folder)
    for old in list_backups(folder)[BACKUP_KEEP:]:
        try:
            os.remove(os.path.join(folder, old))
        except OSError:
            pass
    return target, len(data["files"])


def restore_backup(path):
    """Puts a backup file back. Returns the number of restored files."""
    data = _read_json(path, None)
    if not isinstance(data, dict) or data.get("app") != "MajorPanel" or not isinstance(data.get("files"), dict):
        raise ValueError("not a Major Panel backup")
    n = 0
    for key, dest in BACKUP_FILES:
        v = data["files"].get(key)
        if isinstance(v, (dict, list)) and _write_json(dest, v):
            n += 1
    reset_installed_cache()
    load_settings()
    return n


def backup_stamp(name):
    """MajorPanel_backup_20261121_182233.json -> '2026-11-21  18:22'"""
    m = re.search(r"(\d{4})(\d{2})(\d{2})_(\d{2})(\d{2})", name)
    return "%s-%s-%s  %s:%s" % m.groups() if m else name


def installed_checker():
    """check(item) -> True when the item is on the box: either the panel recorded it (a recorded folder / package
    still exists), or a plugin folder / package already on the receiver matches its name (plugins installed
    by other means). Results are cached until the panel is reopened or a run ends."""
    db = load_installed()
    dirs, pkgs, names = system_state()
    res = _installed["res"]

    def check(it):
        key = item_key(it)
        if key not in res:
            rec = db["items"].get(key)
            res[key] = record_alive(rec, dirs, pkgs) if rec is not None else name_match(it, names)
        return res[key]
    return check


def record_install(it, before, after, rc):
    """Compares the box before / after an install. Returns (kind, new folders, new packages):
    'new' = something new appeared (recorded, Uninstall becomes possible); 'soft' = exit code 0, nothing new,
    but a plugin with that name is on the box (e.g. a re-install); None = nothing to record."""
    key = item_key(it)
    if rc == 0:                                   # ما نُفِّذ الآن هو آخر نسخة: نحفظ بصمة أمر التثبيت لكشف التحديثات
        db0 = load_installed()
        h = cmd_hash(it)
        if db0["hashes"].get(key) != h:
            db0["hashes"][key] = h
            save_installed()
    new_dirs = sorted(d for d in after[0] - before[0] if safe_plugin_dir(d))
    new_pkgs = sorted(p for p in after[1] - before[1] if _PKG_RE.match(p))
    db = load_installed()
    if new_dirs or new_pkgs:
        old = db["items"].get(key) or {"dirs": [], "pkgs": []}
        dirs = sorted(set(d for d in old["dirs"] if d in after[0]) | set(new_dirs))
        pkgs = sorted(set(p for p in old["pkgs"] if p in after[1]) | set(new_pkgs))
        db["items"][key] = {"dirs": dirs, "pkgs": pkgs, "ts": int(time.time())}
        db["keys"].discard(key)
        save_installed()
        return "new", new_dirs, new_pkgs
    if rc == 0:
        if key in db["items"]:
            return "soft", [], []
        if key in db["keys"] or name_match(it, names_of(after[0], after[1])):
            if key not in db["keys"]:
                db["keys"].add(key)
                save_installed()
            return "soft", [], []
    return None, [], []


# مجلدات لا تُحذف أبداً حتى لو تطابق اسمها (البانل نفسها + أساسيات النظام)
PROTECTED_PLUGIN_DIRS = ("majorpanel", "pluginbrowser", "softwaremanager", "skinselector", "systemplugins",
                         "extensions", "commandserver", "positionersetup", "satfinder", "videomode", "hdmicec")


def discover_plugin(it, dirs, pkgs):
    """Finds the plugin on the box BY NAME (works for plugins the panel did not install): its plugin package(s)
    (enigma2-plugin-* only - libraries / dependencies are never touched) and its folder(s) under Extensions /
    SystemPlugins. Returns (folders, packages)."""
    d = [x for x in sorted(dirs)
         if safe_plugin_dir(x) and _norm(os.path.basename(x)) not in PROTECTED_PLUGIN_DIRS
         and name_match(it, set([_norm(os.path.basename(x))]))]
    p = [x for x in sorted(pkgs)
         if x.startswith(PLUGIN_PKG_PREFIX) and _PKG_RE.match(x)
         and _norm(_PKG_PREFIX_RE.sub("", x.lower())) not in PROTECTED_PLUGIN_DIRS
         and name_match(it, set([_norm(_PKG_PREFIX_RE.sub("", x.lower()))]))]
    return d, p


def uninstall_info(it):
    """Everything the panel may remove for this item: {"dirs": [...], "pkgs": [...]} or None (not on the box).
    = what the panel recorded when it installed it + whatever matches the plugin's name on the receiver now."""
    dirs, pkgs, _ = system_state()
    rec = load_installed()["items"].get(item_key(it))
    d, p = discover_plugin(it, dirs, pkgs)
    if rec:
        d += [x for x in rec["dirs"] if x in dirs and safe_plugin_dir(x) and x not in d
              and _norm(os.path.basename(x)) not in PROTECTED_PLUGIN_DIRS]
        p += [x for x in removable_pkgs(rec) if x in pkgs and _PKG_RE.match(x) and x not in p]
    return {"dirs": d, "pkgs": p} if (d or p) else None


def build_uninstall_cmd(info):
    """Shell script: 1) opkg remove of the whole plugin package (dependencies / libraries are NOT removed: no
    --autoremove and no --force-depends), 2) delete the plugin folder(s) that are left (or that never had a package)."""
    out = []
    for p in info["pkgs"]:
        q = shlex.quote(p)
        out.append("printf '\\033[1;36m> Removing package %s\\033[0m\\n' " + q)
        out.append("opkg remove " + q + " 2>&1")
    for d in info["dirs"]:
        q = shlex.quote(d)
        out.append("if [ -d %s ]; then printf '\\033[1;36m> Removing folder %s\\033[0m\\n' %s; rm -rf %s; fi"
                   % (q, "%s", shlex.quote(os.path.basename(d)), q))
    out.append("sync")
    return "\n".join(out)


def finish_uninstall(it, after):
    """After an uninstall run: True when nothing of the plugin is left (the record is dropped), else keeps what is left."""
    db = load_installed()
    key = item_key(it)
    rec = db["items"].get(key)
    found_d, found_p = discover_plugin(it, after[0], after[1])
    left_d = set(found_d) | set(d for d in (rec["dirs"] if rec else []) if d in after[0])
    left_p = set(found_p) | set(p for p in (removable_pkgs(rec) if rec else []) if p in after[1])
    if not left_d and not left_p:
        if rec:
            db["items"].pop(key, None)
        db["keys"].discard(key)
        save_installed()
        return True
    if rec:
        rec["dirs"] = sorted(left_d)
        rec["pkgs"] = [p for p in rec["pkgs"] if p in after[1]]
        save_installed()
    return False


# ---- حارس الأوامر الخطرة ----
SAFE_RM_PREFIXES = ("/tmp/", "/var/volatile/", "/var/tmp/")
SAFE_CWDS = ("/tmp", "/var/volatile", "/var/volatile/tmp", "/var/tmp")
_SEG_SPLIT_RE = re.compile(r"\|\||&&|[;|&\n]")
_WRAPPERS = ("sudo", "busybox", "nohup", "command", "exec", "time", "nice", "env")
_B = r"(?:^|[\s;&|(/])"
_E = r"(?=[\s;&|)]|$)"
DANGER_REGEX = (
    (2, "mkfs", re.compile(_B + r"(?:mkfs(?:\.\w+)?|mke2fs|mkdosfs|mkntfs)" + _E),
     u"تهيئة قرص | formats a disk"),
    (2, "fdisk / parted / wipefs", re.compile(_B + r"(?:fdisk|sfdisk|cfdisk|gdisk|sgdisk|parted|wipefs|shred)" + _E),
     u"تعديل أو مسح الأقراص | partition / wipe tools"),
    (2, "> /dev/sdX", re.compile(r">\s*/dev/(?:sd|hd|mmcblk|mtd|ubi|nand)"),
     u"كتابة مباشرة على قرص | raw write to a device"),
    (2, "flash tools", re.compile(_B + r"(?:flash_erase(?:all)?|flashcp|nandwrite|ubiformat|ubirmvol|ubirsvol|ubimkvol|ubidetach)" + _E),
     u"مسح أو كتابة الفلاش | flash erase / write"),
    (2, "fork bomb", re.compile(r":\s*\(\s*\)\s*\{"),
     u"قنبلة عمليات | fork bomb"),
    (2, "chmod / chown -R /", re.compile(_B + r"(?:chmod|chown)\s+(?:-\w+\s+)*-\w*R\w*\s+(?:\S+\s+)?/(?:\s|\*|$)"),
     u"تغيير صلاحيات النظام كله | recursive chmod / chown on /"),
    (1, "--force-depends", re.compile(r"--force-(?:depends|removal-of-dependent-packages)"),
     u"إزالة حزم بالقوة | forced package removal"),
)
DD_RE = re.compile(_B + r"dd\s+(?:\w+=\S*\s*)+")


def _tokens(seg):
    try:
        return shlex.split(seg, posix=True)
    except ValueError:
        return seg.split()


def _norm_path(p):
    p = re.sub(r"/+", "/", p.strip())
    return p.rstrip("/") if len(p) > 1 else p


def _rm_risk(tokens, cwd_safe):
    """0 = harmless, 1 = recursive delete (caution), 2 = recursive delete of a system path / everything (critical)."""
    i = 0
    while i < len(tokens) and (re.match(r"^[A-Za-z_]\w*=", tokens[i]) or tokens[i] in _WRAPPERS):
        i += 1
    if i >= len(tokens) or os.path.basename(tokens[i]) != "rm":
        return 0
    recursive, targets, endopts = False, [], False
    for a in tokens[i + 1:]:
        if not endopts and a == "--":
            endopts = True
        elif not endopts and a.startswith("--"):
            recursive = recursive or a == "--recursive"
        elif not endopts and a.startswith("-") and len(a) > 1:
            recursive = recursive or ("r" in a[1:] or "R" in a[1:])
        else:
            targets.append(a)
    if not recursive:
        return 0
    worst = 0
    for t in targets:
        p = _norm_path(t)
        base = re.sub(r"(?:/\*+|/\.\*)$", "", p)
        if p in ("", "/", "/*", "~", "~/*", "$HOME", "$HOME/*", "${HOME}", "${HOME}/*", ".", "..", "/."):
            worst = 2
        elif (p.startswith("/") and ".." not in p and len([c for c in base.split("/") if c]) <= 2
              and not (base + "/").startswith(SAFE_RM_PREFIXES) and base not in SAFE_CWDS):
            worst = 2                                          # /etc  /usr/lib  /media/hdd  /etc/enigma2 ...
        elif p.startswith(SAFE_RM_PREFIXES) and ".." not in p and "$" not in p:
            continue                                           # مجلد مؤقت: لا مشكلة
        elif not p.startswith(("/", "~", "$")) and cwd_safe and ".." not in p:
            continue                                           # ملف نسبي بعد cd /tmp
        else:
            worst = max(worst, 1)
    return worst


def scan_danger(cmd):
    """Looks for destructive patterns in a command. Returns [(level, label, text)], most serious first
    (level 2 = critical, 1 = caution). An empty list means nothing suspicious was found."""
    found = {}

    def add(level, label, text):
        if label not in found or found[label][0] < level:
            found[label] = (level, label, text)
    cmd = cmd or ""
    for level, label, rx, text in DANGER_REGEX:
        if rx.search(cmd):
            add(level, label, text)
    m = DD_RE.search(cmd)
    if m:
        add(2 if "of=/dev/" in m.group(0) else 1, "dd", u"كتابة خام بالأمر dd | raw write with dd")
    cwd_safe = False
    for seg in _SEG_SPLIT_RE.split(cmd):
        toks = _tokens(seg)
        if not toks:
            continue
        if toks[0] == "cd" and len(toks) > 1:
            where = _norm_path(toks[1])
            cwd_safe = where in SAFE_CWDS or (where + "/").startswith(SAFE_RM_PREFIXES)
            continue
        lvl = _rm_risk(toks, cwd_safe)
        if lvl:
            add(lvl, "rm -rf", u"حذف متكرر للملفات | recursive delete")
    return sorted(found.values(), key=lambda x: -x[0])


def danger_text(bad):
    """Warning text for the extra confirmation. bad = [(item, findings)]. Shows the pattern names only - never the command."""
    lines = [u"تحذير! فيها عمليات خطرة قد تتلف بياناتك أو تعطّل الجهاز", u"WARNING: potentially destructive operations", u""]
    for it, found in bad[:6]:
        if len(bad) > 1:
            lines.append(it.get("name", ""))
        for level, label, text in found:
            lines.append(u"  - %s : %s%s" % (label, text, u"   (CRITICAL)" if level >= 2 else u""))
    if len(bad) > 6:
        lines.append(u"... +%d" % (len(bad) - 6))
    lines += [u"", u"هل تريد المتابعة رغم ذلك؟", u"Continue anyway?"]
    return u"\n".join(lines)


def ask(session, callback, text, default=True, warn=False):
    """Yes / No box. default=False puts the cursor on No; warn=True uses the warning icon."""
    kw = {}
    if not default:
        kw["default"] = False
    if warn:
        kw["picon"] = MessageBox.TYPE_WARNING
    try:
        session.openWithCallback(callback, MessageBox, text, MessageBox.TYPE_YESNO, **kw)
    except TypeError:
        session.openWithCallback(callback, MessageBox, text, MessageBox.TYPE_YESNO)


def reset_ui():
    """Called when the panel is really closed (not when it only reopens after a settings change)."""
    _ui["filter"] = 0
    _ui["queue"][:] = []
    _ui["new"].clear()


def parse_version_text(text):
    """Version from the first non-empty line of Version.txt. Accepts '4', '4.1', 'V4.1', '4,1' (typo), a BOM,
    blank lines and trailing notes (e.g. '4.1  - new theme'). Returns '' when there is no usable number."""
    text = (text or u"").lstrip(u"\ufeff").strip()
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        m = re.match(r"^[vV]?\s*([0-9]+(?:\s*[.,]\s*[0-9]+)*)(?![0-9A-Za-z])", line)
        if m:
            return re.sub(r"\s+", "", m.group(1)).replace(",", ".")
        m = re.match(r"^[vV]?\s*([0-9A-Za-z._-]{1,20})\s*$", line)
        return m.group(1) if m else ""
    return ""


def same_version(a, b):
    """'4' and '4.0' are the same version; non numeric versions are compared as text."""
    num = re.compile(r"^[0-9]+(?:\.[0-9]+)*$")
    if num.match(a) and num.match(b):
        pa = [int(x) for x in a.split(".")]
        pb = [int(x) for x in b.split(".")]
        while pa and pa[-1] == 0:
            pa.pop()
        while pb and pb[-1] == 0:
            pb.pop()
        return pa == pb
    return a.strip().lower() == b.strip().lower()


def fetch_remote_version(holder):
    """Worker thread: reads Version.txt from GitHub. holder gets ver (str) or error, then done=True."""
    try:
        v = parse_version_text(_fetch(VERSION_URL, timeout=4))
        if v:
            holder["ver"] = v
        else:
            holder["error"] = "bad version file"
    except Exception as e:
        holder["error"] = str(e)
    holder["done"] = True


def _fetch_limited_bytes(url, limit, timeout):
    ctx = ssl._create_unverified_context()
    sep = "&" if "?" in url else "?"
    req = Request(url + sep + "t=%d" % int(time.time()),
                  headers={"User-Agent": "MajorPanel/1.0", "Cache-Control": "no-cache"})
    with urlopen(req, timeout=timeout, context=ctx) as response:
        raw = response.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("download exceeds size limit")
    return raw


def fetch_plugin_image_map():
    raw = _fetch_limited_bytes(PLUGIN_IMAGES_URL, 128 * 1024, timeout=5)
    return normalize_plugin_image_map(json.loads(raw.decode("utf-8")))


def fetch_plugin_image(url):
    return validate_plugin_png(_fetch_limited_bytes(url, MAX_PLUGIN_IMAGE_BYTES, timeout=8))


def _plugin_keys_from_commands(text):
    if "+++" not in text:
        raise ValueError("bad command list")
    names = plugin_names_by_key(parse_commands(text))
    if not names:
        raise ValueError("command list contains no plugins")
    return set(names), names


def check_background_notifications():
    """Fetch and compare small metadata files; called only by the boot-time timer."""
    remote_version = parse_version_text(_fetch(VERSION_URL, timeout=5))
    if not re.match(r"^[0-9]+(?:\.[0-9]+)*$", remote_version):
        raise ValueError("bad remote version")
    command_text = _fetch(COMMANDS_URL, timeout=8)
    if "+++" not in command_text:
        raise ValueError("bad command list")
    cats = parse_commands(command_text)                 # مرة واحدة فقط
    remote_names = plugin_names_by_key(cats)
    if not remote_names:
        raise ValueError("command list contains no plugins")
    remote_keys = set(remote_names)

    previous = _read_json(NOTIFICATION_STATE_FILE, None)
    if isinstance(previous, dict) and isinstance(previous.get("plugins"), list):
        previous_keys = set(str(key) for key in previous["plugins"])
        previous_version = previous.get("version", PLUGIN_VERSION)
    else:
        cached = read_cache()
        if cached:
            previous_keys, _previous_names = _plugin_keys_from_commands(cached)
        else:
            previous_keys = remote_keys
        previous_version = PLUGIN_VERSION

    new_keys = added_plugin_keys(previous_keys, remote_keys)
    update_pending = is_newer_version(remote_version, PLUGIN_VERSION)          # أحدث من النسخة المثبّتة فعلاً
    update_available = update_pending and not same_version(remote_version, str(previous_version))   # رسالة مرة لكل إصدار
    if not _write_json(NOTIFICATION_STATE_FILE, {
            "version": remote_version,
            "plugins": sorted(remote_keys),
    }):
        raise IOError("could not save notification state")
    updates = background_plugin_updates(cats)
    del cats
    return {
        "version": remote_version,
        "update": update_available,
        "update_pending": update_pending,
        "new_plugins": [remote_names[key] for key in new_keys if remote_names.get(key)],
        "updates": updates,
    }


_notification_timer = None
_notification_timer_connection = None
_notification_checking = False
_panel_open = False
_pending_notification_result = None


def _show_background_notifications(result):
    lines = []
    if result["update"]:
        lines.append(u"يتوفر تحديث جديد للوحة Major Enigma Panel (V%s)." % result["version"])
    names = result["new_plugins"]
    if names:
        shown = names[:5]
        lines.append(u"توجد إضافات جديدة: %s%s" % (
            u"، ".join(shown),
            u" وغيرها" if len(names) > len(shown) else "",
        ))
    upd = result.get("plugin_updates") or []
    if upd and _state.get("updatealert", True):
        shown = upd[:5]
        lines.append(u"توجد تحديثات للإضافات: %s%s" % (
            u"، ".join(shown),
            u" وغيرها" if len(upd) > len(shown) else "",
        ))
    if lines:
        try:
            AddNotification(MessageBox, u"\n".join(lines), type=MessageBox.TYPE_INFO, timeout=12)
        except Exception as e:
            dlog_error("notification display: %s" % e)


def _show_pending_notifications():
    global _pending_notification_result
    if not _state.get("notifications", DEFAULT_SETTINGS["notifications"]):
        _pending_notification_result = None
    elif not _panel_open and _pending_notification_result:
        result = _pending_notification_result
        _pending_notification_result = None
        _show_background_notifications(result)


def _notification_result(result):
    global _notification_checking, _pending_notification_result
    _notification_checking = False
    if not _state.get("notifications", DEFAULT_SETTINGS["notifications"]):
        _pending_notification_result = None
        return
    try:                                        # مركز الإشعارات: يُسجَّل كل جديد (حتى والبانل مفتوح)
        result["plugin_updates"] = []
        if result.get("update_pending"):
            add_notif("panel:%s" % result["version"], "panel", u"Panel update | تحديث البانل",
                      u"Major Enigma Panel V%s is available" % result["version"])
        for name in result.get("new_plugins") or []:
            add_notif("new:%s" % name.lower(), "new", name, u"New plugin | إضافة جديدة")
        ups = result.pop("updates", None)
        if ups is not None:                     # فُحصت الإضافات فعلاً: نضيف الجديد ونحذف ما تم تحديثه
            result["plugin_updates"] = add_update_notifs_raw(ups)
            prune_update_notifs(dict((k, tok) for k, _n, tok in ups))
        prune_panel_notifs()
    except Exception as e:
        dlog_error("notification center: %s" % e)
    if _panel_open:
        _pending_notification_result = result
        return
    _show_background_notifications(result)


def _notification_failed(failure):
    global _notification_checking
    _notification_checking = False
    try:
        dlog_error("background notification check: %s" % failure.getErrorMessage())
    except Exception:
        dlog_error("background notification check failed")


def _notification_tick():
    global _notification_checking
    if not _state.get("notifications", DEFAULT_SETTINGS["notifications"]):
        return
    if _notification_timer:
        delay = 60 * 1000 if _panel_open else NOTIFICATION_INTERVAL_MS
        _notification_timer.start(delay, True)
    if _panel_open:
        return
    if _notification_checking:
        return
    _notification_checking = True
    deferToThread(check_background_notifications).addCallbacks(
        _notification_result, _notification_failed)


def configure_notification_monitor():
    global _notification_timer, _notification_timer_connection
    if not _state.get("notifications", DEFAULT_SETTINGS["notifications"]):
        if _notification_timer:
            _notification_timer.stop()
        return
    if _notification_timer is None:
        _notification_timer = eTimer()
        try:
            _notification_timer.callback.append(_notification_tick)
        except AttributeError:
            _notification_timer_connection = _notification_timer.timeout.connect(_notification_tick)
    _notification_timer.start(60 * 1000, True)


_ram_timer = None
_ram_timer_connection = None
_ram_busy = False
_autoram = {"last": 0.0, "gain": 0, "runs": 0}


def _ram_done(result):
    global _ram_busy
    _ram_busy = False
    try:
        before, after = result
        _autoram["gain"] = after["free"] - before["free"]
        _autoram["runs"] += 1
    except Exception:
        pass
    return None


def _ram_failed(failure):
    global _ram_busy
    _ram_busy = False
    try:
        dlog_error("auto free RAM: %s" % failure.getErrorMessage())
    except Exception:
        pass
    return None


def _ram_tick():
    """Every minute: cheap /proc/meminfo read; the cleaning itself runs in a worker thread, without sync()."""
    global _ram_busy
    mode = _state.get("autoram", "off")
    if mode not in ("low", "30min"):
        return
    if _ram_timer:
        _ram_timer.start(60 * 1000, True)
    now = time.time()
    if _ram_busy or now - _autoram["last"] < (1800 if mode == "30min" else 600):
        return
    if mode == "low":
        m = ram_summary()
        if m["avail"] >= max(60, int(m["total"] * 0.12)):          # ذاكرة كافية: لا شيء
            return
    _ram_busy = True
    _autoram["last"] = now
    deferToThread(free_ram, False).addCallbacks(_ram_done, _ram_failed)


def configure_ram_monitor():
    global _ram_timer, _ram_timer_connection
    if _state.get("autoram", "off") not in ("low", "30min"):
        if _ram_timer:
            _ram_timer.stop()
        return
    if _ram_timer is None:
        _ram_timer = eTimer()
        try:
            _ram_timer.callback.append(_ram_tick)
        except AttributeError:
            _ram_timer_connection = _ram_timer.timeout.connect(_ram_tick)
    _ram_timer.start(60 * 1000, True)


def notification_autostart(reason, **kwargs):
    if reason == 0:
        load_settings()
        configure_notification_monitor()
        configure_ram_monitor()
        _remote["session"] = kwargs.get("session")
        configure_remote_server()
    else:
        if _notification_timer:
            _notification_timer.stop()
        if _ram_timer:
            _ram_timer.stop()
        stop_remote_server()


def update_item():
    return {"name": u"Major Enigma Panel", "cmd": UPDATE_CMD, "author": "", "desc": "", "cat": ""}


# --------------------------------- عرض القائمة (List) -------------------------
def plugin_description_skin():
    c = tc()
    parts = [
        '<screen name="MajorPanelPluginDescription" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((130, 70, 1660, 900), c["card"], 28),
        box((130, 70, 1660, 90), c["card2"], 28),
        wid("p_title", (180, 90, 1500, 54), font=40, fg=c["hi"], valign="center"),
        pixw("p_image", (190, 220, 540, 430), z=3),
        wid("p_name", (780, 220, 930, 110), font=64, fg=c["hi"], valign="center"),
        wid("p_author", (780, 340, 930, 52), font=34, fg=c["second"], valign="center"),
        wid("p_category", (780, 395, 930, 44), font=28, fg=c["acc"], valign="center"),
        box((760, 455, 980, 2), c["line"], z=2),
        wid("p_desc_h", (780, 466, 930, 38), font=28, fg=c["acc"], halign="right", valign="center"),
        wid("p_desc", (780, 510, 930, 370), font=42, fg=c["text"], halign="right", valign="top"),
        wid("p_hint", (180, 900, 1560, 42), font=24, fg=c["muted"], bg=c["bg"], halign="center", valign="center"),
        '</screen>',
    ]
    return "\n".join(parts)


class PluginDescriptionScreen(Screen):
    def __init__(self, session, item, image_pixmap=None):
        self.skin = plugin_description_skin()
        Screen.__init__(self, session)
        self.item = item
        self.imagePixmap = image_pixmap
        self["p_title"] = Label(u"تفاصيل الإضافة | Plugin details")
        self["p_image"] = Pixmap()
        self["p_name"] = Label(item.get("name", ""))
        self["p_author"] = Label((u"by " + item.get("author", "")) if item.get("author") else "")
        self["p_category"] = Label(item.get("cat", ""))
        self["p_desc_h"] = Label(u"شرح الإضافة | Description")
        self["p_desc"] = Label(item.get("desc") or u"لا يتوفر شرح لهذه الإضافة | No description available.")
        self["p_hint"] = Label(u"EXIT / OK / 0 للعودة")
        self["actions"] = ActionMap(
            ["OkCancelActions", "NumberActions"],
            {"cancel": self.close, "ok": self.close, "0": self.close}, -1)
        self.onLayoutFinish.append(self.showPluginImage)
        self.onClose.append(self.releaseImage)

    def releaseImage(self):
        release_actions(self["actions"])
        try:
            instance = self["p_image"].instance
            if instance:
                instance.hide()
                instance.setPixmap(None)
        except Exception as e:
            dlog_error("description image cleanup: %s" % e)
        self.imagePixmap = None
        self.item = None

    def showPluginImage(self):
        pixmap = self.imagePixmap
        if not pixmap:
            try:
                pixmap = LoadPixmap(DEFAULT_POSTER_PATH)
            except Exception as e:
                dlog_error("description poster: %s" % e)
        if pixmap and self["p_image"].instance:
            self["p_image"].instance.setPixmap(pixmap)
            self["p_image"].instance.show()

    def pageUp(self):
        self["p_desc"].pageUp()

    def pageDown(self):
        self["p_desc"].pageDown()


class ListPanel(PanelBase):
    HINT = ("LEFT/RIGHT : section   OK : install   1 : fav   2 : filter   3 : select   4 : uninstall   "
            "0/5 : desc   6 : alerts   7 : RAM   8 : free RAM   BLUE : refresh   MENU : settings   INFO : info")

    def buildSkin(self):
        c = tc()
        sa_c, sa_i = sel_attr("cats", 390, 84), sel_attr("items", 770, 100)
        lst = ('<widget name="%s" %s backgroundColor="%s" backgroundColorSelected="%s" foregroundColor="%s" '
               'foregroundColorSelected="#FFFFFF" scrollbarMode="showNever"%s transparent="0" zPosition="2"/>')
        parts = [
            '<screen name="MajorPanelList" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
            header_xml(),
            box((40, 135, 420, 800), c["card"], 24),
            lst % ("cats", rect(55, 150, 390, 770), c["card"], c["card"] if sa_c else c["sel"], c["text"], sa_c),
            box((485, 135, 800, 800), c["card"], 24),
            lst % ("items", rect(500, 150, 770, 770), c["card"], c["card"] if sa_i else c["sel"], c["text"], sa_i),
            box((1310, 135, 570, 430), c["card"], 24),
            wid("d_cat", (1340, 153, 360, 40), font=26, fg=c["acc"]),
            wid("d_count", (1700, 153, 150, 40), font=26, fg=c["muted"], halign="right"),
            wid("d_name", (1340, 198, 390, 100), font=38, fg=c["hi"], valign="top"),
            pixw("d_plugin_frame", (1732, 194, 120, 120), z=3),
            pixw("d_plugin_img", (1740, 202, 105, 105), z=4),
            wid("d_author", (1340, 302, 510, 40), font=28, fg=c["second"]),
            box((1340, 352, 510, 2), c["line"], z=2),
            wid("d_desc_h", (1340, 364, 510, 34), font=24, fg=c["acc"], halign="right"),
            wid("d_desc", (1340, 402, 510, 150), font=32, fg=c["text"], halign="right", valign="top"),
            box((1310, 575, 570, 360), c["card"], 24),
            device_xml(self.DEV),
            buttons_xml(),
            '</screen>',
        ]
        return "\n".join(parts)

    def createViewWidgets(self):
        self["cats"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        self["items"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        for name, big, small, h in (("cats", 28, 24, 84), ("items", 34, 26, 100)):
            lst = self[name].l
            lst.setFont(0, gFont("Regular", s(big)))
            lst.setFont(1, gFont("Regular", s(small)))
            lst.setFont(2, gFont("Regular", s(20)))
            lst.setItemHeight(s(h))
        self["d_cat"] = Label("")
        self["d_count"] = Label("")
        self["d_name"] = Label("")
        self["d_author"] = Label("")
        self["d_desc_h"] = Label(u"شرح الإضافة")
        self["d_desc"] = Label("")
        self.pluginImageWidget = "d_plugin_img"
        self.pluginImageFrameWidget = "d_plugin_frame"
        self["d_plugin_frame"] = Pixmap()
        self["d_plugin_img"] = Pixmap()

    def buildView(self, keepCat=None):
        self.categoriesFor(keepCat)
        t = self.t
        txt, mut, sec = hexint(t["text"]), hexint(t["muted"]), hexint(t["second"])
        rows = []
        for n, items in self.cats:
            row = [n]
            icon = get_icon(n, 48)
            if icon:
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(18), s(20)), size=(s(44), s(44)),
                                                             png=icon, flags=BT_SCALE))
            row.append(MultiContentEntryText(pos=(s(76), 0), size=(s(236), s(84)), font=0,
                                             flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=n,
                                             color=txt, color_sel=selfg()))
            row.append(MultiContentEntryText(pos=(s(316), 0), size=(s(62), s(84)), font=1,
                                             flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER, text=str(len(items)),
                                             color=mut, color_sel=selfg()))
            rows.append(row)
        self["cats"].setList(rows)
        self["cats"].moveToIndex(self.catIdx)
        self.fillItems()

    def fillItems(self, index=0):
        t = self.t
        txt, sec = hexint(t["text"]), hexint(t["second"])
        acc = hexint(ring_hex(t))
        warn, okc = hexint(t["warn"]), hexint(t["ok"])
        items = self.curItems()
        check = installed_checker()
        favs = load_favs()
        qpos = dict((k, i + 1) for i, k in enumerate(_ui["queue"]))
        newk = _ui["new"]
        pill = pix("pill")
        pt_i, pt_d, pt_u = pix("pt_insta_l"), pix("pt_insd_l"), pix("pt_upd_l")   # Modern: gradient words
        star = badge_pix("star_small")
        tick = badge_pix("check_small")
        rows = []
        for it in items:
            done = check(it)
            key = item_key(it)
            isfav = key in favs and star is not None
            isq = key in qpos and tick is not None
            isnew = key in newk
            row = [it,
                   MultiContentEntryText(pos=(s(24), s(8)), size=(s(470 if (isfav or isq) else 540), s(46)), font=0,
                                         flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=it["name"],
                                         color=txt, color_sel=selfg()),
                   MultiContentEntryText(pos=(s(24), s(56)), size=(s(330 if (isnew or isq) else 540), s(36)), font=1,
                                         flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER,
                                         text=it["author"] or it["cat"],
                                         color=sec, color_sel=selsub())]
            if isfav:                                           # نجمة المفضلة
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(498), s(14)), size=(s(30), s(30)),
                                                             png=star, flags=BT_SCALE))
            if isq:                                             # محدد للتثبيت المتعدد + رقمه
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(532), s(14)), size=(s(30), s(30)),
                                                             png=tick, flags=BT_SCALE))
                row.append(MultiContentEntryText(pos=(s(360), s(56)), size=(s(96), s(36)), font=2,
                                                 flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER,
                                                 text=u"#%d" % qpos[key], color=okc, color_sel=okc))
            if isnew:                                           # شارة NEW
                row.append(MultiContentEntryText(pos=(s(462), s(56)), size=(s(100), s(36)), font=2,
                                                 flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER,
                                                 text=u"NEW", color=warn, color_sel=warn))
            if pill:
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(574), s(28)), size=(s(180), s(44)),
                                                             png=pill, flags=BT_SCALE))
            upd = bool(done) and update_available(it)
            ptx = pt_u if upd else (pt_d if done else pt_i)
            if ptx:
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(574), s(28)), size=(s(180), s(44)),
                                                             png=ptx, flags=BT_SCALE))
            else:
                row.append(MultiContentEntryText(pos=(s(574), s(28)), size=(s(180), s(44)), font=2,
                                                 flags=RT_HALIGN_CENTER | RT_VALIGN_CENTER,
                                                 text="UPDATE" if upd else ("INSTALLED" if done else "INSTALL"),
                                                 color=warn if upd else acc, color_sel=warn if upd else acc))
            rows.append(row)
        self["items"].setList(rows)
        if rows:
            self["items"].moveToIndex(min(max(index, 0), len(rows) - 1))
        self.updateDetails()

    def refreshInstalled(self):
        """Redraw the rows (badges / marks) and keep the selected row."""
        self.fillItems(self.selIndex())

    def selIndex(self):
        return self["items"].getSelectionIndex() if self["items"].list else 0

    def placeIndex(self, idx):
        if self["items"].list:
            self["items"].moveToIndex(min(max(idx, 0), len(self["items"].list) - 1))
            self.updateDetails()

    def stepNext(self):
        lst = self["items"]
        if lst.list and lst.getSelectionIndex() < len(lst.list) - 1:
            self.keyDown()

    def currentItem(self):
        cur = self["items"].getCurrent()
        return cur[0] if cur else None

    def updateDetails(self):
        it = self.currentItem()
        if not it:
            for k in ("d_cat", "d_count", "d_name", "d_author"):
                self[k].setText("")
            self.updatePluginImage(None)
            if _ui["filter"]:
                self["d_cat"].setText(FILTERS[_ui["filter"]][1])
            self["d_desc"].setText(u"لا توجد نتائج | No results" if (self.query or _ui["filter"]) else "")
            return
        total = len(self.cats[self.catIdx][1])
        self["d_cat"].setText(it["cat"] + self.filterTag())
        self["d_count"].setText("%d / %d" % (self["items"].getSelectionIndex() + 1, total))
        self["d_name"].setText(it["name"])
        self["d_author"].setText((u"by " + it["author"]) if it["author"] else "")
        self["d_desc"].setText(it["desc"] or u"—")
        self.updatePluginImage(it)

    def onCatChanged(self):
        self["cats"].moveToIndex(self.catIdx)
        self.fillItems()
        self.markNewSeen()

    def keyLeft(self):
        self.moveCat(-1)

    def keyRight(self):
        self.moveCat(1)

    def keyUp(self):
        self["items"].up()
        self.updateDetails()

    def keyDown(self):
        self["items"].down()
        self.updateDetails()

# --------------------------------- عرض الشبكة (Grid) -------------------------
GRID_COLS, GRID_ROWS = 8, 2
GRID_PER = GRID_COLS * GRID_ROWS
TILE_W, TILE_H = 218, 170
TILE_PITCH, TILE_YPITCH = 230, 184
STAT_LABELS = ("SECTIONS", "IN SECTION", "TOTAL", "UPTIME")


def get_uptime():
    try:
        return float(read_file("/proc/uptime").split()[0])
    except Exception:
        return 0.0


def fmt_uptime(sec):
    sec = int(sec)
    d, h, m = sec // 86400, (sec % 86400) // 3600, (sec % 3600) // 60
    return "%dd %dh" % (d, h) if d else "%dh %02dm" % (h, m)


class GridPanel(PanelBase):
    NO_NATIVE = True
    """Light Grid view: ONE list widget draws the 16 tiles of the page (pictures + text),
    so the screen has only a handful of widgets."""
    DEV = device_layout(125, 110)
    PIC = (1340, DEV["pic"][0], 510, 110)
    HINT = ("ARROWS : move   UP/DOWN edge : section   OK : install   1 : fav   2 : filter   3 : select   "
            "4 : uninstall   0/5 : desc   6 : alerts   7 : RAM   8 : free RAM   BLUE : refresh   MENU : setup   INFO : info")

    def buildSkin(self):
        c = tc()
        parts = [
            '<screen name="MajorPanelGrid" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
            header_xml(),
            # --- منطقة العنوان والتفاصيل ---
            wid("g_cap", (40, 135, 700, 34), font=24, fg=c["oacc"], bg=c["bg"]),
            wid("g_tags", (740, 135, 260, 34), font=22, fg=c["owarn"], bg=c["bg"], halign="right"),
            wid("g_sec", (40, 170, 960, 76), font=56, fg=c["ohi"], bg=c["bg"], valign="center"),
            wid("g_name", (40, 252, 540, 46), font=36, fg=c["otext"], bg=c["bg"], valign="center"),
            pixw("g_plugin_img", (607, 168, 206, 134), z=4),            # مستطيل بانر في وسط المساحة الفارغة
            pixw("g_plugin_frame", (594, 155, 232, 160), z=3),
            wid("g_author", (40, 298, 540, 34), font=26, fg=c["osecond"], bg=c["bg"]),
            wid("g_desc", (40, 368, 960, 76), font=30, fg=c["otext"], bg=c["bg"], halign="right", valign="top"),
            # --- بطاقة الأرقام ---
            box((40, 446, 960, 74), c["card"], 18),
        ]
        for i in range(4):
            x = 40 + i * 240
            parts.append(wid("st%d_v" % i, (x, 450, 240, 40), font=36, fg=c["hi"], halign="center", valign="center"))
            parts.append(wid("st%d_l" % i, (x, 490, 240, 26), font=18, fg=c["muted"], halign="center", valign="center"))
            if i:
                parts.append(box((x, 458, 2, 54), c["line"], z=2))
        parts += [
            # --- الشعار الكبير للقسم (حلقة جاهزة كصورة + أيقونة) ---
            pixw("emb_bg", (1022, 142, 256, 256), z=1),
            pixw("emb_ic", (1102, 222, 96, 96), z=3),
            pixw("g_pill", (1035, 438, 230, 52), z=3),
            pixw("g_pilltxt_img", (1035, 438, 230, 52), z=4),
            wid("g_pilltxt", (1035, 438, 230, 52), font=28, fg=c["text"], halign="center", valign="center", z=4),
            # --- معلومات الجهاز ---
            box((1310, 125, 570, 395), c["card"], 24),
            device_xml(self.DEV),
            # --- كل البلاطات في قائمة واحدة ---
            ] + self.tileWidgets() + [
            wid("g_page", (40, 912, 800, 34), font=22, fg=c["omuted"], bg=c["bg"]),
            buttons_xml(),
            '</screen>',
        ]
        return "\n".join(parts)

    def tileWidgets(self):
        c = tc()
        out = []
        # قائمتان حقيقيتان مخفيتان (مثل وضع List تماماً): تتبعان المحدد ولا ترسمان شيئاً
        for name in ("cats", "items"):
            out.append('<widget name="%s" %s backgroundColor="%s" backgroundColorSelected="%s" '
                       'scrollbarMode="showNever" transparent="1" zPosition="1"/>' % (
                           name, rect(40, 540, 20, 20), c["bg"], c["bg"]))
        for i in range(GRID_PER):
            r, col = divmod(i, GRID_COLS)
            x, y = 40 + col * TILE_PITCH, 540 + r * TILE_YPITCH
            out.append(pixw("tb%d" % i, (x, y, TILE_W, TILE_H), z=2))
            out.append(pixw("ti%d" % i, (x + 77, y + 22, 64, 64), z=4))
            out.append(wid("tt%d" % i, (x + 8, y + 98, TILE_W - 16, 66), font=22, fg=c["text"], bg=c["bg"],
                           halign="center", valign="top", z=4))
        out.append(pixw("tsel", (40, 540, TILE_W, TILE_H), z=3))
        return out

    def createViewWidgets(self):
        for n in ("g_cap", "g_tags", "g_sec", "g_name", "g_author", "g_desc", "g_page"):
            self[n] = Label("")
        for i in range(4):
            self["st%d_v" % i] = Label("")
            self["st%d_l" % i] = Label(STAT_LABELS[i])
        self["emb_bg"] = Pixmap()
        self["g_pill"] = Pixmap()
        self["g_pilltxt"] = Label("")
        self["g_pilltxt_img"] = Pixmap()
        self["emb_ic"] = Pixmap()
        for i in range(GRID_PER):
            self["tb%d" % i] = Pixmap()
            self["ti%d" % i] = Pixmap()
            self["tt%d" % i] = Label("")
        self["tsel"] = Pixmap()
        self.pluginImageWidget = "g_plugin_img"
        self.pluginImageFrameWidget = "g_plugin_frame"
        self["g_plugin_frame"] = Pixmap()
        self["g_plugin_img"] = Pixmap()
        for name in ("cats", "items"):                      # نفس نوع قوائم وضع List
            self[name] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
            self[name].l.setFont(0, gFont("Regular", s(22)))
            self[name].l.setItemHeight(s(20))
        self.sel = 0
        self.tilePix = None
        self.tileBgPix = None

    # ------------------------------ بدء التشغيل ------------------------------
    def start(self):
        self.tilePix = pix("sel_tile_%s" % _state["theme"])
        self.tileBgPix = pix("sel_tile_bg_%s" % _state["theme"])
        try:
            if self.tileBgPix:
                for i in range(GRID_PER):
                    if self["tb%d" % i].instance:
                        self["tb%d" % i].instance.setPixmap(self.tileBgPix)
            if self.tilePix and self["tsel"].instance:
                self["tsel"].instance.setPixmap(self.tilePix)
        except Exception as e:
            dlog_error("grid tiles: %s" % e)
        try:
            emb = pix("emblem")
            if emb and self["emb_bg"].instance:
                self["emb_bg"].instance.setPixmap(emb)
                self["emb_bg"].instance.show()
        except Exception:
            pass
        PanelBase.start(self)

    def freeMemory(self):
        self.tilePix = None
        self.tileBgPix = None
        PanelBase.freeMemory(self)

    # --------------------------------- العرض ---------------------------------
    def buildView(self, keepCat=None):
        self.categoriesFor(keepCat)
        self.sel = 0
        self.fillLists()
        self.refreshGrid()

    def curItems(self):
        return self.cats[self.catIdx][1] if self.cats else []

    def currentItem(self):
        items = self.curItems()
        return items[self.sel] if 0 <= self.sel < len(items) else None

    def pageStart(self):
        return (self.sel // GRID_PER) * GRID_PER

    def fillLists(self):
        """The two hidden real lists (same type as the List view): categories + items of the current category."""
        rows = [[n] for n, _ in self.cats]
        self["cats"].setList(rows)
        if rows:
            self["cats"].moveToIndex(self.catIdx)
        self.fillItemsList()

    def fillItemsList(self):
        items = self.curItems()
        self["items"].setList([[it] for it in items])
        if items:
            self["items"].moveToIndex(0)

    def fillPage(self):
        items = self.curItems()
        n = len(items)
        start = self.pageStart()
        cat = self.cats[self.catIdx][0] if self.cats else ""
        icon = get_icon(cat, 64) if cat else None
        favs = load_favs()
        qpos = dict((k, i + 1) for i, k in enumerate(_ui["queue"]))
        for i in range(GRID_PER):
            idx = start + i
            on = idx < n
            setVisible(self["tb%d" % i], on)
            setVisible(self["tt%d" % i], on)
            setVisible(self["ti%d" % i], bool(on and icon))
            if on:
                key = item_key(items[idx])
                label, color = items[idx]["name"], self.t["text"]
                if key in qpos:                                 # محدد للتثبيت: رقمه + أخضر
                    label, color = u"[%d] %s" % (qpos[key], label), self.t["ok"]
                elif key in favs:                               # مفضلة: ذهبي
                    color = self.t["warn"]
                self["tt%d" % i].setText(label)
                setColor(self["tt%d" % i], color)
                if icon:
                    try:
                        if self["ti%d" % i].instance:
                            self["ti%d" % i].instance.setPixmap(icon)
                    except Exception:
                        pass

    def placeSel(self):
        n = len(self.curItems())
        try:
            if n:
                self["items"].moveToIndex(self.sel)
        except Exception:
            pass
        inst = self["tsel"].instance
        if not inst:
            return
        if not n or not self.tilePix:
            inst.hide()
            return
        r, c = divmod(self.sel - self.pageStart(), GRID_COLS)
        inst.move(ePoint(s(40 + c * TILE_PITCH), s(540 + r * TILE_YPITCH)))
        inst.show()

    def buildRows(self):
        self.fillPage()
        self.placeSel()

    def refreshGrid(self):
        n = len(self.curItems())
        self.sel = min(self.sel, max(n - 1, 0))
        self.buildRows()
        self.updateHero()

    def updateHero(self):
        items = self.curItems()
        n = len(items)
        cat = self.cats[self.catIdx][0] if self.cats else ""
        self["g_cap"].setText(("SECTION %02d / %02d%s" % (self.catIdx + 1, len(self.cats), self.filterTag().upper()))
                              if self.cats else "")
        self["g_sec"].setText(cat.upper())
        it = self.currentItem()
        if it:
            self["g_name"].setText(it["name"])
            self["g_author"].setText((u"by " + it["author"]) if it["author"] else it["cat"])
            self["g_desc"].setText(it["desc"] or u"—")
        else:
            self["g_name"].setText("")
            self["g_author"].setText("")
            self["g_desc"].setText(u"لا توجد نتائج | No results" if (self.query or _ui["filter"]) else "")
        self.updatePluginImage(it)
        tags = []
        if it:
            key = item_key(it)
            if key in load_favs():
                tags.append("FAVORITE")
            if key in _ui["new"]:
                tags.append("NEW")
            if key in _ui["queue"]:
                tags.append("SELECTED #%d" % (_ui["queue"].index(key) + 1))
        self["g_tags"].setText("   ".join(tags))
        self.showBadge(it)
        pages = max(1, (n + GRID_PER - 1) // GRID_PER)
        self["g_page"].setText("PAGE %d/%d     %d plugins" % (self.sel // GRID_PER + 1, pages, n) if n else "")
        try:
            big = get_icon(cat, 96) if cat else None
            if big and self["emb_ic"].instance:
                self["emb_ic"].instance.setPixmap(big)
                self["emb_ic"].instance.show()
        except Exception:
            pass
        total = sum(len(i) for _, i in self.allcats)
        self["st0_v"].setText(str(len(self.allcats)))
        self["st1_v"].setText(str(n))
        self["st2_v"].setText(str(total))
        self["st3_v"].setText(fmt_uptime(get_uptime()))

    def showBadge(self, it):
        """INSTALL / INSTALLED pill of the selected item (under the big emblem)."""
        try:
            done = bool(it) and installed_checker()(it)
            inst = self["g_pill"].instance
            pm = pix("pill_g") or pix("pill")
            if it and pm and inst:
                inst.setPixmap(pm)
                inst.show()
            elif inst:
                inst.hide()
            timg = self["g_pilltxt_img"].instance
            upd = bool(it) and bool(done) and update_available(it)
            ptx = pix("pt_upd_g" if upd else ("pt_insd_g" if done else "pt_insta_g")) if it else None
            if it and ptx and timg:                      # Modern: gradient word
                timg.setPixmap(ptx)
                timg.show()
                self["g_pilltxt"].setText("")
            else:
                if timg:
                    timg.hide()
                if it:
                    self["g_pilltxt"].setText("UPDATE" if upd else ("INSTALLED" if done else "INSTALL"))
                    setColor(self["g_pilltxt"], self.t["warn"] if upd else pill_text_color(self.t))
                else:
                    self["g_pilltxt"].setText("")
        except Exception as e:
            dlog_error("showBadge: %s" % e)

    def refreshInstalled(self):
        self.buildRows()
        self.updateHero()

    def selIndex(self):
        return self.sel

    def placeIndex(self, idx):
        self.sel = idx
        self.refreshGrid()

    def stepNext(self):
        self.moveSel(1)

    def extraStats(self):
        try:
            self["st3_v"].setText(fmt_uptime(get_uptime()))
        except Exception:
            pass

    # -------------------------------- التنقل ---------------------------------
    def onCatChanged(self):
        self.sel = 0
        self.fillItemsList()
        try:
            self["cats"].moveToIndex(self.catIdx)
        except Exception:
            pass
        self.refreshGrid()
        self.markNewSeen()

    def moveSel(self, delta):
        n = len(self.curItems())
        if not n:
            return
        new = min(max(self.sel + delta, 0), n - 1)
        if new == self.sel:
            return
        old_page = self.pageStart()
        self.sel = new
        if self.pageStart() != old_page:
            self.fillPage()                 # صفحة جديدة: نملأ البلاطات من جديد
        self.placeSel()                     # وإلا نحرّك إطار التحديد فقط
        self.updateHero()

    def keyLeft(self):
        self.moveSel(-1)

    def keyRight(self):
        self.moveSel(1)

    def keyUp(self):
        if self.sel < GRID_COLS and len(self.cats) > 1:         # أعلى صف: القسم السابق
            self.moveCat(-1)
        else:
            self.moveSel(-GRID_COLS)

    def keyDown(self):
        n = len(self.curItems())
        if n and self.sel // GRID_COLS >= (n - 1) // GRID_COLS and len(self.cats) > 1:   # آخر صف: القسم التالي
            self.moveCat(1)
        else:
            self.moveSel(GRID_COLS)


# --------------------------------- شاشة الإعدادات -----------------------------
SETTINGS_ROWS = ("view", "style", "color", "anim", "splash", "autoupdate", "updatecheck", "updatealert", "pkgrefresh",
                 "autoram", "remote", "pair", "notifications", "mainmenu",
                 "backupdir", "backup", "restore", "ram", "update")
ACTION_ROWS = ("backup", "restore", "ram", "pair", "update")


def settings_sel_attr(w, h):
    """Rounded selection bar for the Settings rows (any theme, any resolution). Returns '' on failure."""
    t = T()
    try:
        p = asset_path("sel_settings_%dx%d_%s" % (w, h, _state["theme"]))
        if not os.path.isfile(p):
            os.makedirs(os.path.dirname(p), exist_ok=True)
            make_rounded_sel(p, s(w), s(h), t["card"], t["sel"], inset=max(2, s(5)), radius=max(6, s(16)),
                             light=t.get("light", False))
        return ' selectionPixmap="%s"' % p
    except Exception as e:
        dlog_error("settings selection: %s" % e)
        return ""


def settings_skin():
    c = tc()
    sa = settings_sel_attr(1140, 64)
    parts = [
        '<screen name="MajorPanelSettings" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        wid("s_title", (60, 20, 1000, 70), font=46, fg=c["hi"], valign="center"),
        box((360, 135, 1200, 885), c["card"], 24),
        '<widget name="rows" %s backgroundColor="%s" backgroundColorSelected="%s" foregroundColor="%s" '
        'foregroundColorSelected="#FFFFFF" scrollbarMode="showNever"%s transparent="0" zPosition="2"/>' % (
            rect(390, 170, 1140, 512), c["card"], c["card"] if sa else c["sel"], c["text"], sa),   # 8 صفوف مرئية
        wid("s_prev", (390, 690, 1140, 36), font=26, fg=c["acc"], valign="center"),
    ]
    for i in range(5):                                           # rounded color blocks (recolored in drawSwatches)
        parts.append('<widget name="sw%d" %s backgroundColor="%s" cornerRadius="%d" borderWidth="%d" borderColor="%s" '
                     'transparent="0" zPosition="2"/>' % (i, rect(400 + i * 220, 732, 190, 44), c["card2"], s(14),
                                                          max(1, s(2)), c["line"]))
    parts += [
        wid("s_note", (390, 786, 1140, 160), font=17, fg=c["muted"], valign="top"),
        '<widget name="key_red" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" cornerRadius="%d" '
        'halign="center" valign="center" zPosition="2"/>' % (rect(500, 955, 440, 66), s(30), c["red"], s(16)),
        '<widget name="key_green" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" cornerRadius="%d" '
        'halign="center" valign="center" zPosition="2"/>' % (rect(980, 955, 440, 66), s(30), c["green"], s(16)),
        wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
        '</screen>',
    ]
    return "\n".join(parts)


class SettingsScreen(Screen):
    def __init__(self, session):
        self.t = T()
        self.skin = settings_skin()
        Screen.__init__(self, session)
        st = load_settings()
        self.orig = (st["view"], st["theme"], st["anim"])
        self.view = st["view"]
        self.anim = st["anim"]
        self.mainmenu = st["mainmenu"]
        self.splash = st["splash"]
        self.autoupdate = st["autoupdate"]
        self.notifications = st["notifications"]
        self.updatecheck = st["updatecheck"]
        self.updatealert = st["updatealert"]
        self.pkgrefresh = st["pkgrefresh"]
        self.autoram = st["autoram"]
        self.remote = st["remote"]
        self.backupdir = st["backupdir"] or backup_locations()[0][0]
        self.orig = self.orig + (self.updatecheck,)
        cur = st["theme"] if st["theme"] in THEMES else MODERN_ORDER[0]
        is_modern = THEMES[cur]["modern"]
        self.style = "modern" if is_modern else "classic"
        self.color = cur if is_modern else MODERN_ORDER[0]          # لون Modern المختار
        self.ccolor = cur if not is_modern else CLASSIC_ORDER[0]    # لون Classic المختار

        self["s_title"] = Label(u"الإعدادات | Settings")
        self["rows"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        self["rows"].l.setFont(0, gFont("Regular", s(34)))
        self["rows"].l.setItemHeight(s(64))
        self["s_prev"] = Label("")
        for i in range(5):
            self["sw%d" % i] = Label("")
        self["s_note"] = Label(u"Check Plugin Updates: marks installed plugins that have a newer version ('Updates' section).\n"
                               u"Plugin Update Alerts: shows a message on screen (panel closed) when plugins have updates.\n"
                               u"Package Updates (opkg): refreshes the package lists once a day to detect updated packages.\n"
                               u"Auto Free RAM: releases cache/unused memory in the background, even with the panel closed.\n"
                               u"Mobile App Access: lets the Android app control this panel (local network only, signed requests).\n"
                               u"Backup: saves settings, favorites and install records to the chosen location.\n"
                               u"Notifications: every 6 hours (needs Background Notifications).  Save: apply.")
        self["key_red"] = Label(u"إلغاء | Cancel")
        self["key_green"] = Label(u"حفظ وتطبيق | Save & Apply")
        self["hint"] = Label("LEFT / RIGHT : change     UP / DOWN : select     OK : on 'Update panel' runs the update")
        self["actions"] = ActionMap(
            ["OkCancelActions", "ColorActions", "DirectionActions"],
            {"ok": self.ok, "green": self.save, "red": self.cancel, "cancel": self.cancel,
             "left": self.left, "right": self.right, "up": self.up, "down": self.down}, -1)
        self.onLayoutFinish.append(self.refreshAll)
        self.onClose.append(self.releaseKeys)

    def themeKey(self):
        return self.color if self.style == "modern" else self.ccolor

    def refreshAll(self):
        idx = self["rows"].getSelectionIndex() if self["rows"].list else 0
        txt, mut, acc = hexint(self.t["text"]), hexint(self.t["muted"]), hexint(self.t["accent"])
        modern = self.style == "modern"
        values = (
            ("View", "List" if self.view == "list" else "Grid", True),
            ("Style", "Classic" if self.style == "classic" else "Modern", True),
            ("Color", THEMES[self.themeKey()]["name"], True),
            ("Animation", "On" if self.anim else "Off", True),
            ("Splash", "On" if self.splash else "Off", True),
            ("Auto Check Update", "On" if self.autoupdate else "Off", True),
            ("Check Plugin Updates", "On" if self.updatecheck else "Off", True),
            ("Plugin Update Alerts", "On" if self.updatealert else "Off", True),
            ("Package Updates (opkg)", "On" if self.pkgrefresh else "Off", True),
            ("Auto Free RAM", AUTORAM_LABELS[self.autoram], True),
            ("Mobile App Access", "On" if self.remote else "Off", True),
            ("Pair Mobile App", u"Open  \u25b6", True),
            ("Background Notifications", "On" if self.notifications else "Off", True),
            ("Main Menu", "Show" if self.mainmenu else "Hide", True),
            ("Backup Location", backup_label(self.backupdir), True),
            ("Backup now", u"Run  \u25b6", True),
            ("Restore backup", u"Run  \u25b6", True),
            ("RAM Monitor", u"Open  \u25b6", True),
            ("Update panel", u"Run  \u25b6", True),
        )
        rows = []
        for i, (name, value, active) in enumerate(values):
            arrows = value if SETTINGS_ROWS[i] in ACTION_ROWS else ("<  %s  >" % value)
            rows.append([name,
                         MultiContentEntryText(pos=(s(30), 0), size=(s(500), s(64)), font=0,
                                               flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=name,
                                               color=txt if active else mut, color_sel=selfg()),
                         MultiContentEntryText(pos=(s(520), 0), size=(s(590), s(64)), font=0,
                                               flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER, text=arrows,
                                               color=acc if active else mut, color_sel=selfg())])
        self["rows"].setList(rows)
        self["rows"].moveToIndex(idx)
        th = THEMES[self.themeKey()]
        self["s_prev"].setText(u"Preview:  %s%s" % ("" if th["modern"] else "Classic  ·  ", th["name"]))
        self.drawSwatches(th)

    def drawSwatches(self, th):
        """Five rounded color blocks of the theme being chosen (Labels with cornerRadius, recolored on the fly)."""
        for i, key in enumerate(("bg", "card2", "accent", "second", "sel")):
            try:
                w = self["sw%d" % i]
                if w.instance:
                    w.instance.setBackgroundColor(parseColor(th[key]))
                    try:
                        w.instance.setBorderColor(parseColor(th["line"]))
                    except Exception:
                        pass
                    w.instance.invalidate()
            except Exception as e:
                dlog_error("swatch %d: %s" % (i, e))

    def current(self):
        return SETTINGS_ROWS[self["rows"].getSelectionIndex()]

    def change(self, step):
        row = self.current()
        if row == "view":
            self.view = "grid" if self.view == "list" else "list"
        elif row == "style":
            self.style = "modern" if self.style == "classic" else "classic"
        elif row == "color":
            order = MODERN_ORDER if self.style == "modern" else CLASSIC_ORDER
            cur = self.color if self.style == "modern" else self.ccolor
            nxt = order[(order.index(cur) + step) % len(order)]
            if self.style == "modern":
                self.color = nxt
            else:
                self.ccolor = nxt
        elif row == "anim":
            self.anim = not self.anim
        elif row == "splash":
            self.splash = not self.splash
        elif row == "autoupdate":
            self.autoupdate = not self.autoupdate
        elif row == "updatecheck":
            self.updatecheck = not self.updatecheck
        elif row == "updatealert":
            self.updatealert = not self.updatealert
        elif row == "pkgrefresh":
            self.pkgrefresh = not self.pkgrefresh
        elif row == "remote":
            self.remote = not self.remote
        elif row == "autoram":
            self.autoram = AUTORAM_MODES[(AUTORAM_MODES.index(self.autoram) + step) % len(AUTORAM_MODES)]
        elif row == "notifications":
            self.notifications = not self.notifications
        elif row == "mainmenu":
            self.mainmenu = not self.mainmenu
        elif row == "backupdir":
            paths = [p for p, _l in backup_locations()]
            if self.backupdir not in paths:
                paths.append(self.backupdir)
            self.backupdir = paths[(paths.index(self.backupdir) + step) % len(paths)]
        self.refreshAll()

    def left(self):
        self.change(-1)

    def right(self):
        self.change(1)

    def up(self):
        self["rows"].up()

    def down(self):
        self["rows"].down()

    def ok(self):
        row = self.current()
        if row == "update":
            self.session.openWithCallback(
                self.confirmUpdate, MessageBox,
                u"تحديث Major Enigma Panel بالكامل (إعادة التثبيت)؟\nUpdate / reinstall the whole panel now?",
                MessageBox.TYPE_YESNO)
        elif row == "backup":
            self.doBackup()
        elif row == "restore":
            self.askRestore()
        elif row == "ram":
            self.session.open(RamScreen)
        elif row == "pair":
            if self.remote != _state.get("remote", False):                 # طبّق الخيار قبل فتح شاشة الاقتران
                save_settings(self.themeKey(), self.anim, self.mainmenu, self.splash, self.view, self.autoupdate,
                              self.notifications, self.updatecheck, self.backupdir, self.updatealert, self.pkgrefresh,
                              self.autoram, self.remote)
                configure_remote_server()
            self.session.open(PairScreen)
        else:
            self.save()

    def doBackup(self):
        try:
            target, n = make_backup(self.backupdir)
            self.session.open(MessageBox, u"تم النسخ الاحتياطي (%d ملفات)\nBackup saved:\n%s" % (n, target),
                              MessageBox.TYPE_INFO, timeout=8)
        except Exception as e:
            dlog_error("backup: %s" % e)
            self.session.open(MessageBox, u"فشل النسخ الاحتياطي\nBackup failed:\n%s" % e, MessageBox.TYPE_ERROR)

    def askRestore(self):
        names = list_backups(self.backupdir)
        if not names:
            self.session.open(MessageBox, u"لا توجد نسخة احتياطية في هذا المكان\nNo backup found in:\n%s" % self.backupdir,
                              MessageBox.TYPE_INFO, timeout=8)
            return
        self._restoreFile = os.path.join(self.backupdir, names[0])
        self.session.openWithCallback(
            self.confirmRestore, MessageBox,
            u"استعادة آخر نسخة احتياطية؟\nRestore the latest backup?\n%s\n(%d available)" % (backup_stamp(names[0]), len(names)),
            MessageBox.TYPE_YESNO)

    def confirmRestore(self, answer):
        if not answer:
            return
        try:
            n = restore_backup(self._restoreFile)
        except Exception as e:
            dlog_error("restore: %s" % e)
            self.session.open(MessageBox, u"فشلت الاستعادة\nRestore failed:\n%s" % e, MessageBox.TYPE_ERROR)
            return
        self.session.openWithCallback(lambda *a: self.close(True), MessageBox,
                                      u"تمت الاستعادة (%d ملفات). سيُعاد فتح البانل.\nRestored (%d files). The panel reopens." % (n, n),
                                      MessageBox.TYPE_INFO, timeout=5)

    def confirmUpdate(self, answer):
        if answer:
            run_item(self.session, update_item(), VERB_UPDATE)

    def releaseKeys(self):
        release_actions(self["actions"])

    def save(self):
        theme = self.themeKey()
        changed = (self.view, theme, self.anim, self.updatecheck) != self.orig     # تغيير القائمة الرئيسية لا يحتاج إعادة فتح
        if self.updatecheck:
            _upd["started"] = False
        save_settings(theme, self.anim, self.mainmenu, self.splash, self.view, self.autoupdate, self.notifications,
                      self.updatecheck, self.backupdir, self.updatealert, self.pkgrefresh, self.autoram,
                      self.remote)
        configure_ram_monitor()
        configure_remote_server()
        configure_notification_monitor()
        self.close(changed)

    def cancel(self):
        self.close(False)



# --------------------------------- مركز الإشعارات ---------------------------------
# ============================ مراقب الرام ============================
PROTECTED_PROCS = frozenset((
    "enigma2", "init", "systemd", "systemd-journal", "systemd-udevd", "udevd", "dbus-daemon", "sshd", "dropbear",
    "telnetd", "getty", "login", "busybox", "sh", "bash", "ash", "wpa_supplicant", "dhcpcd", "networkd", "connmand",
    "syslogd", "klogd", "crond", "avahi-daemon", "ntpd", "rngd", "watchdog", "mount", "umount", "sync"))
PROC_NOTES = {
    "enigma2": u"Enigma2: the GUI and every plugin run inside this process",
    "oscam": u"Softcam", "ncam": u"Softcam", "cccam": u"Softcam", "gbox": u"Softcam", "mgcamd": u"Softcam",
    "wicardd": u"Softcam", "python3": u"Python script", "python": u"Python script", "wget": u"Download", "curl": u"Download",
    "opkg": u"Package manager", "smbd": u"Samba server", "nmbd": u"Samba server", "vsftpd": u"FTP server",
    "minidlna": u"Media server", "inadyn": u"Dynamic DNS",
}
TMP_JUNK = (".ipk", ".deb", ".tar", ".tar.gz", ".tgz", ".tar.bz2", ".tar.xz", ".zip", ".gz", ".bz2", ".xz", ".tmp", ".bak")


def read_meminfo():
    d = {}
    try:
        with open("/proc/meminfo") as f:
            for line in f:
                k, _, v = line.partition(":")
                try:
                    d[k] = int(v.split()[0])
                except (ValueError, IndexError):
                    pass
    except Exception:
        pass
    return d


def ram_summary():
    """All values in MB."""
    m = read_meminfo()
    total = m.get("MemTotal", 0)
    free = m.get("MemFree", 0)
    cache = m.get("Buffers", 0) + m.get("Cached", 0) + m.get("SReclaimable", 0)
    avail = m.get("MemAvailable", free + cache)
    tmp_mb = 0
    try:
        st = os.statvfs("/tmp")
        tmp_mb = (st.f_blocks - st.f_bfree) * st.f_frsize // 1048576
    except Exception:
        pass
    return {"total": total // 1024, "free": free // 1024, "avail": avail // 1024, "cache": cache // 1024,
            "used": max(0, total - avail) // 1024, "shmem": m.get("Shmem", 0) // 1024,
            "swap_total": m.get("SwapTotal", 0) // 1024,
            "swap_used": max(0, m.get("SwapTotal", 0) - m.get("SwapFree", 0)) // 1024, "tmp": tmp_mb}


def list_processes(limit=30):
    """Processes grouped by name, biggest resident memory first. RSS counts shared pages in every process."""
    groups = {}
    try:
        pids = [x for x in os.listdir("/proc") if x.isdigit()]
    except Exception:
        pids = []
    for pid in pids:
        name, rss = "", 0
        try:
            with open("/proc/%s/status" % pid) as f:
                for line in f:
                    if line.startswith("Name:"):
                        name = line.split(None, 1)[1].strip()
                    elif line.startswith("VmRSS:"):
                        rss = int(line.split()[1])
                        break
        except Exception:
            continue
        if not name or rss <= 0:                           # خيوط النواة بلا ذاكرة مستخدم
            continue
        g = groups.setdefault(name, {"name": name, "rss": 0, "pids": [], "count": 0})
        g["rss"] += rss
        g["count"] += 1
        g["pids"].append(int(pid))
    out = sorted(groups.values(), key=lambda g: -g["rss"])[:limit]
    for g in out:
        g["mb"] = g["rss"] / 1024.0
        g["note"] = PROC_NOTES.get(g["name"].lower(), u"")
        g["protected"] = g["name"].lower() in PROTECTED_PROCS or os.getpid() in g["pids"] or 1 in g["pids"]
        try:
            with open("/proc/%d/cmdline" % max(g["pids"]), "rb") as f:
                cmd = f.read().replace(b"\0", b" ").decode("utf-8", "ignore").strip()
            if cmd and not g["note"]:
                g["note"] = cmd[:90]
        except Exception:
            pass
    return out


def enigma_rss_mb():
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) // 1024
    except Exception:
        pass
    return 0


def loaded_plugins(limit=40):
    """Plugins loaded INSIDE Enigma2. Python plugins share the enigma2 process, so their real heap use cannot be
    separated; this is an ESTIMATE from what each plugin really loaded: compiled code size + native libraries."""
    rows = {}
    pat = re.compile(r"/Plugins/([^/]+)/([^/]+)/")

    def row(key, kind):
        return rows.setdefault(key, {"name": key, "kind": kind, "mods": 0, "code": 0, "libs": 0})

    for _n, mod in list(sys.modules.items()):
        f = getattr(mod, "__file__", None) or ""
        m = pat.search(f)
        if not m:
            continue
        r = row(m.group(2), m.group(1))
        r["mods"] += 1
        try:
            cached = getattr(mod, "__cached__", None)
            r["code"] += os.path.getsize(cached if cached and os.path.isfile(cached) else f)
        except Exception:
            pass
    try:                                                    # مكتبات native محمّلة فعلياً (Rss من smaps)
        cur = ""
        hdr = re.compile(r"^[0-9a-f]+-[0-9a-f]+\s+\S+\s+\S+\s+\S+\s+\S+\s*(.*)$")
        with open("/proc/self/smaps") as f:
            for line in f:
                h = hdr.match(line)
                if h:
                    cur = h.group(1).strip()
                elif line.startswith("Rss:") and "/Plugins/" in cur:
                    m = pat.search(cur)
                    if m:
                        row(m.group(2), m.group(1))["libs"] += int(line.split()[1]) * 1024
    except Exception:
        pass
    out = sorted(rows.values(), key=lambda r: -(r["code"] + r["libs"]))[:limit]
    for r in out:
        r["kb"] = (r["code"] + r["libs"]) / 1024.0
    return out


def free_ram(do_sync=True):
    """Safe RAM release: Python garbage, unused malloc heap, then the kernel page cache. Returns (before, after)."""
    before = ram_summary()
    gc.collect()
    try:
        import ctypes
        ctypes.CDLL("libc.so.6").malloc_trim(0)             # يُرجع ذاكرة الـ heap غير المستخدمة للنظام
    except Exception:
        pass
    if do_sync:
        try:
            os.sync()
        except Exception:
            pass
    for path, val in (("/proc/sys/vm/drop_caches", "3\n"), ("/proc/sys/vm/compact_memory", "1\n")):
        try:
            with open(path, "w") as f:
                f.write(val)
        except Exception:
            pass
    return before, ram_summary()


def tmp_candidates(min_age=600):
    """Old download / archive leftovers in /tmp (these files live in RAM). Never touches recent files or our own."""
    out = []
    now = time.time()
    for base in ("/tmp", "/var/volatile/tmp"):
        try:
            with os.scandir(base) as it:
                for e in it:
                    low = e.name.lower()
                    if (not e.is_file(follow_symlinks=False) or low.startswith("majorpanel")
                            or not low.endswith(TMP_JUNK)):
                        continue
                    st = e.stat(follow_symlinks=False)
                    if now - st.st_mtime >= min_age:
                        out.append((e.path, st.st_size))
        except Exception:
            continue
    return out


def clean_tmp(files):
    freed = 0
    for path, size in files:
        try:
            os.remove(path)
            freed += size
        except Exception:
            pass
    return freed


def stop_group(group):
    """SIGTERM every pid of a non-protected process group. Returns how many were signalled."""
    import signal
    if group.get("protected"):
        return 0
    n = 0
    for pid in group["pids"]:
        if pid in (1, os.getpid()):
            continue
        try:
            os.kill(pid, signal.SIGTERM)
            n += 1
        except Exception:
            pass
    return n


def ram_skin():
    c = tc()
    parts = [
        '<screen name="MajorPanelRam" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        wid("r_title", (60, 20, 1100, 70), font=46, fg=c["hi"], valign="center"),
        wid("r_tab", (1100, 20, 760, 70), font=28, fg=c["muted"], halign="right", valign="center"),
        box((160, 125, 1600, 820), c["card"], 24),
        wid("r_sum1", (190, 140, 1540, 44), font=30, fg=c["text"], valign="center", z=3),
        wid("r_sum2", (190, 186, 1540, 36), font=24, fg=c["second"], valign="center", z=3),
        box((190, 230, 1540, 16), c["card2"], 8, z=2),
        '<widget name="r_bar" %s backgroundColor="%s" cornerRadius="%d" zPosition="3"/>' % (
            rect(190, 230, 10, 16), c["acc"], s(8)),
        '<widget name="rows" %s backgroundColor="%s" backgroundColorSelected="%s" foregroundColor="%s" '
        'foregroundColorSelected="#FFFFFF" scrollbarMode="showNever"%s transparent="0" zPosition="2"/>' % (
            rect(190, 262, 1540, 672), c["card"], c["card"], c["text"], notif_sel_attr(1540, 64)),
    ]
    for name, x, w, col in (("key_red", 40, 440, c["red"]), ("key_green", 500, 440, c["green"]),
                            ("key_yellow", 960, 440, c["yellow"]), ("key_blue", 1420, 460, c["blue"])):
        parts.append('<widget name="%s" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" '
                     'cornerRadius="%d" halign="center" valign="center" zPosition="2"/>' % (
                         name, rect(x, 955, w, 66), s(30), col, s(16)))
    parts += [wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
              '</screen>']
    return "\n".join(parts)


class RamScreen(Screen):
    def __init__(self, session):
        self.t = T()
        self.skin = ram_skin()
        Screen.__init__(self, session)
        self.mode = "proc"
        self.entries = []
        self["r_title"] = Label(u"مراقب الرام | RAM Monitor")
        self["r_tab"] = Label("")
        self["r_sum1"] = Label("")
        self["r_sum2"] = Label("")
        self["r_bar"] = Label("")
        self["rows"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        self["rows"].l.setFont(0, gFont("Regular", s(30)))
        self["rows"].l.setFont(1, gFont("Regular", s(20)))
        self["rows"].l.setFont(2, gFont("Regular", s(28)))
        self["rows"].l.setItemHeight(s(64))
        self["key_red"] = Label(u"تنظيف /tmp | Clean /tmp")
        self["key_green"] = Label(u"تفريغ الرام | Free RAM")
        self["key_yellow"] = Label(u"عمليات / بلجنات | View")
        self["key_blue"] = Label(u"إعادة تشغيل الواجهة | Restart GUI")
        self["hint"] = Label(self.hintText())
        self["actions"] = ActionMap(
            ["OkCancelActions", "ColorActions", "DirectionActions"],
            {"ok": self.ok, "green": self.doFree, "red": self.askTmp, "yellow": self.toggleView,
             "blue": self.askRestart, "cancel": self.close, "up": self.up, "down": self.down,
             "left": self.up, "right": self.down}, -1)
        self.timer = eTimer()
        try:
            self.timer.callback.append(self.refresh)
        except AttributeError:
            self._conn = self.timer.timeout.connect(self.refresh)
        self.onLayoutFinish.append(self.start)
        self.onClose.append(self.release)

    def hintText(self):
        base = u"OK : stop the selected process     EXIT : close" if self.mode == "proc" else u"OK : details     EXIT : close"
        mode = _state.get("autoram", "off")
        if mode == "off":
            return base + u"     |     Auto Free RAM: Off (Settings)"
        last = (u"last run %s (free %+d MB)" % (time.strftime("%H:%M", time.localtime(_autoram["last"])), _autoram["gain"])
                if _autoram["runs"] else u"not run yet")
        return base + u"     |     Auto Free RAM: %s, %s" % (AUTORAM_LABELS[mode], last)

    def release(self):
        try:
            self.timer.stop()
            del self.timer.callback[:]
        except Exception:
            pass
        release_actions(self["actions"])

    def start(self):
        self.refresh()
        self.timer.start(4000, False)

    def up(self):
        self["rows"].up()

    def down(self):
        self["rows"].down()

    def drawSummary(self):
        m = ram_summary()
        total = max(1, m["total"])
        self["r_sum1"].setText(u"RAM  total %d MB    used %d MB    available %d MB    free %d MB" % (
            m["total"], m["used"], m["avail"], m["free"]))
        self["r_sum2"].setText(u"cache %d MB    swap %d/%d MB    /tmp %d MB (in RAM)    Enigma2 %d MB" % (
            m["cache"], m["swap_used"], m["swap_total"], m["tmp"], enigma_rss_mb()))
        try:
            w = max(s(10), int(s(1540) * min(1.0, m["used"] / float(total))))
            self["r_bar"].instance.resize(eSize(w, s(16)))
        except Exception:
            pass

    def refresh(self):
        try:
            if getattr(self, "_fastTicks", 0):
                self._fastTicks -= 1
                if not self._fastTicks:
                    self.timer.start(4000, False)
            self.drawSummary()
            self["hint"].setText(self.hintText())
            c = tc()
            txt, sec, mut = hexint(c["text"]), hexint(c["second"]), hexint(c["muted"])
            barc = hexint(c["acc"])
            rows = []
            if self.mode == "proc":
                self.entries = list_processes(14)
                top = max([e["mb"] for e in self.entries] or [1.0])
                self["r_tab"].setText(u"Processes   (RSS: shared pages are counted in each process)")
                for e in self.entries:
                    label = e["name"] + (u"  x%d" % e["count"] if e["count"] > 1 else u"")
                    note = (u"protected  |  " if e["protected"] else u"") + (e["note"] or u"")
                    value = u"%.1f MB" % e["mb"]
                    frac = e["mb"] / top
                    rows.append(self.row(label, note, value, frac, txt, sec, mut, barc))
            else:
                self.entries = loaded_plugins(14)
                top = max([e["kb"] for e in self.entries] or [1.0])
                self["r_tab"].setText(u"Plugins loaded in Enigma2   (estimate: code + native libraries)")
                for e in self.entries:
                    note = u"%s  |  %d modules  |  code %d KB  |  libs %d KB" % (
                        e["kind"], e["mods"], e["code"] // 1024, e["libs"] // 1024)
                    value = u"%.0f KB" % e["kb"] if e["kb"] < 1024 else u"%.1f MB" % (e["kb"] / 1024.0)
                    rows.append(self.row(e["name"], note, value, e["kb"] / top, txt, sec, mut, barc))
            keep = self["rows"].getSelectionIndex()
            self["rows"].setList(rows)
            if rows:
                self["rows"].moveToIndex(min(keep, len(rows) - 1))
        except Exception as e:
            dlog_error("ram screen: %s" % e)

    def row(self, label, note, value, frac, txt, sec, mut, barc):
        frac = max(0.0, min(1.0, frac))
        if MultiContentEntryProgress is not None:
            # عنصر Progress يُرسم فوق مؤشر الـ select ويقبل لوناً خاصاً بالصف المحدد (النص بخلفية يختفي خلفه)
            track = hexint(tc()["line"])
            bar = MultiContentEntryProgress(pos=(s(1040), s(24)), size=(s(260), s(14)), percent=max(3, int(frac * 100)),
                                            borderWidth=0, foreColor=barc, foreColorSelected=selfg(),
                                            backColor=track, backColorSelected=track)
        else:
            bar = MultiContentEntryText(pos=(s(1040), s(24)), size=(max(s(6), int(s(260) * frac)), s(14)), font=1,
                                        text="", backcolor=barc, backcolor_sel=barc)
        return [label,
                MultiContentEntryText(pos=(s(20), s(4)), size=(s(840), s(34)), font=0,
                                      flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=label, color=txt, color_sel=selfg()),
                MultiContentEntryText(pos=(s(20), s(36)), size=(s(1000), s(24)), font=1,
                                      flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=note, color=sec, color_sel=selsub()),
                bar,
                MultiContentEntryText(pos=(s(1320), s(10)), size=(s(200), s(44)), font=2,
                                      flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER, text=value, color=txt,
                                      color_sel=selfg())]

    def current(self):
        idx = self["rows"].getSelectionIndex()
        return self.entries[idx] if 0 <= idx < len(self.entries) else None

    def toggleView(self):
        self.mode = "plugins" if self.mode == "proc" else "proc"
        self["hint"].setText(self.hintText())
        self.refresh()
        self["rows"].moveToIndex(0)

    def ok(self):
        e = self.current()
        if not e:
            return
        if self.mode == "plugins":
            self.session.open(MessageBox, u"%s  (%s)\n\n%d modules loaded\nCompiled code: %d KB\nNative libraries in RAM: %d KB\n\n"
                              u"Python plugins share the enigma2 process: this is an estimate, not an exact heap size." % (
                                  e["name"], e["kind"], e["mods"], e["code"] // 1024, e["libs"] // 1024),
                              MessageBox.TYPE_INFO)
            return
        if e["protected"]:
            self.session.open(MessageBox, u"%s is a protected system process and cannot be stopped from here.\n"
                              u"Use 'Restart GUI' to release Enigma2 memory." % e["name"], MessageBox.TYPE_INFO, timeout=6)
            return
        self._target = e
        ask(self.session, self.confirmStop,
            u"إيقاف %s (%d عملية، %.1f MB)؟\nStop %s (%d process(es), %.1f MB)?\n\n"
            u"If it is a softcam, the channels it decodes will stop until it is started again." % (
                e["name"], e["count"], e["mb"], e["name"], e["count"], e["mb"]), default=False, warn=True)

    def confirmStop(self, answer):
        if answer:
            stop_group(self._target)
            self._fastTicks = 2                          # قراءتان سريعتان لنرى أثر الإيقاف ثم نعود للإيقاع العادي
            self.timer.start(1500, False)

    def doFree(self):
        before, after = free_ram()
        self.session.open(MessageBox, u"تم تفريغ الذاكرة المؤقتة\nRAM released\n\nFree: %d -> %d MB\nAvailable: %d -> %d MB\n"
                          u"Cache: %d -> %d MB" % (before["free"], after["free"], before["avail"], after["avail"],
                                                   before["cache"], after["cache"]), MessageBox.TYPE_INFO, timeout=8)
        self.refresh()

    def askTmp(self):
        files = tmp_candidates()
        if not files:
            self.session.open(MessageBox, u"لا توجد ملفات مؤقتة قديمة في /tmp\nNo old download / archive files in /tmp.",
                              MessageBox.TYPE_INFO, timeout=6)
            return
        self._tmp = files
        total = sum(sz for _p, sz in files) / 1048576.0
        ask(self.session, self.confirmTmp, u"حذف %d ملفاً قديماً من /tmp (%.1f MB)؟\nDelete %d old file(s) from /tmp (%.1f MB)?\n"
            u"(.ipk .zip .tar.gz ... older than 10 minutes)" % (len(files), total, len(files), total), default=False)

    def confirmTmp(self, answer):
        if answer:
            freed = clean_tmp(self._tmp)
            self.session.open(MessageBox, u"تم تحرير %.1f MB\nFreed %.1f MB" % (freed / 1048576.0, freed / 1048576.0),
                              MessageBox.TYPE_INFO, timeout=5)
            self.refresh()

    def askRestart(self):
        ask(self.session, self.confirmRestart, u"إعادة تشغيل الواجهة؟ يحرر كل ذاكرة Enigma2.\nRestart the GUI? This releases all "
            u"Enigma2 memory.", default=False, warn=True)

    def confirmRestart(self, answer):
        if answer:
            self.session.open(TryQuitMainloop, 3)


# ============================ تطبيق الهاتف: الخدمة والاقتران ============================
_remote = {"api": None, "store": None, "tcp": None, "udp": None, "jobs": None, "session": None, "port": None}


def is_lan_ip(ip):
    try:
        import ipaddress
        a = ipaddress.ip_address(str(ip).split("%")[0])
        if getattr(a, "ipv4_mapped", None):
            a = a.ipv4_mapped
        return a.is_private or a.is_loopback or a.is_link_local
    except Exception:
        return False


def box_name():
    for path in ("/proc/stb/info/model", "/etc/hostname"):
        name = read_file(path, "").strip()
        if name:
            return name[:40]
    return "Receiver"


class PanelBackend(object):
    """What the mobile API may do. Everything goes through the panel's own, already guarded, functions."""

    def __init__(self):
        self.jobs = remote_api.Jobs()
        self._cmd_text = None
        self._cats = []

    def name(self):
        return box_name()

    def version(self):
        return PLUGIN_VERSION

    # ---- data
    def _items(self):
        text = read_cache()
        if text != self._cmd_text:
            self._cmd_text = text
            self._cats = parse_commands(text) if text else []
        return self._cats

    def _indexed(self):
        """[(unique id, item)]: two plugins with the same name in one category must not share an id."""
        flat = [it for _cat, items in self._items() for it in items]
        return list(zip(remote_api.unique_ids([item_key(it) for it in flat]), flat))

    def _find(self, key):
        for uid, it in self._indexed():
            if uid == key:
                return it
        return None

    def info(self):
        try:
            up = int(float(read_file("/proc/uptime", "0").split()[0]))
        except Exception:
            up = 0
        hdd = {}
        try:
            st = os.statvfs("/media/hdd")
            hdd = {"total_mb": st.f_blocks * st.f_frsize // 1048576, "free_mb": st.f_bavail * st.f_frsize // 1048576}
        except Exception:
            pass
        image = ""
        for line in read_file("/etc/image-version", "").splitlines():
            if line.startswith(("distro=", "version=")):
                image += line.split("=", 1)[1].strip() + " "
        return {"name": box_name(), "image": image.strip() or (read_file("/etc/issue", "").splitlines() or [""])[0].strip(),
                "python": sys.version.split()[0], "ip": get_ip(), "mac": remote_api.get_mac(), "uptime": up,
                "panel": PLUGIN_VERSION, "ram": ram_summary(), "enigma_mb": enigma_rss_mb(), "hdd": hdd,
                "notifications": notif_count(), "updates_enabled": updates_enabled()}

    def plugins(self, q="", cat=""):
        q = (q or "").strip().lower()
        chk = installed_checker()
        out = []
        for uid, it in self._indexed():
            c = it.get("cat", "")
            if cat and c != cat:
                continue
            if q and q not in (it["name"] + " " + it.get("author", "") + " " + it.get("desc", "")).lower():
                continue
            inst = bool(chk(it))
            out.append({"id": uid, "name": it["name"], "author": it.get("author", ""), "cat": c,
                        "desc": it.get("desc", "")[:200], "installed": inst,
                        "update": bool(inst and update_available(it))})
        return out

    # ---- jobs
    def _busy(self):
        return {"error": "another job is running", "status": 409} if self.jobs.any_running() else None

    def start_install(self, key, confirm=False):
        busy = self._busy()
        if busy:
            return busy
        it = self._find(key)
        if not it:
            return {"error": "plugin not found", "status": 404}
        bad = scan_danger(it["cmd"])
        if any(level >= 2 for level, _l, _t in bad):
            return {"error": "blocked: critical operation found in the command", "status": 403,
                    "warnings": [label for _lv, label, _tx in bad]}
        if bad and not confirm:
            return {"error": "confirmation required", "status": 409, "warnings": [label for _lv, label, _tx in bad]}
        before = snapshot_system()

        def done(rc):
            _remote_call(self._finish, it, before, rc, False)
        return {"job": self.jobs.start(it["cmd"], "install: " + it["name"], done)}

    def start_remove(self, key):
        busy = self._busy()
        if busy:
            return busy
        it = self._find(key)
        if not it:
            return {"error": "plugin not found", "status": 404}
        info = uninstall_info(it)
        if not info:
            return {"error": "not installed", "status": 404}
        before = snapshot_system()

        def done(rc):
            _remote_call(self._finish, it, before, rc, True)
        return {"job": self.jobs.start(build_uninstall_cmd(info), "remove: " + it["name"], done)}

    def _finish(self, it, before, rc, removing):
        try:
            after = snapshot_system()
            if removing:
                finish_uninstall(it, after)
            else:
                record_install(it, before, after, rc)
            reset_installed_cache()
        except Exception as e:
            dlog_error("remote job bookkeeping: %s" % e)

    def job(self, jid, since):
        return self.jobs.get(jid, since)

    # ---- notifications / ram / backup
    def notifications(self):
        return load_notifs()

    def delete_notifications(self, ids):
        before = notif_count()
        remove_notifs([x["id"] for x in load_notifs()] if ids is None else ids)
        return before - notif_count()

    def ram(self):
        procs = [{"name": g["name"], "count": g["count"], "mb": round(g["mb"], 1), "protected": g["protected"],
                  "note": g["note"]} for g in list_processes(15)]
        plugs = [{"name": r["name"], "kind": r["kind"], "mods": r["mods"], "kb": int(r["kb"])} for r in loaded_plugins(15)]
        return {"summary": ram_summary(), "enigma_mb": enigma_rss_mb(), "processes": procs, "plugins": plugs,
                "auto": _state.get("autoram", "off")}

    def free_ram(self):
        before, after = free_ram()
        return {"before": before, "after": after}

    def clean_tmp(self):
        files = tmp_candidates()
        freed = clean_tmp(files)
        return {"files": len(files), "freed_mb": round(freed / 1048576.0, 1)}

    def make_backup(self):
        folder = _state.get("backupdir") or backup_locations()[0][0]
        target, n = make_backup(folder)
        return {"path": target, "files": n}

    def list_backups(self):
        folder = _state.get("backupdir") or backup_locations()[0][0]
        return [{"name": n, "stamp": backup_stamp(n)} for n in list_backups(folder)]

    def restart_gui(self):
        session = _remote.get("session")
        if session is not None:
            _remote_call(lambda: session.open(TryQuitMainloop, 3), delay=1.0)


def _remote_call(fn, *args, delay=0.0):
    """Run fn in the Enigma2 main thread (the reactor)."""
    try:
        from twisted.internet import reactor
        if delay:
            reactor.callFromThread(reactor.callLater, delay, fn, *args)
        else:
            reactor.callFromThread(fn, *args)
    except Exception as e:
        dlog_error("remote_call: %s" % e)


def remote_api_obj():
    if _remote["api"] is None:
        dev = remote_api.device_id()
        _remote["store"] = remote_api.PairingStore(dev)
        _remote["api"] = remote_api.Api(_remote["store"], PanelBackend())
    return _remote["api"]


def start_remote_server():
    """HTTP API (port 8765) + UDP discovery (8766), only when 'Mobile App Access' is On."""
    if _remote["tcp"] is not None:
        return True
    try:
        from twisted.internet import protocol, reactor
        from twisted.web import resource, server
    except Exception as e:
        dlog_error("remote server: twisted not available (%s)" % e)
        return False
    api = remote_api_obj()

    class ApiResource(resource.Resource):
        isLeaf = True

        def render(self, request):
            try:
                ip = request.getClientAddress().host or ""
            except Exception:
                ip = request.getClientIP() or ""
            if not is_lan_ip(ip):
                request.setResponseCode(403)
                return b'{"error": "local network only"}'
            try:
                headers = dict((k.decode("latin-1"), v[0].decode("latin-1"))
                               for k, v in request.requestHeaders.getAllRawHeaders() if v)
                body = request.content.read(remote_api.MAX_BODY + 1) if request.content else b""
                status, raw, extra = api.handle(request.method.decode("latin-1"), request.uri.decode("latin-1"),
                                                headers, body, ip)
            except Exception as e:
                dlog_error("remote request: %s" % e)
                status, raw, extra = 500, b'{"error": "internal error"}', {}
            request.setResponseCode(status)
            for k, v in extra.items():
                request.setHeader(k.encode("latin-1"), v.encode("latin-1"))
            return raw

    class Discovery(protocol.DatagramProtocol):
        def datagramReceived(self, data, addr):
            if data.strip() == remote_api.DISCOVERY_QUERY and is_lan_ip(addr[0]):
                try:
                    self.transport.write(remote_api.discovery_reply(api), addr)
                except Exception:
                    pass
    site = server.Site(ApiResource())
    port, listener = remote_api.choose_port(remote_api.port_candidates(remote_api.load_port_pref()),
                                            lambda p: reactor.listenTCP(p, site))
    if listener is None:
        dlog_error("remote server: no free port in %s" % (remote_api.API_PORTS,))
        return False
    _remote["tcp"] = listener
    _remote["port"] = port
    api.port = port
    remote_api.save_port_pref(port)
    if port != remote_api.API_PORT:
        dlog_error("remote server: port %d is taken by another service, using %d" % (remote_api.API_PORT, port))
    uport, ulistener = remote_api.choose_port(remote_api.DISCOVERY_PORTS, lambda p: reactor.listenUDP(p, Discovery()))
    _remote["udp"] = ulistener
    return True


def stop_remote_server():
    for key in ("tcp", "udp"):
        port = _remote.get(key)
        if port is not None:
            try:
                port.stopListening()
            except Exception:
                pass
            _remote[key] = None


def configure_remote_server():
    if _state.get("remote", False):
        start_remote_server()
    else:
        stop_remote_server()


def pair_skin():
    c = tc()
    side = 490
    parts = [
        '<screen name="MajorPanelPair" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        wid("p_title", (60, 20, 1700, 70), font=46, fg=c["hi"], valign="center"),
        box((160, 135, 1600, 800), c["card"], 24),
        box((230, 200, side + 40, side + 40), "#FFFFFF", 16, z=2),
        pixw("p_qr", (250, 220, side, side), z=3),
        wid("p_scan", (210, 765, 560, 70), font=24, fg=c["muted"], halign="center", valign="top", z=3),
        wid("p_dev", (860, 190, 840, 50), font=38, fg=c["hi"], valign="center", z=3),
        wid("p_addr", (860, 240, 840, 40), font=28, fg=c["second"], valign="center", z=3),
        wid("p_codelbl", (860, 310, 840, 36), font=26, fg=c["muted"], valign="center", z=3),
        wid("p_code", (860, 346, 840, 120), font=104, fg=c["acc"], valign="center", z=3),
        wid("p_timer", (860, 470, 840, 40), font=28, fg=c["warn"], valign="center", z=3),
        wid("p_listlbl", (860, 515, 840, 34), font=24, fg=c["muted"], valign="center", z=3),
        '<widget name="p_clients" %s backgroundColor="%s" backgroundColorSelected="%s" foregroundColor="%s" '
        'foregroundColorSelected="#FFFFFF" scrollbarMode="showNever"%s transparent="0" zPosition="3"/>' % (
            rect(860, 552, 840, 270), c["card"], c["card"], c["text"], notif_sel_attr(840, 54)),
    ]
    for name, x, w, col in (("key_red", 40, 440, c["red"]), ("key_green", 500, 440, c["green"]),
                            ("key_yellow", 960, 440, c["yellow"]), ("key_blue", 1420, 460, c["blue"])):
        parts.append('<widget name="%s" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" '
                     'cornerRadius="%d" halign="center" valign="center" zPosition="2"/>' % (
                         name, rect(x, 955, w, 66), s(30), col, s(16)))
    parts += [wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
              '</screen>']
    return "\n".join(parts)


class PairScreen(Screen):
    """Pair a phone: QR code + 6 digit code on the TV. The receiver is identified by its MAC; the secret is random."""

    def __init__(self, session):
        self.t = T()
        self.skin = pair_skin()
        Screen.__init__(self, session)
        self.api = remote_api_obj()
        self.known = len(self.api.store.clients)
        self["p_title"] = Label(u"ربط تطبيق الهاتف | Pair Mobile App")
        self["p_qr"] = Pixmap()
        self["p_scan"] = Label(u"امسح الرمز من التطبيق\nScan this code with the app")
        self["p_dev"] = Label("")
        self["p_addr"] = Label("")
        self["p_codelbl"] = Label(u"أو أدخل الرمز يدوياً | or type the code")
        self["p_code"] = Label("")
        self["p_timer"] = Label("")
        self["p_listlbl"] = Label("")
        self["p_clients"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        self["p_clients"].l.setFont(0, gFont("Regular", s(26)))
        self["p_clients"].l.setItemHeight(s(54))
        self._sig = None
        self["key_red"] = Label(u"إلغاء ربط الكل | Unpair all")
        self["key_green"] = Label(u"رمز جديد | New code")
        self["key_yellow"] = Label(u"إلغاء ربط المحدد | Unpair selected")
        self["key_blue"] = Label(u"إغلاق | Close")
        self["hint"] = Label(u"")
        self["actions"] = ActionMap(["OkCancelActions", "ColorActions", "DirectionActions"],
                                    {"green": self.newCode, "ok": self.newCode, "red": self.askRevoke,
                                     "yellow": self.askRevokeOne, "up": self.up, "down": self.down,
                                     "blue": self.close, "cancel": self.close}, -1)
        self.timer = eTimer()
        try:
            self.timer.callback.append(self.tick)
        except AttributeError:
            self._conn = self.timer.timeout.connect(self.tick)
        self.onLayoutFinish.append(self.start)
        self.onClose.append(self.release)

    def release(self):
        try:
            self.timer.stop()
            del self.timer.callback[:]
        except Exception:
            pass
        self.api.pairing.close()                    # الرمز لا يبقى صالحاً بعد إغلاق الشاشة
        release_actions(self["actions"])
        try:
            os.remove(asset_path("pair_qr"))
        except OSError:
            pass

    def start(self):
        if not _state.get("remote", False):
            self["p_code"].setText(u"--")
            self["p_timer"].setText(u"فعّل Mobile App Access من الإعدادات أولاً")
            self["hint"].setText(u"Enable 'Mobile App Access' in Settings first.")
            return
        if not start_remote_server():
            self["p_code"].setText(u"--")
            self["p_timer"].setText(u"تعذر تشغيل الخدمة: كل المنافذ مشغولة | Service could not start (ports busy)")
            self["hint"].setText(u"Ports tried: %s" % ", ".join(str(p) for p in remote_api.API_PORTS))
            return
        self.newCode()
        self.timer.start(1000, False)

    def newCode(self):
        if not _state.get("remote", False):
            return
        code = self.api.pairing.open()
        host = get_ip() or "0.0.0.0"
        name = box_name()
        port = _remote.get("port") or remote_api.API_PORT
        url = remote_api.pairing_url(remote_api.device_id(), host, port, code, name)
        try:
            matrix = remote_api.qr_matrix(url, "M")
            w, h, raw = remote_api.qr_png_raw(matrix, 10, 2)
            os.makedirs(ASSET_DIR, exist_ok=True)
            write_png_rgba(asset_path("pair_qr"), w, h, raw)
            ptr = LoadPixmap(asset_path("pair_qr"))
            if ptr is not None and self["p_qr"].instance is not None:
                self["p_qr"].instance.setPixmap(ptr)
                self["p_qr"].instance.show()
        except Exception as e:
            dlog_error("pair qr: %s" % e)
        self["p_dev"].setText(u"%s   (%s)" % (name, remote_api.get_mac()))
        self["p_addr"].setText(u"%s : %d" % (host, port))
        self["p_code"].setText(u"%s %s" % (code[:3], code[3:]))
        self["hint"].setText(u"UP/DOWN : select a phone     YELLOW : unpair selected     RED : unpair all     "
                             u"GREEN / OK : new code     EXIT : close")
        self.known = len(self.api.store.clients)
        self.tick()

    def tick(self):
        left = self.api.pairing.remaining()
        paired = self.api.store.listing()
        if len(paired) > self.known:
            self.known = len(paired)
            self["p_timer"].setText(u"تم الربط بنجاح | Paired: %s" % paired[0]["name"])
        elif left:
            self["p_timer"].setText(u"ينتهي الرمز خلال %d ثانية | expires in %d s" % (left, left))
        else:
            self["p_timer"].setText(u"انتهى الرمز - اضغط الأخضر | Code expired - press GREEN")
        self.known = len(paired)
        self["p_listlbl"].setText(u"الأجهزة المرتبطة | Paired devices (%d)" % len(paired) if paired
                                  else u"لا توجد أجهزة مرتبطة | No paired devices")
        sig = tuple((c["id"], c["name"], c["last"]) for c in paired)
        if sig != self._sig:                                    # لا نعيد بناء القائمة إن لم تتغير (يحفظ مكان المؤشر)
            self._sig = sig
            col = tc()
            txt, mut = hexint(col["text"]), hexint(col["muted"])
            rows = [[c["id"],
                     MultiContentEntryText(pos=(s(14), s(4)), size=(s(540), s(46)), font=0,
                                           flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=c["name"],
                                           color=txt, color_sel=selfg()),
                     MultiContentEntryText(pos=(s(560), s(4)), size=(s(266), s(46)), font=0,
                                           flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER,
                                           text=time.strftime("%Y-%m-%d %H:%M", time.localtime(c["last"])),
                                           color=mut, color_sel=selsub())] for c in paired]
            keep = self["p_clients"].getSelectionIndex()
            self["p_clients"].setList(rows)
            if rows:
                self["p_clients"].moveToIndex(min(keep, len(rows) - 1))

    def up(self):
        self["p_clients"].up()

    def down(self):
        self["p_clients"].down()

    def askRevokeOne(self):
        cur = self["p_clients"].getCurrent()
        if not cur:
            return
        self._one = cur[0]
        name = next((c["name"] for c in self.api.store.listing() if c["id"] == cur[0]), "")
        ask(self.session, self.revokeOne, u"إلغاء ربط %s؟\nUnpair %s?" % (name, name), default=False, warn=True)

    def revokeOne(self, answer):
        if answer:
            self.api.store.revoke(self._one)
            self._sig = None
            self.known = len(self.api.store.clients)
            self.tick()

    def askRevoke(self):
        if not self.api.store.clients:
            return
        ask(self.session, self.revoke, u"إلغاء ربط كل الهواتف؟\nUnpair ALL phones?", default=False, warn=True)

    def revoke(self, answer):
        if answer:
            self.api.store.revoke_all()
            self.known = 0
            self.tick()


def notif_sel_attr(w, h):
    t = T()
    try:
        p = asset_path("sel_notif_%dx%d_%s" % (w, h, _state["theme"]))
        if not os.path.isfile(p):
            os.makedirs(os.path.dirname(p), exist_ok=True)
            make_rounded_sel(p, s(w), s(h), t["card"], t["sel"], inset=max(2, s(4)), radius=max(6, s(16)),
                             light=t.get("light", False))
        return ' selectionPixmap="%s"' % p
    except Exception as e:
        dlog_error("notification selection: %s" % e)
        return ""


def notifs_skin():
    c = tc()
    sa = notif_sel_attr(1540, 100)
    parts = [
        '<screen name="MajorPanelNotifications" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        pixw("n_bell", (60, 27, 64, 56), z=3),
        wid("n_title", (150, 20, 1000, 70), font=46, fg=c["hi"], valign="center"),
        wid("n_count", (1300, 20, 560, 70), font=30, fg=c["muted"], halign="right", valign="center"),
        box((160, 135, 1600, 800), c["card"], 24),
        '<widget name="rows" %s backgroundColor="%s" backgroundColorSelected="%s" foregroundColor="%s" '
        'foregroundColorSelected="#FFFFFF" scrollbarMode="showNever"%s transparent="0" zPosition="2"/>' % (
            rect(190, 160, 1540, 750), c["card"], c["card"] if sa else c["sel"], c["text"], sa),
        wid("n_empty", (190, 400, 1540, 120), font=38, fg=c["muted"], halign="center", valign="center", z=3),
    ]
    for name, x, w, col in (("key_red", 40, 440, c["red"]), ("key_green", 500, 440, c["green"]),
                            ("key_yellow", 960, 440, c["yellow"]), ("key_blue", 1420, 460, c["blue"])):
        parts.append('<widget name="%s" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" '
                     'cornerRadius="%d" halign="center" valign="center" zPosition="2"/>' % (
                         name, rect(x, 955, w, 66), s(30), col, s(16)))
    parts += [wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
              '</screen>']
    return "\n".join(parts)


class NotificationsScreen(Screen):
    TAGS = {"panel": (u"PANEL", "warn"), "new": (u"NEW", "ok"), "upd": (u"UPDATE", "accent")}

    def __init__(self, session):
        self.t = T()
        self.skin = notifs_skin()
        Screen.__init__(self, session)
        self.marked = set()
        self.nitems = []
        self["n_bell"] = Pixmap()
        self["n_title"] = Label(u"الإشعارات | Notifications")
        self["n_count"] = Label("")
        self["n_empty"] = Label("")
        self["rows"] = MenuList([], enableWrapAround=True, content=eListboxPythonMultiContent)
        self["rows"].l.setFont(0, gFont("Regular", s(34)))
        self["rows"].l.setFont(1, gFont("Regular", s(24)))
        self["rows"].l.setFont(2, gFont("Regular", s(26)))
        self["rows"].l.setItemHeight(s(100))
        self["key_red"] = Label(u"حذف الكل | Clear all")
        self["key_green"] = Label(u"حذف المحدد | Delete selected")
        self["key_yellow"] = Label(u"تحديد الكل | Select all")
        self["key_blue"] = Label(u"إغلاق | Close")
        self["hint"] = Label(u"OK : mark / unmark     GREEN : delete marked (or the highlighted one)     EXIT : close")
        self["actions"] = ActionMap(
            ["OkCancelActions", "ColorActions", "DirectionActions"],
            {"ok": self.toggle, "green": self.deleteMarked, "red": self.askClear, "yellow": self.toggleAll,
             "blue": self.close, "cancel": self.close, "up": self.up, "down": self.down,
             "left": self.up, "right": self.down}, -1)
        self.onLayoutFinish.append(self.start)
        self.onClose.append(self.releaseKeys)

    def releaseKeys(self):
        release_actions(self["actions"])

    def start(self):
        try:
            inst = self["n_bell"].instance
            ptr = badge_pix("bell_on")
            if inst is not None and ptr:
                inst.setPixmap(ptr)
                inst.show()
        except Exception as e:
            dlog_error("notification bell: %s" % e)
        self.refresh()

    def refresh(self, keep=None):
        self.nitems = load_notifs()
        self.marked &= set(x["id"] for x in self.nitems)
        c = tc()
        txt, sec, mut = hexint(c["text"]), hexint(c["second"]), hexint(c["muted"])
        tick = badge_pix("check_small")
        rows = []
        for x in self.nitems:
            tag, col = self.TAGS.get(x["type"], (u"", "muted"))
            tagc = hexint(self.t[col])
            row = [x["id"],
                   MultiContentEntryText(pos=(s(76), s(10)), size=(s(1100), s(46)), font=0,
                                         flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=x["title"],
                                         color=txt, color_sel=selfg()),
                   MultiContentEntryText(pos=(s(76), s(56)), size=(s(1100), s(34)), font=1,
                                         flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=x["text"],
                                         color=sec, color_sel=selsub()),
                   MultiContentEntryText(pos=(s(1180), s(10)), size=(s(330), s(46)), font=2,
                                         flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER, text=tag,
                                         color=tagc, color_sel=tagc),
                   MultiContentEntryText(pos=(s(1180), s(56)), size=(s(330), s(34)), font=1,
                                         flags=RT_HALIGN_RIGHT | RT_VALIGN_CENTER,
                                         text=time.strftime("%Y-%m-%d  %H:%M", time.localtime(x["ts"])) if x["ts"] else "",
                                         color=mut, color_sel=selsub())]
            if x["id"] in self.marked and tick is not None:
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(24), s(34)), size=(s(32), s(32)),
                                                             png=tick, flags=BT_SCALE))
            rows.append(row)
        idx = 0
        if keep:
            for i, x in enumerate(self.nitems):
                if x["id"] == keep:
                    idx = i
        self["rows"].setList(rows)
        if rows:
            self["rows"].moveToIndex(min(idx, len(rows) - 1))
        self["n_empty"].setText(u"" if rows else u"لا توجد إشعارات | No notifications")
        n = len(self.nitems)
        self["n_count"].setText((u"%d notification(s)" % n) + (u"   |   %d marked" % len(self.marked) if self.marked else u""))
        self["key_yellow"].setText(u"إلغاء التحديد | Unselect all" if self.nitems and len(self.marked) == n
                                   else u"تحديد الكل | Select all")

    def current(self):
        cur = self["rows"].getCurrent()
        return cur[0] if cur else None

    def up(self):
        self["rows"].up()

    def down(self):
        self["rows"].down()

    def toggle(self):
        key = self.current()
        if not key:
            return
        if key in self.marked:
            self.marked.discard(key)
        else:
            self.marked.add(key)
        self.refresh(key)
        self["rows"].down()

    def toggleAll(self):
        if not self.nitems:
            return
        if len(self.marked) == len(self.nitems):
            self.marked = set()
        else:
            self.marked = set(x["id"] for x in self.nitems)
        self.refresh(self.current())

    def deleteMarked(self):
        ids = set(self.marked)
        if not ids and self.current():
            ids = set([self.current()])                 # لا يوجد تحديد: نحذف الإشعار المظلّل
        if not ids:
            return
        keep_idx = self["rows"].getSelectionIndex()
        remove_notifs(ids)
        self.marked = set()
        self.refresh()
        if self.nitems:
            self["rows"].moveToIndex(min(keep_idx, len(self.nitems) - 1))

    def askClear(self):
        if not self.nitems:
            return
        ask(self.session, self.clearAll, u"حذف جميع الإشعارات؟\nClear all notifications?", default=False)

    def clearAll(self, answer):
        if answer:
            remove_notifs([x["id"] for x in self.nitems])
            self.marked = set()
            self.refresh()


# --------------------------------- شاشة معلومات الجهاز (زر INFO) ---------------------------------
def get_macs():
    """[(label, MAC)] of the real network interfaces: LAN (eth*) first, then WLAN."""
    out = []
    try:
        names = sorted(os.listdir("/sys/class/net"), key=lambda n: (not n.startswith("eth"), n))
    except OSError:
        return out
    for n in names:
        if n == "lo" or n.startswith(("sit", "tun", "tap", "dummy", "bond", "docker", "veth", "br", "ip6", "teql", "ifb", "gre", "erspan", "ovs", "vir")):
            continue
        mac = read_file("/sys/class/net/%s/address" % n).upper()
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac) or mac == "00:00:00:00:00:00":
            continue
        label = "LAN" if n.startswith("eth") else ("WLAN" if n.startswith(("wlan", "ra", "wl")) else n.upper())
        out.append((label, mac))
    return out[:2]


def get_usb_devices():
    """USB storage devices (even when not mounted): name, mount point(s), file system and used / total space."""
    mounts = []
    for line in read_file("/proc/mounts").splitlines():
        p = line.split()
        if len(p) >= 3 and p[0].startswith("/dev/sd"):
            mounts.append((p[0], p[1].replace("\\040", " "), p[2]))
    devs = []
    try:
        blocks = sorted(b for b in os.listdir("/sys/block") if re.match(r"^sd[a-z]+$", b))
    except OSError:
        blocks = []
    for b in blocks:
        try:
            if "/usb" not in os.path.realpath("/sys/block/%s" % b):
                continue
        except OSError:
            continue
        name = " ".join(read_file("/sys/block/%s/device/%s" % (b, k)) for k in ("vendor", "model")).strip()
        name = re.sub(r"\s+", " ", name) or "USB Storage"
        try:
            disk = int(read_file("/sys/block/%s/size" % b, "0")) * 512
        except ValueError:
            disk = 0
        used = total = 0
        mts, fs = [], []
        for dev, mnt, fst in mounts:
            if re.sub(r"\d+$", "", os.path.basename(dev)) != b:
                continue
            try:
                st = os.statvfs(mnt)
            except Exception:
                continue
            u = (st.f_blocks - st.f_bfree) * st.f_frsize
            total += u + st.f_bavail * st.f_frsize
            used += u
            mts.append(mnt)
            if fst not in fs:
                fs.append(fst)
        devs.append({"dev": "/dev/" + b, "name": name, "disk": disk, "used": used, "total": total,
                     "mounts": mts, "fs": fs})
    return devs


def info_skin(keys):
    """Large (about 1.5x) reading layout. keys = ordered list of (key, label, has_bar)."""
    c = tc()
    parts = [
        '<screen name="MajorPanelInfo" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        box((0, 0, 1920, 110), c["card"]),
        '<eLabel position="0,%d" size="%d,%d" backgroundColor="%s" zPosition="1"/>' % (s(106), _W, max(2, s(4)), c["hdr"]),
        wid("i_title", (60, 20, 1300, 70), font=46, fg=c["hi"], valign="center"),
        wid("i_clock", (1560, 20, 300, 70), font=52, fg=c["hi"], halign="right", valign="center"),
        box((120, 135, 1680, 800), c["card"], 24),
        wid("i_model", (140, 165, 560, 80), font=44, fg=c["hi"], halign="center", valign="center"),
        pixw("i_pic", (150, 265, 540, 190)),
        wid("i_image", (140, 470, 560, 46), font=30, fg=c["muted"], halign="center", valign="center"),
        wid("i_py", (140, 520, 560, 46), font=30, fg=c["second"], halign="center", valign="center"),
        box((718, 165, 2, 740), c["line"], z=2),
    ]
    y = 160
    for key, label, bar in keys:
        if key == "sep":
            parts.append(box((745, y + 8, 1025, 2), c["line"], z=2))
            y += 22
            continue
        h = 62 if key == "usbm" else 74
        parts.append(wid("l_" + key, (745, y, 270, h), font=32, fg=c["muted"], valign="center", extra='noWrap="1"'))
        parts.append(wid("v_" + key, (1015, y, 760, h), font=36, fg=c["text"], valign="center", extra='noWrap="1"'))
        y += h
        if bar:
            parts.append(barw("bar_" + key, (1015, y - 4, 760, 14), c["card"]))
            y += 26
    parts += [
        '<widget name="key_red" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" cornerRadius="%d" '
        'halign="center" valign="center" zPosition="2"/>' % (rect(500, 955, 440, 66), s(30), c["red"], s(16)),
        '<widget name="key_green" %s font="Regular;%d" foregroundColor="#FFFFFF" backgroundColor="%s" cornerRadius="%d" '
        'halign="center" valign="center" zPosition="2"/>' % (rect(980, 955, 440, 66), s(30), c["green"], s(16)),
        wid("hint", (40, 1030, 1840, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
        '</screen>',
    ]
    return "\n".join(parts)


class MajorPanelInfo(Screen):
    """INFO key: the receiver details of the panel (model, image, Python, IP, MAC, CPU, RAM, HDD) + USB devices,
    drawn big. LEFT / RIGHT switches between several USB devices; the numbers refresh every 3 seconds."""
    SEGW = 760

    def __init__(self, session):
        self.t = T()
        self.macs = get_macs()
        self.rowdefs = [("ip", "IP Address", False)]
        for i, (lab, _m) in enumerate(self.macs or [("LAN", "")]):
            self.rowdefs.append(("mac%d" % i, "MAC " + lab, False))
        self.rowdefs += [("cpu", "CPU", False), ("ram", "RAM", True), ("hdd", "HDD", True), ("sep", "", False),
                      ("usbn", "USB", False), ("usbm", "Mount", False), ("usbs", "Space", True)]
        self.skin = info_skin(self.rowdefs)
        Screen.__init__(self, session)
        self.setTitle(TITLE)
        self.closing = False
        self.usbIdx = 0
        self.usb = []
        self.barKey = {}
        self.segPix = None
        for k, _l, bar in self.rowdefs:
            if k != "sep":
                self["l_" + k] = Label("")
                self["v_" + k] = Label("")
            if bar:
                self["bar_" + k] = MenuList([], content=eListboxPythonMultiContent)
                self["bar_" + k].l.setItemHeight(s(14))
        for n in ("i_title", "i_clock", "i_model", "i_image", "i_py"):
            self[n] = Label("")
        self["i_pic"] = Pixmap()
        self["key_red"] = Label(u"إغلاق | Close")
        self["key_green"] = Label(u"تحديث | Refresh")
        self["hint"] = Label("LEFT / RIGHT : switch USB device     GREEN : refresh     OK / INFO / EXIT : close")
        self["actions"] = ActionMap(
            ["OkCancelActions", "ColorActions", "DirectionActions", "EPGSelectActions"],
            dict((k, safe(v)) for k, v in {
                "ok": self.close, "cancel": self.close, "red": self.close, "info": self.close,
                "green": self.refresh, "left": lambda: self.moveUsb(-1), "right": lambda: self.moveUsb(1),
                "up": lambda: None, "down": lambda: None}.items()), -1)
        self.timer = eTimer()
        self._tconn = []
        try:
            self.timer.callback.append(self.refresh)
        except AttributeError:
            self._tconn.append(self.timer.timeout.connect(self.refresh))
        self.onClose.append(self.releaseAll)
        self.onLayoutFinish.append(self.start)

    def releaseAll(self):
        self.closing = True
        try:
            self.timer.stop()
            del self.timer.callback[:]
        except Exception:
            pass
        self._tconn = []
        release_actions(self["actions"])

    def start(self):
        try:
            self.build()
        except Exception:
            dlog_error("info start failed:\n%s" % traceback.format_exc())

    def build(self):
        try:
            noNativeKeys(self)
        except Exception as e:
            dlog_error("info noNativeKeys: %s" % e)
        n = BAR_SEGS if self.t["stops"] else 3
        try:
            self.segPix = {"off": pix("seg_off"), "on": [pix("seg_on%d" % i) for i in range(n)]}
        except Exception as e:
            dlog_error("info bars: %s" % e)
            self.segPix = None
        for k, _l, bar in self.rowdefs:
            if bar:
                try:
                    self["bar_" + k].instance.setSelectionEnable(0)
                except Exception:
                    pass
        self["i_title"].setText(u"معلومات الجهاز | Device Info")
        for k, lab, _b in self.rowdefs:
            if k != "sep":
                self["l_" + k].setText(lab)
        try:
            title, image, ids = get_box_details()
        except Exception:
            title, image, ids = "Enigma2", "", []
        self["i_model"].setText(title)
        self["i_image"].setText(image)
        self["i_py"].setText("Python %d.%d.%d" % tuple(sys.version_info[:3]))
        try:
            self.setPicture(find_box_image(ids))
        except Exception as e:
            dlog_error("info picture: %s" % e)
        try:
            self["v_cpu"].setText(get_cpu())
        except Exception as e:
            dlog_error("info cpu: %s" % e)
        self.refresh()
        self.timer.start(3000, False)

    def setPicture(self, path):
        inst = self["i_pic"].instance
        ptr = LoadPixmap(path) if path else None
        if not inst or not ptr:
            return
        maxw, maxh = s(540), s(190)
        size = png_size(path) or (maxw, maxh)
        ratio = min(maxw / float(size[0]), maxh / float(size[1]))
        w, h = max(1, int(size[0] * ratio)), max(1, int(size[1] * ratio))
        try:
            inst.setScale(1)
        except Exception:
            pass
        inst.resize(eSize(w, h))
        inst.move(ePoint(s(150) + (maxw - w) // 2, s(265) + (maxh - h) // 2))
        inst.setPixmap(ptr)
        inst.show()

    def setBar(self, key, pct):
        pixs = self.segPix
        if not pixs or not pixs["off"]:
            return
        on = 0 if pct <= 0 else max(1, int(round(BAR_SEGS * min(pct, 100.0) / 100.0)))
        level = -1 if self.t["stops"] else (0 if pct < 75 else (1 if pct < 90 else 2))
        if self.barKey.get(key) == (on, level):
            return
        self.barKey[key] = (on, level)
        pitch = self.SEGW / float(BAR_SEGS)
        row = [key]
        for i in range(BAR_SEGS):
            ptr = pixs["on"][i if level < 0 else level] if i < on else pixs["off"]
            if ptr:
                row.append(MultiContentEntryPixmapAlphaBlend(pos=(s(i * pitch), 0), size=(max(2, s(pitch - 4)), s(14)),
                                                             png=ptr, flags=BT_SCALE))
        self["bar_" + key].setList([row])

    def put(self, key, text, color=None):
        self["v_" + key].setText(text)
        setColor(self["v_" + key], color or self.t["text"])

    def moveUsb(self, step):
        if len(self.usb) > 1:
            self.usbIdx = (self.usbIdx + step) % len(self.usb)
            self.showUsb()

    def refresh(self):
        if self.closing:
            return
        c = self.t
        try:
            ip = get_ip()
            self.put("ip", ip or "Not connected", c["accent"] if ip else c["muted"])
        except Exception:
            pass
        macs = self.macs or [("LAN", "")]
        for i, (_lab, mac) in enumerate(macs):
            self.put("mac%d" % i, mac or "Not found", None if mac else c["muted"])
        try:
            used, total = get_meminfo()
            if total:
                pct = used * 100.0 / total
                self.put("ram", "%d / %d MB   (%d%%)" % (used, total, pct))
                self.setBar("ram", pct)
        except Exception:
            pass
        try:
            hdd = get_hdd()
            if hdd and hdd["total"]:
                pct = hdd["used"] * 100.0 / hdd["total"]
                self.put("hdd", "%s   (%d%%)" % (fmt_pair(hdd["used"], hdd["total"]), pct))
                self.setBar("hdd", pct)
            else:
                self.put("hdd", "Not connected", c["muted"])
                self.setBar("hdd", 0)
        except Exception:
            pass
        try:
            self.usb = get_usb_devices()
        except Exception as e:
            dlog_error("get_usb_devices: %s" % e)
            self.usb = []
        self.usbIdx = min(self.usbIdx, max(len(self.usb) - 1, 0))
        self.showUsb()

    def showUsb(self):
        c = self.t
        if not self.usb:
            self.put("usbn", "Not connected", c["muted"])
            self.put("usbm", "")
            self.put("usbs", "")
            self.setBar("usbs", 0)
            return
        d = self.usb[self.usbIdx]
        tag = ("   (%d/%d)" % (self.usbIdx + 1, len(self.usb))) if len(self.usb) > 1 else ""
        self.put("usbn", d["name"] + tag, c["accent"])
        if d["total"]:
            pct = d["used"] * 100.0 / d["total"]
            free = d["total"] - d["used"]
            self.put("usbm", "%s   |   %s" % (", ".join(d["mounts"][:2]), "/".join(d["fs"])))
            self.put("usbs", "%s   (%d%%)   Free %s" % (fmt_pair(d["used"], d["total"]), pct, fmt_size(free)))
            self.setBar("usbs", pct)
        else:
            self.put("usbm", "%s   |   Not mounted" % d["dev"], c["warn"])
            self.put("usbs", ("Size %s" % fmt_size(d["disk"])) if d["disk"] else "")
            self.setBar("usbs", 0)


# --------------------------------- شاشة التيرمنال ------------------------------
# نافذة مثل شاشة Console في الصورة: صندوق مستدير فوق الفيديو، عنوان، سجل ملوّن (ألوان ANSI)،
# وزرّان:  Cancel (أحمر) / Hide (أخضر).  الأمر الحقيقي والروابط لا تظهر (تُستبدل بـ [link hidden]).
VERB_INSTALL = u"التثبيت التلقائي لـ"
VERB_UPDATE = u"التحديث التلقائي لـ"
VERB_UNINSTALL = u"إزالة"

LOG_X, LOG_Y, LOG_W, LOG_H, LOG_LINE = 316, 214, 1270, 680, 34
WRAP_COLS = 84
MONO_SIZE = 24                  # 84 columns x 0.602 em must stay inside LOG_W
MONO_FONT = None                # name of the monospaced font once registered (None = not available)
MONO_PATHS = (os.path.join(PLUGIN_DIR, "fonts", "DejaVuSansMono.ttf"),
              "/usr/share/fonts/DejaVuSansMono.ttf",
              "/usr/share/fonts/ttf-dejavu/DejaVuSansMono.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf",
              "/usr/share/fonts/LiberationMono-Regular.ttf",
              "/usr/share/fonts/truetype/liberation/LiberationMono-Regular.ttf")
ARABIC_RE = re.compile(u"[\u0600-\u06ff\u0750-\u077f\ufb50-\ufdff\ufe70-\ufeff]")
MAX_LINES = 300
MAX_ROWS = 600
DEF_FG = "#D6E2F5"
ANSI_NORMAL = {30: "#8FA0BF", 31: "#FF5C6C", 32: "#3DDC84", 33: "#FFD54A",
               34: "#5AA9FF", 35: "#E27BFF", 36: "#3DE3E3", 37: "#E8F1FF"}
ANSI_BRIGHT = {30: "#B4C2DC", 31: "#FF8090", 32: "#6BFFA8", 33: "#FFE985",
               34: "#8CC4FF", 35: "#F0A8FF", 36: "#8CF5F5", 37: "#FFFFFF"}

SGR_RE = re.compile(r"\x1b\[([0-9;]*)m")                              # ألوان فقط
CSI_OTHER_RE = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-ln-~]")            # أي تحكم آخر (مؤشر / مسح ...)
OSC_RE = re.compile(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)")             # عنوان النافذة
CHARSET_RE = re.compile(r"\x1b[()][0-9A-Za-z]")
ESC_DONE_RE = re.compile(r"\x1b(?:\[[0-9;?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\)|[()][0-9A-Za-z]|[=>78M])")
CTRL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1a\x1c-\x1f]")        # رموز تحكم متبقية (ما عدا ESC)
URL_RE = re.compile(r"(?:https?|ftps?)://[^\s'\"<>]+", re.I)
XTRACE_RE = re.compile(r"^\++ ")                                      # أسطر "+ command" الناتجة عن sh -x
LINK_MASK = u"[link hidden]"


def sgr_apply(params, state):
    """state = (foreground code or None, bold)."""
    fg, bold = state
    codes = [int(p) if p.isdigit() else 0 for p in params.split(";")] if params else [0]
    i = 0
    while i < len(codes):
        c = codes[i]
        if c == 0:
            fg, bold = None, False
        elif c == 1:
            bold = True
        elif c == 22:
            bold = False
        elif 30 <= c <= 37:
            fg = c
        elif 90 <= c <= 97:
            fg, bold = c - 60, True
        elif c == 39:
            fg = None
        elif c in (38, 48):                         # ألوان 256 / RGB: نتجاهلها
            i += 2 if (i + 1 < len(codes) and codes[i + 1] == 5) else 4
        i += 1
    return fg, bold


def sgr_color(state):
    fg, bold = state
    if fg is None:
        return "#FFFFFF" if bold else DEF_FG
    return (ANSI_BRIGHT if bold else ANSI_NORMAL)[fg]


def scan_line(line, state):
    """Returns (hex color of the first visible text in the line, state after the line)."""
    first = None
    last = 0
    for m in SGR_RE.finditer(line):
        if first is None and line[last:m.start()].strip():
            first = state
        state = sgr_apply(m.group(1), state)
        last = m.end()
    if first is None:
        first = state
    return sgr_color(first), state


def run_skin():
    c = tc()
    fill = "#10" + (c["term"] if c["light"] else c["card2"]).lstrip("#")          # لون الصندوق (شبه معتم)
    parts = [
        '<screen name="MajorPanelRun" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="#99000000">' % (_W, _H),
        box((258, 83, 1366, 921), c["acc"], 34, z=0),
        box((261, 86, 1360, 915), fill, 32, z=1),
        wid("title", (316, 112, 1250, 84), font=40, fg="#FFFFFF", valign="center"),
        '<widget name="log" %s backgroundColor="%s" backgroundColorSelected="%s" scrollbarMode="showNever" '
        'transparent="1" zPosition="3"/>' % (rect(LOG_X, LOG_Y, LOG_W, LOG_H), fill, fill),
        box((LOG_X + LOG_W + 10, LOG_Y, 6, LOG_H), c["line"], 3, z=2),
        '<widget name="sb" %s backgroundColor="%s" cornerRadius="%d" transparent="0" zPosition="3"/>' % (
            rect(LOG_X + LOG_W + 10, LOG_Y, 6, 40), c["acc"], s(3)),
        box((338, 944, 18, 18), c["red"], 9, z=2),
        wid("key_red", (370, 924, 190, 58), font=30, fg="#FFFFFF", halign="left", valign="center"),
        box((568, 944, 18, 18), c["green"], 9, z=2),
        wid("key_green", (600, 924, 330, 58), font=30, fg="#FFFFFF", halign="left", valign="center"),
        wid("status", (940, 924, 630, 58), font=28, fg=("#F2B83A" if c["light"] else c["warn"]), halign="right", valign="center"),
        '</screen>',
    ]
    return "\n".join(parts)


def run_in_pty(cmd, holder, out):
    """Worker thread: runs `cmd` on a pseudo-terminal (so the output behaves like a real terminal:
    line by line, colors, progress bars...) and appends the decoded text to the deque `out`.
    The UI polls the deque from the main thread - no cross-thread GUI calls."""
    master = None
    try:
        master, slave = pty.openpty()
        try:
            fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 110, 0, 0))
        except Exception:
            pass
        env = dict(os.environ)
        env.update({"TERM": "xterm", "COLUMNS": "110", "LINES": "40"})
        proc = subprocess.Popen(["/bin/sh", "-c", cmd], stdin=subprocess.DEVNULL,
                                stdout=slave, stderr=slave, close_fds=True, env=env,
                                start_new_session=True)
        holder["proc"] = proc
        os.close(slave)
        decoder = codecs.getincrementaldecoder("utf-8")("ignore")
        while True:
            ready, _, _ = select.select([master], [], [], 0.5)
            if ready:
                try:
                    chunk = os.read(master, 4096)
                except OSError:
                    break
                if not chunk:
                    break
                text = decoder.decode(chunk)
                if text:
                    out.append(text)
            elif proc.poll() is not None:       # انتهى الأمر ولا يوجد ناتج متبقٍ
                break
        rc = proc.wait()
    except Exception as e:
        holder["error"] = str(e)
        dlog("pty error: %s" % e)
        rc = -2
    finally:
        if master is not None:
            try:
                os.close(master)
            except OSError:
                pass
    holder["rc"] = rc


def register_mono_font():
    """Registers a monospaced font once, so ASCII-art banners keep their columns (a proportional font breaks them)."""
    global MONO_FONT
    if MONO_FONT is not None:
        return MONO_FONT
    try:
        from enigma import addFont
    except Exception:
        MONO_FONT = ""
        return MONO_FONT
    for path in MONO_PATHS:
        if not os.path.isfile(path):
            continue
        try:
            try:
                addFont(path, "MajorMono", 100, False, 0)
            except TypeError:
                addFont(path, "MajorMono", 100, False)
            MONO_FONT = "MajorMono"
            return MONO_FONT
        except Exception as e:
            dlog("mono font failed (%s): %s" % (path, e))
    MONO_FONT = ""
    return MONO_FONT


class RunScreen(Screen):
    def __init__(self, session, items, verb=VERB_INSTALL, kind="install"):
        self.t = T()
        self.skin = run_skin()
        Screen.__init__(self, session)
        self.runItems = list(items)        # one item, or several that run one after another in this window
        self.total = len(self.runItems)
        self.batch = self.total > 1
        self.verb = verb
        self.kind = kind                # install | uninstall | update
        self.idx = 0
        self.item = self.runItems[0]
        self.before = None              # (folders, packages) of the box just before the current item started
        self.cmds = []                  # commands already started - never shown in the log
        self.nGood = 0
        self.nFail = 0
        self.lastRc = 0
        self.lastGood = False
        self.cancelled = False
        self.lines = []         # finished lines (raw, with color codes)
        self.partial = ""       # current unfinished line
        self.carry = ""         # incomplete escape sequence waiting for the next chunk
        self.cr = False         # last char was a bare carriage return (progress bars)
        self.done = False       # the whole run is over
        self.itemDone = True    # the current item is over
        self.success = False    # at least one item went well (offers the GUI restart)
        self.closed = False
        self.hidden = False
        self.follow = True      # keep the window on the last lines
        self.offset = 0         # first visible row (when the user scrolled up)
        self.allrows = []       # [(text, color)] - every wrapped row of the log
        self.dirty = False
        self.ticks = 0
        self.gotOutput = False
        self.mode = ""
        self.q = collections.deque()
        self.holder = {"rc": None, "proc": None, "error": None}
        self.container = None

        self["title"] = Label(self.titleFor(0))
        self["log"] = MenuList([], content=eListboxPythonMultiContent)
        self["log"].l.setFont(0, gFont("Regular", s(26)))
        self.mono = bool(register_mono_font())
        if self.mono:
            self["log"].l.setFont(1, gFont(MONO_FONT, s(MONO_SIZE)))
        self["log"].l.setItemHeight(s(LOG_LINE))
        self["sb"] = Label("")
        self["status"] = Label(u"جارٍ التنفيذ... | Running...")
        self["key_red"] = Label(u"Cancel")
        self["key_green"] = Label(u"Hide")
        self["actions"] = ActionMap(
            ["OkCancelActions", "ColorActions", "DirectionActions"],
            {
                "red": self.onRed, "cancel": self.onRed,
                "green": self.onGreen, "ok": self.onOk,
                "up": self.scrollUp, "down": self.scrollDown,
                "left": self.pageUp, "right": self.pageDown,
            }, -1)
        self.pollTimer = eTimer()
        try:
            self.pollTimer.callback.append(self.poll)
        except AttributeError:
            self._pollConn = self.pollTimer.timeout.connect(self.poll)
        self.onLayoutFinish.append(self.start)
        self.onClose.append(self.cleanup)

    def releaseKeys(self):
        release_actions(self["actions"])

    # ------------------------------ السجل -----------------------------------
    def feed(self, text):
        text = self.carry + text
        self.carry = ""
        k = text.rfind("\x1b")
        if k != -1 and not ESC_DONE_RE.match(text, k) and len(text) - k < 64:
            self.carry = text[k:]               # تسلسل ألوان مقطوع: ننتظر باقيه
            text = text[:k]
        text = OSC_RE.sub("", text)
        text = CSI_OTHER_RE.sub("", text)
        text = CHARSET_RE.sub("", text).replace("\t", "    ")
        for part in re.split(r"(\r\n|\n|\r)", text):
            if part == "":
                continue
            if part == "\r":
                self.cr = True
            elif part in ("\n", "\r\n"):
                self.lines.append(self.partial)
                self.partial = ""
                self.cr = False
            else:
                part = CTRL_RE.sub("", part)
                if self.cr:             # شريط تقدم: استبدل السطر الحالي
                    self.partial = ""
                    self.cr = False
                self.partial += part
        if len(self.lines) > MAX_LINES:
            del self.lines[:-MAX_LINES]
        self.dirty = True

    def render(self):
        if self.closed:
            return
        self.dirty = False
        state = (None, False)
        cmds = [c for c in self.cmds if c]
        allrows = []
        for raw in self.lines + ([self.partial] if self.partial else []):
            col, state = scan_line(raw, state)
            plain = SGR_RE.sub("", raw)
            if XTRACE_RE.match(plain):
                continue
            for c in cmds:
                plain = plain.replace(c, "")                # لا يظهر أمر التنفيذ نفسه
            plain = URL_RE.sub(LINK_MASK, plain)            # ولا تظهر الروابط
            color = hexint(col)
            for seg in (textwrap.wrap(plain, WRAP_COLS, drop_whitespace=False,
                                      replace_whitespace=False) or [""]):
                allrows.append((seg, color))
        if len(allrows) > MAX_ROWS:
            allrows = allrows[-MAX_ROWS:]
        self.allrows = allrows
        self.draw()

    def visRows(self):
        return max(1, LOG_H // LOG_LINE)

    def draw(self):
        """Shows only the rows that fit the window: the last ones while following, otherwise from self.offset."""
        total = len(self.allrows)
        vis = self.visRows()
        maxoff = max(0, total - vis)
        self.offset = maxoff if self.follow else min(max(self.offset, 0), maxoff)
        rows = []
        for seg, color in self.allrows[self.offset:self.offset + vis]:
            rows.append([None, MultiContentEntryText(
                pos=(0, 0), size=(s(LOG_W), s(LOG_LINE)),
                font=1 if (self.mono and not ARABIC_RE.search(seg)) else 0,
                flags=RT_HALIGN_LEFT | RT_VALIGN_CENTER, text=seg, color=color, color_sel=color)])
        self["log"].setList(rows)
        try:
            inst = self["sb"].instance
            if inst:
                if total > vis:
                    th = max(s(30), int(s(LOG_H) * vis / float(total)))
                    y = s(LOG_Y) + int((s(LOG_H) - th) * (self.offset / float(maxoff)))
                    inst.resize(eSize(s(6), th))
                    inst.move(ePoint(s(LOG_X + LOG_W + 10), y))
                    inst.show()
                else:
                    inst.hide()
        except Exception:
            pass

    def moveWin(self, delta):
        maxoff = max(0, len(self.allrows) - self.visRows())
        self.offset = min(max(self.offset + delta, 0), maxoff)
        self.follow = self.offset >= maxoff
        self.draw()

    def titleFor(self, i):
        base = u"%s %s" % (self.verb, self.runItems[i].get("name", ""))
        return (u"(%d/%d)  %s" % (i + 1, self.total, base)) if self.batch else base

    def showCounter(self):
        if self.batch:
            self["status"].setText(u"Installing %d / %d    |    Done %d    |    Left %d" % (
                self.idx + 1, self.total, self.idx, self.total - self.idx))
        else:
            self["status"].setText(u"جارٍ التنفيذ... | Running...")
        setColor(self["status"], self.t["warn"])

    def start(self):
        setColor(self["status"], self.t["warn"])
        self.feed(u"\x1b[1;36m> Starting...\x1b[0m\n\n")
        self.render()
        self.begin(0)

    def begin(self, i):
        """Starts item number i (0-based). The items of a multi-install run one after another in this same window."""
        self.idx = i
        self.item = self.runItems[i]
        self.holder = {"rc": None, "proc": None, "error": None}
        self.q.clear()
        self.gotOutput = False
        self.itemDone = False
        cmd = self.item.get("cmd") or ""
        if cmd:
            self.cmds.append(cmd)
        self["title"].setText(self.titleFor(i))
        self.showCounter()
        if self.batch:
            self.feed(u"\x1b[1;35m[%d/%d]  %s\x1b[0m\n" % (i + 1, self.total, self.item.get("name", "")))
            self.render()
        if self.before is None and self.kind == "install" and self.item.get("cat"):
            self.before = snapshot_system()             # لقطة قبل التثبيت (لمعرفة ما ثُبّت فعلاً)
        dlog("run '%s' | pty available: %s" % (self.item.get("name", ""), HAVE_PTY))
        if HAVE_PTY:
            self.mode = "pty"
            try:
                threading.Thread(target=run_in_pty, daemon=True,
                                 args=(cmd, self.holder, self.q)).start()
                self.pollTimer.start(100, False)
                return
            except Exception as e:
                dlog("thread start failed: %s" % e)
        self.startConsole()

    def startConsole(self):
        """Fallback: eConsoleAppContainer (stdout + stderr merged)."""
        self.mode = "console"
        dlog("using console mode")
        self.container = eConsoleAppContainer()
        self._conns = []
        for sig, cb in (("appClosed", self.itemFinished), ("dataAvail", self.onData), ("stderrAvail", self.onData)):
            try:
                sig_obj = getattr(self.container, sig)
            except AttributeError:
                continue
            try:
                sig_obj.append(cb)
            except AttributeError:
                self._conns.append(sig_obj.connect(cb))
        self.container.execute("exec 2>&1; " + self.item["cmd"])

    def onData(self, data):
        if self.closed:
            return
        if isinstance(data, bytes):
            data = data.decode("utf-8", "ignore")
        self.gotOutput = True
        self.feed(data)
        self.render()

    def poll(self):
        """Main-thread timer: moves text produced by the worker thread to the screen."""
        if self.closed or self.done:
            return
        while self.q:
            self.feed(self.q.popleft())
            self.gotOutput = True
        self.ticks += 1
        if self.dirty and self.ticks % 2 == 0:              # لا نعيد الرسم أكثر من 5 مرات في الثانية
            self.render()
        rc = self.holder["rc"]
        if rc is not None and not self.q:
            self.pollTimer.stop()
            if self.holder.get("error") and not self.gotOutput:
                dlog("pty failed, falling back to console")
                self.startConsole()
            else:
                self.itemFinished(rc)

    def verify(self, it, rc):
        """Compares the box before / after the item ran. Returns (good, note, ANSI color of the note)."""
        ok = (rc == 0)
        if self.kind == "install" and self.before is not None and it.get("cat"):
            after = snapshot_system()
            kind, dirs, pkgs = record_install(it, self.before, after, rc)
            self.before = after
            if kind == "new":
                found = ([os.path.basename(d) for d in dirs]
                         or [p for p in pkgs if p.startswith(PLUGIN_PKG_PREFIX)] or pkgs)
                return True, u"Detected: %s" % ", ".join(found[:3]), "1;32"
            if kind == "soft":
                return ok, u"Already on the box - nothing new was added", "1;33"
            if ok:
                return True, u"No new plugin folder / package detected (not marked as installed)", "1;33"
            return False, None, ""
        if self.kind == "uninstall":
            if finish_uninstall(it, snapshot_system()):
                return True, u"Removed", "1;32"
            return False, u"Could not remove everything (another package may need it)", "1;31"
        return ok, None, ""

    def itemFinished(self, retval):
        if self.itemDone or self.closed:
            return
        self.itemDone = True
        good, note, color = (retval == 0), None, "1;33"
        try:
            good, note, color = self.verify(self.item, retval)
        except Exception as e:
            dlog_error("verify: %s\n%s" % (e, traceback.format_exc()))
        self.lastRc, self.lastGood = retval, good
        if good:
            self.nGood += 1
            self.success = True
        else:
            self.nFail += 1
        dlog("finished rc=%s good=%s mode=%s output=%s" % (retval, good, self.mode, self.gotOutput))
        self.feed(u"\n\x1b[%sm--- finished (exit code %s) ---\x1b[0m\n" % ("1;32" if good else "1;31", retval))
        if note:
            self.feed(u"\x1b[%sm%s\x1b[0m\n" % (color, note))
        self.follow = True
        self.render()
        if self.idx + 1 < self.total and not self.cancelled:
            self.begin(self.idx + 1)                    # التالي في نفس النافذة
        else:
            self.allFinished()

    def allFinished(self):
        self.done = True
        self.pollTimer.stop()
        if self.batch:
            skipped = self.total - self.idx - 1
            self.feed(u"\n\x1b[1;36m=== Finished: %d done, %d failed%s ===\x1b[0m\n" % (
                self.nGood, self.nFail, (u", %d skipped" % skipped) if skipped > 0 else u""))
        self.follow = True
        self.render()
        self.wake()
        self["key_red"].setText(u"Close")
        if self.batch:
            text = u"Finished    |    Done %d / %d    |    Failed %d" % (self.nGood, self.total, self.nFail)
        elif self.kind == "uninstall":
            text = u"تمت الإزالة | Removed" if self.lastGood else u"تعذّرت الإزالة | Removal failed"
        elif self.lastGood:
            text = (u"تم بنجاح | Finished successfully" if self.lastRc == 0
                    else u"تم التثبيت - رمز الخروج %s | Installed (exit code %s)" % (self.lastRc, self.lastRc))
        else:
            text = u"انتهى برمز خطأ %s | Finished with code %s" % (self.lastRc, self.lastRc)
        self["status"].setText(text)
        setColor(self["status"], self.t["ok"] if (self.success and not self.nFail)
                 else (self.t["warn"] if self.success else self.t["bad"]))
        if self.success:
            self["key_green"].setText(u"Restart GUI")
            self.askRestart()
        else:
            self["key_green"].setText(u"")

    # ------------------------------ الأزرار ---------------------------------
    def wake(self):
        """If the window is hidden (Hide button) show it again. Returns True if it was hidden."""
        if self.hidden:
            self.hidden = False
            try:
                self.show()
            except Exception:
                pass
            return True
        return False

    def killProcess(self):
        proc = self.holder.get("proc")
        if proc is not None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
        elif self.container is not None:
            try:
                self.container.kill()
            except Exception:
                pass

    def onRed(self):                    # Cancel / Close
        if self.wake():
            return
        if not self.done:
            self.cancelled = True               # يوقف الأمر الحالي وما تبقى من القائمة
            self.killProcess()
            self.pollTimer.stop()
            self.itemFinished(-1)
        else:
            self.close()

    def onGreen(self):                  # Hide  (بعد الانتهاء: Restart GUI)
        if self.wake():
            return
        if not self.done:
            self.hidden = True
            self.hide()                 # أي زر يعيد إظهار النافذة
        elif self.success:
            self.askRestart()

    def onOk(self):
        if self.wake():
            return
        if self.done and self.success:
            self.askRestart()

    def scrollUp(self):
        if not self.wake():
            self.moveWin(-1)

    def scrollDown(self):
        if not self.wake():
            self.moveWin(1)

    def pageUp(self):
        if not self.wake():
            self.moveWin(-(self.visRows() - 1))

    def pageDown(self):
        if not self.wake():
            self.moveWin(self.visRows() - 1)

    def askRestart(self):
        text = u"إعادة تشغيل الواجهة الآن؟\nRestart GUI now?"
        try:
            self.session.openWithCallback(self.restartAnswer, MessageBox, text, MessageBox.TYPE_YESNO, default=False)
        except TypeError:
            self.session.openWithCallback(self.restartAnswer, MessageBox, text, MessageBox.TYPE_YESNO)

    def restartAnswer(self, answer):
        if answer:
            self.session.open(TryQuitMainloop, 3)

    def cleanup(self):
        self.closed = True
        try:
            self.pollTimer.stop()
            del self.pollTimer.callback[:]
        except Exception:
            pass
        self.releaseKeys()
        if not self.done:
            self.killProcess()
        if self.container is not None:
            for sig in ("appClosed", "dataAvail", "stderrAvail"):
                try:
                    del getattr(self.container, sig)[:]
                except Exception:
                    pass


def run_items(session, items, verb=VERB_INSTALL, callback=None, kind="install"):
    """Runs one or more items (one after another) inside the terminal window (RunScreen)."""
    session.openWithCallback(callback if callback else (lambda *a: None), RunScreen, items, verb, kind)


def run_item(session, item, verb=VERB_INSTALL, callback=None, kind="install"):
    run_items(session, [item], verb, callback, kind)


# --------------------------------- شاشة البداية (Splash) -----------------------
# تظهر مرة واحدة عند فتح البانل فقط (لا تظهر عند إعادة فتحها بعد تغيير الإعدادات).
# OK = تخطي والدخول للبانل ، EXIT = إلغاء فتح البانل. يمكن إيقافها من الإعدادات (Splash).
SPLASH_MS = 1700
SPLASH_TICK = 40
SPLASH_MAX_MS = 6000                    # أقصى انتظار لنتيجة فحص التحديث


def splash_skin():
    c = tc()
    bar_w = 600
    parts = [
        '<screen name="MajorPanelSplash" position="0,0" size="%d,%d" flags="wfNoBorder" backgroundColor="%s">' % (_W, _H, c["bg"]),
        pixw("sp_logo", (780, 150, 360, 360), z=3),
        pixw("sp_name", (700, 560, 520, 84), z=3),
        wid("sp_text", (460, 560, 1000, 84), font=56, fg=c["ohi"], bg=c["bg"], halign="center", valign="center", z=3),
        wid("sp_by", (460, 655, 1000, 50), font=30, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
        wid("sp_ver", (460, 702, 1000, 48), font=34, fg=ring_hex(T()), bg=c["bg"], halign="center", valign="center"),
        box((960 - bar_w // 2, 780, bar_w, 8), c["line"], 4, z=2),
        '<widget name="sp_bar" %s backgroundColor="%s" cornerRadius="%d" zPosition="3"/>' % (
            rect(960 - bar_w // 2, 780, 10, 8), c["acc"], s(4)),
        wid("sp_hint", (460, 820, 1000, 40), font=22, fg=c["omuted"], bg=c["bg"], halign="center", valign="center"),
        '</screen>',
    ]
    return "\n".join(parts)


class SplashScreen(Screen):
    def __init__(self, session):
        self.t = T()
        self.skin = splash_skin()
        Screen.__init__(self, session)
        self["sp_logo"] = Pixmap()
        self["sp_name"] = Pixmap()
        self["sp_text"] = Label("")
        self["sp_by"] = Label(u"By John Kamel")
        self["sp_ver"] = Label(u"V" + PLUGIN_VERSION)
        self["sp_bar"] = Label("")
        self["sp_hint"] = Label(u"Checking for updates ...     (OK : skip   EXIT : cancel)" if _state.get("autoupdate", True)
                                else u"OK : skip     EXIT : cancel")
        self["actions"] = ActionMap(["OkCancelActions"], {"ok": self.skip, "cancel": self.abort}, -1)
        self.elapsed = 0
        self.finished = False
        self.do_check = bool(_state.get("autoupdate", True))
        self.check = {"done": not self.do_check, "ver": None, "error": None}
        self.timer = eTimer()
        try:
            self.timer.callback.append(self.tick)
        except AttributeError:
            self._conn = self.timer.timeout.connect(self.tick)
        self.onLayoutFinish.append(self.start)
        self.onClose.append(self.cleanup)

    def start(self):
        try:
            logo = pix("splash") or pix("logo")
            if logo and self["sp_logo"].instance:
                self["sp_logo"].instance.setPixmap(logo)
                self["sp_logo"].instance.show()
            name = pix("f00")                       # الاسم المتدرج (للثيمات الحديثة)
            if name and self["sp_name"].instance:
                self["sp_name"].instance.setPixmap(name)
                self["sp_name"].instance.show()
            else:
                self["sp_text"].setText(TITLE)
        except Exception as e:
            dlog_error("splash start: %s" % e)
        if self.do_check:
            try:
                import threading
                threading.Thread(target=fetch_remote_version, args=(self.check,), daemon=True).start()
            except Exception as e:
                dlog_error("update check: %s" % e)
                self.check["done"] = True
        self.timer.start(SPLASH_TICK, False)

    def decide(self):
        ver = self.check.get("ver")
        if ver and not same_version(ver, PLUGIN_VERSION):
            return ("update", ver)
        return "go"

    def tick(self):
        if self.finished:
            return
        self.elapsed += SPLASH_TICK
        frac = min(1.0, self.elapsed / float(SPLASH_MS))
        try:
            w = max(10, int(s(600) * frac))
            self["sp_bar"].instance.resize(eSize(w, s(8)))
        except Exception:
            pass
        if frac >= 1.0 and (self.check["done"] or self.elapsed >= SPLASH_MAX_MS):
            self.finish(self.decide())

    def finish(self, result):
        if self.finished:
            return
        self.finished = True
        self.timer.stop()
        self.close(result)

    def skip(self):
        self.finish("go")

    def abort(self):
        self.finish("cancel")

    def cleanup(self):
        self.finished = True
        try:
            self.timer.stop()
            del self.timer.callback[:]
        except Exception:
            pass
        release_actions(self["actions"])


# --------------------------------- التسجيل -----------------------------------
_relaunch = {}


def _launch_after_panel_close(session):
    _relaunch.clear()
    launch(session)


def onPanelClosed(session, result=None):
    global _panel_open
    if result == "reopen":
        # نترك للواجهة لحظة لتحرير الشاشة القديمة قبل بناء الجديدة (يخفف ذروة الذاكرة)
        timing("reopen: old panel closed", reset=True)
        _reopen["keep"] = True                  # نحتفظ بجرد الإضافات المثبتة: لا حاجة لإعادة مسح النظام
        gc.collect()
        tm = eTimer()
        try:
            tm.callback.append(lambda: _launch_after_panel_close(session))
        except AttributeError:
            _relaunch["conn"] = tm.timeout.connect(lambda: _launch_after_panel_close(session))
        _relaunch["timer"] = tm
        tm.start(120, True)
    else:
        _panel_open = False
        _show_pending_notifications()
        cleanup_assets()                    # لا يبقى أي شيء في /tmp عند الخروج
        reset_ui()                          # الفلتر والتحديد وشارات NEW تنتهي مع إغلاق البانل


def open_panel(session):
    global _panel_open
    cls = GridPanel if _state.get("view") == "grid" else ListPanel
    try:
        session.openWithCallback(lambda result=None: onPanelClosed(session, result), cls)
    except Exception:
        dlog_error("%s failed:\n%s" % (cls.__name__, traceback.format_exc()))
        if cls is GridPanel:                # لا نترك المستخدم بدون بانل: نرجع لوضع List
            _state["view"] = "list"
            save_settings(_state["theme"], _state["anim"], _state["mainmenu"], _state["splash"], "list",
                          _state["autoupdate"], _state["notifications"])
            prep_assets(_state["theme"], _state["anim"], False, "list")
            open_panel(session)
            return
        try:
            _panel_open = False
            _show_pending_notifications()
            cleanup_assets()
            session.open(MessageBox, u"تعذّر تشغيل Major Panel - راجع /tmp/majorpanel_error.log\nMajor Panel could not start.",
                         MessageBox.TYPE_ERROR, timeout=10)
        except Exception as e:
            dlog_error("message box failed: %s" % e)


def askUpdate(session, new_version):
    text = (u"يوجد إصدار جديد من Major Enigma Panel\n"
            u"الإصدار الحالي: V%s     |     الإصدار الجديد: V%s\n\n"
            u"هل تريد التحديث الآن؟\n"
            u"A new version is available. Update now?") % (PLUGIN_VERSION, new_version)

    def answer(yes):
        if yes:
            run_item(session, update_item(), VERB_UPDATE, lambda *a: open_panel(session))
        else:
            open_panel(session)                                 # الرفض: ندخل البانل مباشرة
    try:
        session.openWithCallback(answer, MessageBox, text, MessageBox.TYPE_YESNO, default=True)
    except TypeError:
        session.openWithCallback(answer, MessageBox, text, MessageBox.TYPE_YESNO)


def splashDone(session, result=None):
    global _panel_open
    if result == "cancel":
        _panel_open = False
        _show_pending_notifications()
        cleanup_assets()
    elif isinstance(result, tuple) and result and result[0] == "update":
        askUpdate(session, result[1])
    else:
        open_panel(session)


def launch(session, splash=False):
    global _panel_open
    _panel_open = True
    load_settings()
    show = bool(splash and _state["splash"])
    prep_assets(_state["theme"], _state["anim"], show, _state["view"])
    timing("assets ready")
    if show:
        try:
            session.openWithCallback(lambda result=None: splashDone(session, result), SplashScreen)
            return
        except Exception:
            dlog_error("splash failed:\n%s" % traceback.format_exc())
    open_panel(session)


def main(session, **kwargs):
    launch(session, splash=True)


def menuHook(menuid, **kwargs):
    """Adds Major Enigma Panel to the main Menu of the image (can be switched off in the panel Settings)."""
    if menuid == "mainmenu" and menu_enabled():
        return [(TITLE, main, "major_enigma_panel", 1)]
    return []


def Plugins(**kwargs):
    icon = "plugin.png" if os.path.isfile(os.path.join(PLUGIN_DIR, "plugin.png")) else None
    kw = {"icon": icon} if icon else {}
    return [
        PluginDescriptor(where=PluginDescriptor.WHERE_SESSIONSTART, fnc=notification_autostart),
        PluginDescriptor(name=TITLE, description="Modern Linux commands panel",
                         where=PluginDescriptor.WHERE_PLUGINMENU, fnc=main, **kw),
        PluginDescriptor(name=TITLE, description="Modern Linux commands panel",
                         where=PluginDescriptor.WHERE_EXTENSIONSMENU, fnc=main),
        PluginDescriptor(name=TITLE, description="Modern Linux commands panel",
                         where=PluginDescriptor.WHERE_MENU, fnc=menuHook),
    ]
