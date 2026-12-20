"""Tetris in pygame: hold, two-piece next preview, menu and rebindable keys.

Default controls (all rebindable under Settings):
    Left / Right       - move (hold to repeat)
    Down               - soft drop (hold)
    Enter              - hard drop
    Up                 - rotate clockwise (no second key by default)
    Z                  - rotate counter-clockwise
    Right Shift        - hold / swap piece
    P                  - pause / resume
    Right Ctrl         - boss key: pauses, shows a fake code editor, then minimizes
                         the window (if the editor is already up, it only
                         minimizes). Each key press "types" more code; holding
                         a key does not repeat
    Right Alt          - hackertype toggle: shows or hides the fake editor
                         without minimizing (the only key that goes back to
                         the game)
    ` (backtick)       - inside the fake editor: switch between hackertype (each
                         key types one generated character) and real typing
                         (an actual editor: auto-indent, auto-closing brackets,
                         arrows, undo, copy/paste, word completion)

Play > 2 Player > PvP: two people on one keyboard, side-by-side boards, the same
piece sequence for both. Clearing 2 / 3 / 4 lines sends 1 / 2 / 4 garbage rows to
the other player (your own clears cancel incoming rows first); the last player
standing wins. Default keys (rebind under Settings > 2 Player Controls):
    Player 1           - A / D move, S soft drop, W / Q rotate, Space hard drop, E hold
    Player 2           - Left / Right move, Down soft drop, Up / "/" rotate,
                         Enter hard drop, Right Shift hold
Pause, the boss key and the hackertype key are shared. Pausing shows the stats
overview with Resume / Restart / Settings / Menu, like single player.
Play > 2 Player > PvE: you play a computer opponent (Easy / Medium / Hard) with
your normal single player keys.
Play > 2 Player > PvP > Online - LAN: one player hosts, the other joins by IP and
port (plain TCP, nothing to install). Each computer runs its own board and sends
the other garbage rows and board snapshots; both get the same pieces from the
host's seed. Your name and port are saved in .tetris_keybinds.json. An online
match
can be paused, within limits: you hold up to 3 pauses and earn one more for every
minute played; a pause lasts at most 3 minutes and ends with a 3 second countdown.
Esc twice (or the Forfeit button) gives up.
Every 2 player mode (PvP local, PvP online, PvE) starts with a "Get ready" screen that
shows your keys on a keyboard; each person presses their hard drop key (or clicks
Ready), then a 3 second countdown starts. The Pause button (or the pause key) pauses
any 2 player match.
Test menus (hidden): press Backspace 5 times during any game to swap who plays -
a person or a CPU level - for each board, at any time (solo, PvP, PvE and your
own board online). Backspace 5 times on Settings opens a solo CPU game; on the
2 Player / PvP / PvE pages it opens a two-CPU match. Test games aren't saved.
Finished matches are saved to the history (Menu > History opens their stats).

Your keybinds and settings are saved to .tetris_keybinds.json next to the script
(the leading dot hides it on macOS and Linux; older tetris_keybinds.json and tetris_history.json files are moved or merged in
automatically).
The high score and your past games are saved to .tetris_history.json (Settings
chooses how many past games to keep, 5 by default; Menu > History lists them).
Pieces come from the operating system's entropy source (os.urandom), the closest
thing to true random that Python can reach, so there is no 7-bag: droughts and
streaks of the same piece can happen.
Losing focus (clicking another window) always shows the fake editor (it never
minimizes) and pauses a running solo or local game; an online match keeps going
behind it. In the fake editor each key press types one more character at the
cursor; click to move the cursor, Backspace / Delete remove text (hold to repeat,
Ctrl for whole words, a highlighted block goes at once).
The fake editor is a VS Code lookalike: menus, Explorer (click a file to open it
in a tab), tabs (Ctrl+N new, Ctrl+W close, Ctrl+Tab next, Ctrl+S save, Ctrl+B
sidebar, middle-click or x closes, double-click the empty tab bar for a new file),
breadcrumbs, minimap and a status bar.
The window can be resized or maximized: the game scales to fit, and the fake editor
uses the whole window (a bigger window shows more code, a wider Explorer and minimap,
and a terminal panel; Ctrl+J toggles the panel). Arrow keys move the cursor in the
fake editor instead of typing.

Fixed keys:
    Esc                - back to the menu (from the game) / go back (settings)
    R or Enter         - restart (after game over)
    Stats overview     - shown automatically whenever the game is paused (or
                         the window is hidden) and when a game ends: score over
                         time, points + lines cleared per 15 s, tallest block over time, pieces, pace.
                         P / Resume continues, R restarts, Esc goes to the menu.
                         After game over, Board shows the final stack; O there
                         opens the overview again
    Menu navigation    - Up/Down (or W/S) and Enter

Mouse:
    Menus              - hover to select, click to choose
    Settings page      - click a key box to rebind, right-click to clear it,
                         click < > to change how many past games are kept,
                         click Reset Keybinds / Back
    History page       - wheel or Up/Down to scroll, click Back
    Pause / game over  - click the buttons on the overview (or use
                         Up/Down or W/S and Enter, like the main menu)
    Fake editor        - drag to highlight code, double-click a word,
                         triple-click a line, wheel to scroll, Ctrl+A for all

Run:
    pip install pygame
    python tetrisnew.py
"""

import json
import math
import random
import re
import socket
import sys
import threading
import time
from bisect import bisect_right
from collections import deque
from datetime import datetime
from pathlib import Path

import pygame

# --- Config ---------------------------------------------------------------
CELL = 30
COLS, ROWS = 10, 20
SIDE_W = 170
BOARD_W, BOARD_H = COLS * CELL, ROWS * CELL
WIDTH, HEIGHT = SIDE_W * 2 + BOARD_W, BOARD_H
BOARD_X = SIDE_W

NEXT_COUNT = 2         # how many upcoming pieces to show
LOCK_DELAY = 0.5       # seconds a grounded piece waits before locking
MAX_LOCK_RESETS = 15   # moves/rotations allowed to stall the lock
DAS = 0.17             # delay before left/right auto-repeat
ARR = 0.05             # auto-repeat interval
SOFT_INTERVAL = 0.04   # soft drop speed
LINES_PER_LEVEL = 10
TOAST_TIME = 4.0       # seconds a popup stays on screen
BOSS_TITLE = "main.py - Visual Studio Code"   # window title while hidden

KEYBINDS_FILE = Path(__file__).with_name(".tetris_keybinds.json")
# Past games and the high score live here.
MINIMIZE_DELAY_MS = 150   # let the decoy editor be drawn before the window minimizes
HISTORY_FILE = Path(__file__).with_name(".tetris_history.json")

DEFAULT_HISTORY_SIZE = 5          # past games kept (Settings changes it)
HISTORY_SIZE_RANGE = (1, 50)
# Older versions kept the high score in the keybinds file, and before that in
# its own file; either is moved into the history file on load.
LEGACY_HIGHSCORE_FILE = Path(__file__).with_name("tetris_highscore.json")

BG = (18, 20, 26)
GRID_A = (24, 27, 35)
GRID_B = (28, 31, 40)
PANEL_BG = (12, 13, 18)
TEXT = (230, 232, 240)
DIM = (140, 145, 160)
ACCENT = (120, 230, 140)
WARN = (240, 190, 70)
DANGER = (240, 80, 90)

COLORS = {
    "I": (80, 220, 230),
    "O": (240, 220, 80),
    "T": (180, 100, 220),
    "S": (100, 210, 110),
    "Z": (240, 80, 90),
    "J": (80, 120, 235),
    "L": (240, 160, 70),
}

# Each shape is drawn in its rotation box; rotation pivots around that box.
SHAPES = {
    "I": ["....",
          "XXXX",
          "....",
          "...."],
    "O": ["XX",
          "XX"],
    "T": [".X.",
          "XXX",
          "..."],
    "S": [".XX",
          "XX.",
          "..."],
    "Z": ["XX.",
          ".XX",
          "..."],
    "J": ["X..",
          "XXX",
          "..."],
    "L": ["..X",
          "XXX",
          "..."],
}

# Simple wall kicks: try the rotation in place, then nudge around.
KICKS = [(0, 0), (-1, 0), (1, 0), (0, -1), (-2, 0), (2, 0)]

LINE_SCORES = {1: 100, 2: 300, 3: 500, 4: 800}

# Every scoring event is tagged with where the points came from.
CLEAR_KINDS = {1: "single", 2: "double", 3: "triple", 4: "tetris"}
CLEAR_LINES = {kind: lines for lines, kind in CLEAR_KINDS.items()}

# Stacking order (bottom to top) and colours of the points-per-15s chart. The
# clear types run light to dark as they get bigger.
STACK_KINDS = ("drop",) + tuple(CLEAR_KINDS.values())
STACK_LABELS = {"drop": "Drops", "single": "Single", "double": "Double",
                "triple": "Triple", "tetris": "Tetris"}
STACK_COLORS = {
    "drop": (90, 150, 230),
    "single": (255, 224, 130),
    "double": (255, 176, 70),
    "triple": (240, 90, 60),
    "tetris": (190, 50, 160),
}


def make_piece_rng():
    """The closest thing to true random Python has: the operating system's
    entropy source (os.urandom, seeded from hardware noise). Falls back to the
    ordinary generator only if the OS offers none."""
    try:
        rng = random.SystemRandom()
        rng.random()
        return rng
    except NotImplementedError:
        return random.Random()


PIECE_RNG = make_piece_rng()
PIECE_KINDS = list(SHAPES)

# Rebindable actions, in the order they appear on the settings page.
ACTIONS = [
    ("left", "Move Left"),
    ("right", "Move Right"),
    ("soft", "Soft Drop"),
    ("hard", "Hard Drop"),
    ("cw", "Rotate Clockwise"),
    ("ccw", "Rotate Counter-CW"),
    ("hold", "Hold Piece"),
    ("pause", "Pause"),
    ("boss", "Boss Key"),
    ("decoy", "Hackertype Screen"),
    ("typemode", "Real Typing Toggle"),
]
ACTION_NAMES = dict(ACTIONS)

# Two slots per action: primary and secondary.
DEFAULT_BINDINGS = {
    "left": [pygame.K_LEFT, None],
    "right": [pygame.K_RIGHT, None],
    "soft": [pygame.K_DOWN, None],
    "hard": [pygame.K_RETURN, None],
    "cw": [pygame.K_UP, None],
    "ccw": [pygame.K_z, None],
    "hold": [pygame.K_RSHIFT, None],
    "pause": [pygame.K_p, None],
    "boss": [pygame.K_RCTRL, None],
    "decoy": [pygame.K_RALT, None],
    "typemode": [pygame.K_BACKQUOTE, None],
}

ENTER_KEYS = (pygame.K_RETURN, pygame.K_KP_ENTER)

# --- 2 player (PvP) ---------------------------------------------------------
# Each player has their own rebindable keys ("p1_left" ... "p2_hold"); pause,
# the boss key and the hackertype key are shared.
VS_ACTIONS = [
    ("left", "Move Left"),
    ("right", "Move Right"),
    ("soft", "Soft Drop"),
    ("hard", "Hard Drop"),
    ("cw", "Rotate Clockwise"),
    ("ccw", "Rotate Counter-CW"),
    ("hold", "Hold Piece"),
]
SHARED_ACTIONS = ("pause", "boss", "decoy")
DEFAULT_VS_BINDINGS = {
    "p1_left": [pygame.K_a, None], "p1_right": [pygame.K_d, None],
    "p1_soft": [pygame.K_s, None], "p1_hard": [pygame.K_SPACE, None],
    "p1_cw": [pygame.K_w, None], "p1_ccw": [pygame.K_q, None],
    "p1_hold": [pygame.K_e, None],
    "p2_left": [pygame.K_LEFT, None], "p2_right": [pygame.K_RIGHT, None],
    "p2_soft": [pygame.K_DOWN, None], "p2_hard": [pygame.K_RETURN, None],
    "p2_cw": [pygame.K_UP, None], "p2_ccw": [pygame.K_SLASH, None],
    "p2_hold": [pygame.K_RSHIFT, None],
}
DEFAULT_BINDINGS.update(DEFAULT_VS_BINDINGS)
for _n in (1, 2):
    for _a, _name in VS_ACTIONS:
        ACTION_NAMES[f"p{_n}_{_a}"] = f"P{_n} {_name}"

VERSION = "1.3.0"        # shown in the corner of every screen
ATTACK = {1: 0, 2: 1, 3: 2, 4: 4}   # garbage rows sent for clearing 1-4 lines
GARBAGE_CAP = 8          # most garbage rows that land after one piece

# Match rules for every 2 player mode (editable under Play > 2 Player > Match rules; in
# an online match the host's rules apply to both players).
RULE_DEFAULTS = {"a1": ATTACK[1], "a2": ATTACK[2], "a3": ATTACK[3], "a4": ATTACK[4],
                 "cap": GARBAGE_CAP, "cancel": True, "messy": False}
RULE_LIMITS = {"a1": (0, 10), "a2": (0, 10), "a3": (0, 10), "a4": (0, 10), "cap": (1, 20)}


def clean_rules(raw):
    """A full, valid rules dict from anything (missing or bad fields -> defaults)."""
    raw = raw if isinstance(raw, dict) else {}
    out = {}
    for key, default in RULE_DEFAULTS.items():
        v = raw.get(key, default)
        if isinstance(default, bool):
            out[key] = v if isinstance(v, bool) else default
        else:
            lo, hi = RULE_LIMITS[key]
            out[key] = v if isinstance(v, int) and not isinstance(v, bool) and lo <= v <= hi else default
    return out


def rules_summary(rules):
    return (f"Garbage sent: 1 line {rules['a1']}, 2 lines {rules['a2']}, 3 lines {rules['a3']}, "
            f"4 lines {rules['a4']}  |  max {rules['cap']} per piece  |  "
            f"cancel {'on' if rules['cancel'] else 'off'}  |  "
            f"{'messy' if rules['messy'] else 'one-hole'} garbage")
GARBAGE_COLOR = (112, 116, 130)
VS_COLORS = ((90, 150, 230), (240, 130, 90))   # player 1 blue, player 2 orange
VS_START_DELAY = 3.0     # seconds of 3-2-1 before a match starts
VS_INPUT_LOCK = 1.0      # seconds a finished match ignores the keyboard (no accidental rematch)
VS_SPEEDUP = 40.0        # gravity speeds up every this many seconds
VS_SAMPLES = 60          # points per saved curve
VS_RESULTS = {1: "p1 won", 2: "p2 won", 0: "draw"}
VS_NUMBER_FIELDS = ("score", "lines", "pieces", "holds", "sent", "received",
                    "blocked", "best_clear", "level", "peak")
# window layout for two boards: [hold | meter | board | next]  [next | board | meter | hold]
VS_PANEL_W, VS_METER_W = 84, 10
VS_SLOTS = (dict(hold=16, meter=106, board=122, next=432),
            dict(next=540, board=634, meter=940, hold=956))
VS_W = 1056


def shape_cells(kind):
    rows = SHAPES[kind]
    cells = [(x, y) for y, row in enumerate(rows)
             for x, ch in enumerate(row) if ch == "X"]
    return cells, len(rows)


def key_label(key):
    if key is None:
        return "-"
    name = pygame.key.name(key) or "?"
    return name.upper() if len(name) == 1 else name.title()


def fit_text(font, text, max_w):
    """Trim text with an ellipsis until it fits in max_w pixels."""
    while font.size(text)[0] > max_w and len(text) > 4:
        text = text[:-4].rstrip() + "..."
    return text


def read_json(path):
    """A JSON file as a dict ({} if missing, unreadable or not an object)."""
    try:
        data = json.loads(path.read_text())
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def write_json(path, data):
    """Write through a temporary file so a crash can't leave half a file."""
    tmp = path.with_name(path.name + ".tmp")
    try:
        tmp.write_text(json.dumps(data, indent=2))
        tmp.replace(path)
    except OSError:
        pass


def read_config():
    """The whole .tetris_keybinds.json as a dict ({} if missing or unreadable)."""
    return read_json(KEYBINDS_FILE)


def update_config(remove=(), **changes):
    """Read-modify-write, so saving one part never wipes the others. Layout:
        {"keybinds": {action: [primary, secondary]},
         "settings": {"history_size": 5}}
    Keys named in `remove` are dropped.
    """
    data = read_config()
    if "keybinds" not in data:
        # older layout: action names sat at the top level; move them under
        # "keybinds" the next time the file is written
        legacy = {a: v for a, v in data.items() if a in DEFAULT_BINDINGS}
        data = {k: v for k, v in data.items() if k not in DEFAULT_BINDINGS}
        if legacy:
            data["keybinds"] = legacy
    for key in remove:
        data.pop(key, None)
    data.update(changes)
    write_json(KEYBINDS_FILE, data)


def valid_score(value):
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def score_or_zero(value):
    return value if valid_score(value) else 0


def load_history_size():
    """How many past games to keep: Settings value, clamped to the allowed range."""
    settings = read_config().get("settings")
    value = settings.get("history_size") if isinstance(settings, dict) else None
    if isinstance(value, int) and not isinstance(value, bool):
        return max(HISTORY_SIZE_RANGE[0], min(HISTORY_SIZE_RANGE[1], value))
    return DEFAULT_HISTORY_SIZE


def save_history_size(value):
    settings = read_config().get("settings")
    settings = dict(settings) if isinstance(settings, dict) else {}
    settings["history_size"] = value
    update_config(settings=settings)


def load_net_settings():
    """Name, port and last host IP for online play (Settings > "net")."""
    settings = read_config().get("settings")
    net = settings.get("net") if isinstance(settings, dict) else None
    net = net if isinstance(net, dict) else {}
    port = net.get("port")
    return {"name": clean_net_name(net.get("name", "Player")) if net.get("name") else "Player",
            "port": port if isinstance(port, int) and not isinstance(port, bool)
            and 1024 <= port <= 65535 else 5555,
            "ip": net["ip"][:45] if isinstance(net.get("ip"), str) else ""}


def load_rules():
    settings = read_config().get("settings")
    return clean_rules(settings.get("rules") if isinstance(settings, dict) else None)


def save_rules(rules):
    settings = read_config().get("settings")
    settings = dict(settings) if isinstance(settings, dict) else {}
    settings["rules"] = clean_rules(rules)
    update_config(settings=settings)


def save_net_settings(net):
    settings = read_config().get("settings")
    settings = dict(settings) if isinstance(settings, dict) else {}
    settings["net"] = net
    update_config(settings=settings)


# --- Past games and the high score (.tetris_history.json) ---------------------
#   {"high_score": 4200, "games": [{newest game}, {older game}, ...]}
GAME_NUMBER_FIELDS = ("score", "lines", "level", "seconds", "pieces", "peak")
GAME_RESULTS = ("topped out", "quit", "p1 won", "p2 won", "draw")


def read_history():
    return read_json(HISTORY_FILE)


def update_history(**changes):
    data = read_history()
    data.update(changes)
    write_json(HISTORY_FILE, data)


def merge_dicts(base, extra):
    """extra's values win; dict values (keybinds, settings) are merged one level down."""
    out = dict(base)
    for key, value in extra.items():
        if isinstance(value, dict) and isinstance(out.get(key), dict):
            out[key] = {**out[key], **value}
        else:
            out[key] = value
    return out


def migrate_legacy_file(new_file, merge):
    """Bring a pre-dot save file (tetris_x.json) into its dotted successor.
    Only the old one: renamed. Both: merged, then the old one is removed."""
    old_file = new_file.with_name(new_file.name[1:])
    try:
        if not old_file.is_file():
            return
        if not new_file.exists():
            old_file.replace(new_file)
            return
        old, new = read_json(old_file), read_json(new_file)
        if not old:                      # unreadable or empty: nothing to carry over
            return
        write_json(new_file, merge(old, new, old_file.stat().st_mtime > new_file.stat().st_mtime))
        old_file.unlink()
    except OSError:
        pass


def merge_keybind_files(old, new, old_is_newer):
    # whichever file was saved last wins where both have a value
    return merge_dicts(new, old) if old_is_newer else merge_dicts(old, new)


def merge_history_files(old, new, old_is_newer):
    seen, games = set(), []
    for game in list(new.get("games", [])) + list(old.get("games", [])):
        if not isinstance(game, dict):
            continue
        key = (game.get("when"), game.get("score"), game.get("pieces"))
        if key not in seen:
            seen.add(key)
            games.append(game)
    games.sort(key=lambda g: str(g.get("when", "")), reverse=True)    # newest first
    merged = merge_dicts(old, new)
    merged["games"] = games
    best = [v for v in (old.get("high_score"), new.get("high_score")) if valid_score(v)]
    merged["high_score"] = max(best) if best else 0
    return merged


migrate_legacy_file(KEYBINDS_FILE, merge_keybind_files)
migrate_legacy_file(HISTORY_FILE, merge_history_files)


def clean_game(entry):
    """One history entry with every field the right type, or None."""
    if not isinstance(entry, dict):
        return None
    game = {"when": entry["when"] if isinstance(entry.get("when"), str) else ""}
    for field in GAME_NUMBER_FIELDS:
        value = entry.get(field)
        ok = isinstance(value, int) and not isinstance(value, bool) and value >= 0
        game[field] = value if ok else 0
    result = entry.get("result")
    game["result"] = result if result in GAME_RESULTS else "topped out"
    for field in ("holds", "best_clear"):
        value = entry.get(field)
        ok = isinstance(value, int) and not isinstance(value, bool) and value >= 0
        game[field] = value if ok else 0
    game["time"] = (float(entry["time"]) if is_number(entry.get("time"))
                    else float(game["seconds"]))
    game["detail"] = clean_detail(entry, game)
    game["vs"] = clean_vs(entry)
    game["mode"] = game["vs"]["mode"] if game["vs"] else "solo"
    return game


def clean_vs(entry):
    """The two-player part of a history entry, or None (solo game / damaged)."""
    vs = entry.get("vs")
    if entry.get("mode") not in ("pvp", "pve") or not isinstance(vs, dict):
        return None
    ai = vs.get("ai")
    if entry["mode"] == "pve" and ai not in AI_LEVELS:
        return None
    players = vs.get("players")
    if not isinstance(players, list) or len(players) != 2:
        return None
    cleaned = []
    for p in players:
        if not isinstance(p, dict):
            return None
        one = {}
        for field in VS_NUMBER_FIELDS:
            v = p.get(field)
            one[field] = v if isinstance(v, int) and not isinstance(v, bool) and v >= 0 else 0
        cc = p.get("clear_counts")        # (missing in matches saved by older versions)
        one["clear_counts"] = ([v if isinstance(v, int) and not isinstance(v, bool) and v >= 0
                                else 0 for v in cc[:5]] + [0] * (5 - len(cc[:5]))
                               if isinstance(cc, list) else None)
        for field in ("score_curve", "height_curve"):
            c = p.get(field)
            if (not isinstance(c, list) or len(c) != VS_SAMPLES + 1
                    or not all(is_number(v) for v in c)):
                return None
            one[field] = [int(v) for v in c]
        cleaned.append(one)
    winner = vs.get("winner")
    left = vs.get("ai_left")
    names = vs.get("names")
    if not (isinstance(names, list) and len(names) == 2
            and all(isinstance(n, str) and n for n in names)):
        names = None
    return {"online": vs.get("online") is True and bool(names), "mode": entry["mode"], "names": [clean_net_name(n) for n in names] if names else None, "ai": ai if entry["mode"] == "pve" else None,
            "ai_left": left if left in AI_LEVELS and entry["mode"] == "pve" else None,
            "winner": winner if winner in (0, 1, 2) else 0,
            "duration": float(vs["duration"]) if is_number(vs.get("duration")) else 1.0,
            "players": cleaned}


def is_number(value):
    return (isinstance(value, (int, float)) and not isinstance(value, bool)
            and math.isfinite(value) and value >= 0)


def pack_events(events):
    """Squash a game's scoring events to one entry per (second, kind):
    [second, points, kind index, how many]. Soft drops alone would otherwise
    write thousands of entries. Floors the time so 15 s buckets stay exact."""
    merged = {}
    for t, points, kind in events:
        key = (int(t), STACK_KINDS.index(kind) if kind in STACK_KINDS else 0)
        slot = merged.setdefault(key, [0, 0])
        slot[0] += points
        slot[1] += 1
    return [[t, p, k, n] for (t, k), (p, n) in sorted(merged.items())]


def clean_detail(entry, game):
    """The per-game data behind the overview charts, or None if this entry
    has none (older versions) or it is damaged."""
    events, heights = entry.get("events"), entry.get("heights")
    counts, clears = entry.get("piece_counts"), entry.get("clear_counts")
    if (not isinstance(events, list) or not isinstance(heights, list)
            or not isinstance(counts, dict) or not isinstance(clears, list)):
        return None
    good_events = []
    for e in events[:20000]:
        if (isinstance(e, list) and len(e) == 4 and is_number(e[0])
                and all(isinstance(v, int) and not isinstance(v, bool) and v >= 0
                        for v in e[1:]) and e[2] < len(STACK_KINDS)):
            good_events.append((float(e[0]), e[1], STACK_KINDS[e[2]], e[3]))
    good_heights = [(float(h[0]), int(h[1]), int(h[2])) for h in heights[:20000]
                    if isinstance(h, list) and len(h) == 3
                    and all(is_number(v) for v in h)]
    if not good_heights:
        return None
    clear_counts = [c if isinstance(c, int) and not isinstance(c, bool) and c >= 0
                    else 0 for c in clears[:5]]
    clear_counts += [0] * (5 - len(clear_counts))
    piece_counts = {kind: (counts[kind] if isinstance(counts.get(kind), int)
                           and not isinstance(counts.get(kind), bool)
                           and counts[kind] >= 0 else 0) for kind in SHAPES}
    return {"events": good_events, "heights": good_heights,
            "piece_counts": piece_counts, "clear_counts": clear_counts}


def load_games(limit=None):
    """Past games, newest first."""
    raw = read_history().get("games")
    raw = raw if isinstance(raw, list) else []
    return [g for g in map(clean_game, raw) if g][:limit]


def add_game(entry, keep):
    """Put a game at the top of the history and keep only the newest `keep`."""
    raw = read_history().get("games")
    raw = raw if isinstance(raw, list) else []
    games = [g for g in raw if clean_game(g)]   # keep the saved form, drop junk
    games.insert(0, entry)
    update_history(games=games[:keep])


def load_high_score():
    """The best score, from the history file. Older versions kept it in the
    keybinds file (or in tetris_highscore.json), so a score found there is
    moved over once."""
    best = score_or_zero(read_history().get("high_score"))
    old = max(score_or_zero(read_config().get("high_score")),
              score_or_zero(read_json(LEGACY_HIGHSCORE_FILE).get("high_score")))
    if old > best:
        best = old
        update_history(high_score=best)
    stale = score_or_zero(read_config().get("high_score"))
    if "high_score" in read_config() and \
            score_or_zero(read_history().get("high_score")) >= stale:
        update_config(remove=("high_score",))  # one home for the score
    return best


def save_high_score(value):
    update_history(high_score=value)


def format_when(text):
    try:
        moment = datetime.fromisoformat(text)
    except (TypeError, ValueError):
        return str(text)[:16] or "-"
    return f"{moment:%b} {moment.day}  {moment:%H:%M}"


# --- Keybindings ------------------------------------------------------------
class Bindings:
    """Maps actions to up to two keys each, saved to a small JSON file."""

    def __init__(self):
        self.map = {a: list(k) for a, k in DEFAULT_BINDINGS.items()}
        self.load()

    def load(self):
        data = read_config()
        saved = data.get("keybinds")
        if not isinstance(saved, dict):
            saved = data  # older layout: action names at the top level
        for action in self.map:
            slots = saved.get(action)
            if isinstance(slots, list) and len(slots) == 2:
                self.map[action] = [k if isinstance(k, int) else None
                                    for k in slots]
        # no file yet, or it's unreadable: the defaults simply stay

    def save(self):
        update_config(keybinds=self.map)

    def reset(self):
        self.map = {a: list(k) for a, k in DEFAULT_BINDINGS.items()}
        self.save()

    def keys(self, action):
        return [k for k in self.map[action] if k is not None]

    @staticmethod
    def in_group(action, group):
        """Solo and 2 player keys never clash with each other; the shared ones
        (pause, boss, hackertype) count in both. group None = everything."""
        if group is None or action in SHARED_ACTIONS:
            return True
        return ("vs" if action.startswith(("p1_", "p2_")) else "solo") == group

    def reset_vs(self):
        for action, slots in DEFAULT_VS_BINDINGS.items():
            self.map[action] = list(slots)
        self.save()

    def actions_for_key(self, key, group=None):
        """Every action bound to this key (more than one if it conflicts)."""
        return [a for a, slots in self.map.items()
                if key in slots and self.in_group(a, group)]

    def is_down(self, action, pressed):
        return any(pressed[k] for k in self.keys(action))

    def conflicts(self, group="solo"):
        """Keys shared by two or more different actions: {key: {actions}}."""
        users = {}
        for action, slots in self.map.items():
            if not self.in_group(action, group):
                continue
            for k in slots:
                if k is not None:
                    users.setdefault(k, set()).add(action)
        return {k: acts for k, acts in users.items() if len(acts) > 1}


# --- Game logic -------------------------------------------------------------
class Piece:
    def __init__(self, kind):
        self.kind = kind
        self.cells, self.size = shape_cells(kind)
        self.x = (COLS - self.size) // 2
        self.y = 0

    def rotated(self, clockwise=True):
        n = self.size
        if clockwise:
            return [(n - 1 - cy, cx) for cx, cy in self.cells]
        return [(cy, n - 1 - cx) for cx, cy in self.cells]


class Game:
    rules = RULE_DEFAULTS        # a 2 player match replaces this per board

    def __init__(self):
        self.high_score = load_high_score()
        self.history_size = load_history_size()
        self.reset()

    def reset(self):
        self.board = [[None] * COLS for _ in range(ROWS)]
        self.queue = deque()
        self.fill_queue()
        self.held = None
        self.can_hold = True
        self.score = 0
        self.lines = 0
        self.level = 0
        # recorded for the post-game overview
        self.time = 0.0                    # seconds actually played (pauses excluded)
        self.events = []                   # (time, points, kind): "drop", "single" ... "tetris"
        self.pieces = 0
        self.piece_counts = {kind: 0 for kind in SHAPES}
        self.clear_counts = [0] * 5        # index = lines cleared at once
        self.best_clear = 0
        self.holds = 0
        self.peak_height = 0               # highest line any block reached (1 = floor row)
        self.height_log = [(0.0, 0, 0)]    # (time, stack height, peak so far) after each piece
        self.game_over = False
        self.new_record = False
        self.logged = False                # already written to the history file
        self.paused = False
        self.gravity_timer = 0.0
        self.piece = None
        self.spawn(self.next_kind())

    # -- piece supply -------------------------------------------------------
    def fill_queue(self):
        """Every piece is an independent, uniform draw from the OS entropy
        source: no bag, no memory of earlier pieces."""
        while len(self.queue) < NEXT_COUNT + 1:
            self.queue.append(PIECE_RNG.choice(PIECE_KINDS))

    def next_kind(self):
        kind = self.queue.popleft()
        self.fill_queue()
        return kind

    def upcoming(self):
        return list(self.queue)[:NEXT_COUNT]

    def spawn(self, kind):
        self.piece = Piece(kind)
        self.lock_timer = 0.0
        self.lock_resets = 0
        self.gravity_timer = 0.0
        if self.collides(self.piece.cells, self.piece.x, self.piece.y):
            self.end_game()

    def gain(self, points, kind):
        """Add points and remember when they were earned."""
        if points:
            self.score += points
            self.events.append((self.time, points, kind))

    test = False        # a CPU test game: never touches the high score or history

    def record_score(self):
        """Save the score if it beats the best. Returns True on a new record."""
        if self.test:
            return False
        if self.score > self.high_score:
            self.high_score = self.score
            save_high_score(self.high_score)
            return True
        return False

    def end_game(self):
        self.game_over = True
        self.new_record = self.record_score()
        self.log_game("topped out")

    def log_game(self, result):
        """Add this game to the history file, once. Games with no piece placed
        are skipped."""
        if self.logged or self.pieces == 0 or self.test:
            return
        self.logged = True
        add_game({
            "when": datetime.now().isoformat(timespec="seconds"),
            "score": self.score,
            "lines": self.lines,
            "level": self.level + 1,
            "seconds": int(self.time),
            "pieces": self.pieces,
            "peak": self.peak_height,
            "result": result,
            "time": round(self.time, 1),
            "holds": self.holds,
            "best_clear": self.best_clear,
            "piece_counts": dict(self.piece_counts),
            "clear_counts": list(self.clear_counts),
            "events": pack_events(self.events),
            "heights": [[round(t, 1), h, p] for t, h, p in self.height_log],
        }, self.history_size)

    # -- collision ----------------------------------------------------------
    def collides(self, cells, px, py):
        for cx, cy in cells:
            x, y = px + cx, py + cy
            if x < 0 or x >= COLS or y >= ROWS:
                return True
            if y >= 0 and self.board[y][x] is not None:
                return True
        return False

    def grounded(self):
        p = self.piece
        return self.collides(p.cells, p.x, p.y + 1)

    def ghost_y(self):
        p = self.piece
        y = p.y
        while not self.collides(p.cells, p.x, y + 1):
            y += 1
        return y

    # -- player actions -----------------------------------------------------
    def _after_move(self):
        """Moving or rotating while grounded buys a little more lock time."""
        if self.grounded() and self.lock_resets < MAX_LOCK_RESETS:
            self.lock_timer = 0.0
            self.lock_resets += 1

    def move(self, dx):
        if self.game_over or self.paused:
            return
        p = self.piece
        if not self.collides(p.cells, p.x + dx, p.y):
            p.x += dx
            self._after_move()

    def rotate(self, clockwise=True):
        if self.game_over or self.paused:
            return
        p = self.piece
        cells = p.rotated(clockwise)
        for kx, ky in KICKS:
            if not self.collides(cells, p.x + kx, p.y + ky):
                p.cells, p.x, p.y = cells, p.x + kx, p.y + ky
                self._after_move()
                return

    def soft_drop(self):
        if self.game_over or self.paused:
            return
        p = self.piece
        if not self.collides(p.cells, p.x, p.y + 1):
            p.y += 1
            self.gain(1, "drop")
            self.gravity_timer = 0.0

    def hard_drop(self):
        if self.game_over or self.paused:
            return
        dist = self.ghost_y() - self.piece.y
        self.piece.y += dist
        self.gain(2 * dist, "drop")
        self.lock()

    def hold(self):
        """Swap the current piece with the held one, once per piece."""
        if self.game_over or self.paused or not self.can_hold:
            return
        current = self.piece.kind
        if self.held is None:
            self.held = current
            self.spawn(self.next_kind())
        else:
            self.held, swap = current, self.held
            self.spawn(swap)
        self.can_hold = False  # reset when the next piece locks
        self.holds += 1

    # -- locking and scoring ------------------------------------------------
    def lock(self):
        p = self.piece
        for cx, cy in p.cells:
            x, y = p.x + cx, p.y + cy
            if y < 0:
                self.peak_height = ROWS  # stacked right up to the top
                self.height_log.append((self.time, ROWS, ROWS))
                self.end_game()
                return
            self.board[y][x] = COLORS[p.kind]
        self.pieces += 1
        self.piece_counts[p.kind] += 1
        # tallest block so far, measured as soon as the piece lands (before any
        # line clear removes it); line 1 is the bottom row
        top = min(y for y, row in enumerate(self.board) if any(row))
        self.peak_height = max(self.peak_height, ROWS - top)

        remaining = [row for row in self.board if any(c is None for c in row)]
        cleared = ROWS - len(remaining)
        if cleared:
            self.board = [[None] * COLS for _ in range(cleared)] + remaining
            points = LINE_SCORES[cleared] * (self.level + 1)
            self.gain(points, CLEAR_KINDS[cleared])
            self.clear_counts[cleared] += 1
            self.best_clear = max(self.best_clear, points)
            self.lines += cleared
            self.level = self.lines // LINES_PER_LEVEL

        self.after_lock(cleared)
        self.height_log.append((self.time, self.stack_height(), self.peak_height))
        self.can_hold = True
        self.spawn(self.next_kind())

    def after_lock(self, cleared):
        """Hook for versus mode (garbage); nothing happens in a solo game."""

    def stack_height(self):
        """Line number of the tallest block on the board right now (0 = empty)."""
        for y, row in enumerate(self.board):
            if any(row):
                return ROWS - y
        return 0

    def gravity_interval(self):
        return max(0.05, 0.8 - self.level * 0.07)

    def update(self, dt):
        if self.game_over or self.paused:
            return
        self.time += dt
        if self.grounded():
            self.lock_timer += dt
            if self.lock_timer >= LOCK_DELAY:
                self.lock()
            return
        self.lock_timer = 0.0
        self.gravity_timer += dt
        interval = self.gravity_interval()
        while self.gravity_timer >= interval:
            self.gravity_timer -= interval
            p = self.piece
            if self.collides(p.cells, p.x, p.y + 1):
                break
            p.y += 1
            self.lock_resets = 0  # progressed downward, so refresh the budget


# --- 2 player (PvP) engine --------------------------------------------------
class SharedPieces:
    """One piece sequence that both players draw from, in the same order.
    Each piece is still a fresh OS-entropy draw; the two boards just see the
    same ones."""

    def __init__(self, rng=None):
        self.seq = []
        self.rng = rng or PIECE_RNG      # online matches pass a seeded one

    def get(self, i):
        while len(self.seq) <= i:
            self.seq.append(self.rng.choice(PIECE_KINDS))
        return self.seq[i]


class VsGame(Game):
    """One side of a PvP match: the normal board, plus garbage lines."""

    def __init__(self, shared):
        self.shared = shared
        self.opponent = None
        self.on_send = None      # online: called with the rows to send
        self.high_score = 0
        self.history_size = 0
        self.reset()

    def reset(self):
        self.draw_index = 0
        self.pending = 0      # garbage rows queued against me
        self.sent = 0         # rows delivered to the opponent
        self.received = 0     # garbage rows that landed on my board
        self.blocked = 0      # incoming rows cancelled by my own clears
        super().reset()

    def fill_queue(self):
        while len(self.queue) < NEXT_COUNT + 1:
            self.queue.append(self.shared.get(self.draw_index))
            self.draw_index += 1

    # a match is logged as a whole, never one player at a time
    def end_game(self):
        self.game_over = True

    def log_game(self, result):
        pass

    def record_score(self):
        return False

    def gravity_interval(self):
        # speed rises with time, not lines, so both players always fall at the
        # same speed (a leader is not punished with faster gravity)
        return max(0.05, 0.8 - int(self.time // VS_SPEEDUP) * 0.07)

    def after_lock(self, cleared):
        """Clears attack (and cancel incoming garbage); a lock that clears
        nothing takes the waiting garbage."""
        if self.game_over:
            return
        if cleared:
            attack = self.rules[f"a{cleared}"]
            block = min(attack, self.pending) if self.rules["cancel"] else 0
            self.pending -= block
            self.blocked += block
            send = attack - block
            if send and self.on_send is not None:
                self.on_send(send)
                self.sent += send
            elif send and self.opponent is not None:
                self.opponent.pending += send
                self.sent += send
        elif self.pending:
            self.take_garbage()

    def take_garbage(self):
        rows = min(self.pending, self.rules["cap"])
        self.pending -= rows
        self.received += rows
        hole = PIECE_RNG.randrange(COLS)
        overflow = any(any(row) for row in self.board[:rows])  # pushed off the top
        holes = [PIECE_RNG.randrange(COLS) if self.rules["messy"] else hole for _ in range(rows)]
        junk = [[None if x == h else GARBAGE_COLOR for x in range(COLS)] for h in holes]
        self.board = self.board[rows:] + junk
        if overflow:
            self.end_game()


class VsMatch:
    """Two boards, one shared piece sequence; the last one standing wins.
    With `ai` set ("easy" / "medium" / "hard") the second board is played by
    the computer."""

    def __init__(self, ai=None, ai_left=None, rules=None):
        if rules is not None or not hasattr(self, "rules"):
            self.rules = clean_rules(rules)
        self.levels = [ai_left, ai]     # per board: None = a person, else a CPU level
        self.ai_left, self.ai = ai_left, ai
        self.test = ai_left is not None
        self.reset()

    net = False

    @property
    def humans(self):                # boards a person plays
        return [i for i in (0, 1) if self.levels[i] is None]

    @property
    def solo_keys(self):             # one person: they use their single player keys
        return len(self.humans) == 1

    def make_shared(self):
        return SharedPieces()

    def set_level(self, i, level):
        """Hand board i to a person (None) or a CPU level, mid-match."""
        self.levels[i] = level
        self.controllers[i] = AIController(level) if level else None
        self.controller = self.controllers[1]
        self.ai_left, self.ai = self.levels
        if level:
            self.mark_ready(i)       # a CPU never makes anyone wait
        self.test = True             # a swapped match is a test: not saved

    def label(self, i):
        if self.levels[i]:
            return f"CPU {AI_LEVELS[self.levels[i]]['label']}"
        return "You" if self.solo_keys else f"Player {i + 1}"

    @property
    def names(self):
        return tuple(self.label(i).upper() for i in (0, 1))

    @property
    def winner_text(self):
        if not self.winner:
            return "Draw"
        hs = self.humans
        if len(hs) == 1:
            return "You win!" if self.winner - 1 == hs[0] else "CPU wins!"
        if not hs:
            return f"{self.label(self.winner - 1)} wins!"
        return f"Player {self.winner} wins!"

    def reset(self):
        self.controllers = [AIController(l) if l else None for l in self.levels]
        self.controller = self.controllers[1]
        self.shared = self.make_shared()
        self.players = [VsGame(self.shared), VsGame(self.shared)]
        self.players[0].opponent = self.players[1]
        self.players[1].opponent = self.players[0]
        for p_ in self.players:
            p_.rules = self.rules
        self.waiting = True              # "press hard drop when ready" comes first
        self.ready = [bool(l) for l in self.levels]     # a CPU is always ready
        self.start_in = 0.0              # 3-2-1 once everyone is ready
        self.resume_in = 0.0             # 3-2-1 after an online pause
        self.paused = False
        self.over = False
        self.winner = 0                  # 1 or 2 once over (0 = draw)
        self.time = 0.0
        self.logged = False
        self.check_ready()

    @property
    def before_start(self):
        return self.waiting or self.start_in > 0

    @property
    def live(self):
        return not (self.paused or self.over or self.waiting or self.start_in > 0
                    or self.resume_in > 0)

    def check_ready(self):
        if self.waiting and all(self.ready):
            self.waiting = False
            self.start_in = VS_START_DELAY

    def mark_ready(self, i):
        self.ready[i] = True
        self.check_ready()

    def check_end(self):
        if self.over:
            return True
        lost = [p.game_over for p in self.players]
        if not any(lost):
            return False
        self.over = True
        self.winner = 0 if all(lost) else (2 if lost[0] else 1)
        return True

    def update(self, dt):
        if self.over or self.paused:
            return
        if self.waiting:
            for i, level in enumerate(self.levels):
                if level:
                    self.mark_ready(i)
            return
        if self.start_in > 0:
            self.start_in = max(0.0, self.start_in - dt)
            return
        if self.resume_in > 0:
            self.resume_in = max(0.0, self.resume_in - dt)
            return
        self.time += dt
        for p in self.players:
            p.update(dt)
            if self.check_end():
                return


class PlayerInput:
    """Held-key state for one player: sideways auto-repeat and soft drop."""

    def __init__(self):
        self.reset()

    def reset(self):
        self.held_dir, self.das, self.soft = 0, 0.0, 0.0

    def update(self, dt, pressed, game, bindings, prefix):
        left = bindings.is_down(f"{prefix}left", pressed)
        right = bindings.is_down(f"{prefix}right", pressed)
        direction = -1 if left and not right else 1 if right and not left else 0
        if direction != self.held_dir:
            self.held_dir, self.das = direction, 0.0
        if self.held_dir:
            self.das += dt
            while self.das >= DAS:
                self.das -= ARR
                game.move(self.held_dir)
        if bindings.is_down(f"{prefix}soft", pressed):
            self.soft += dt
            while self.soft >= SOFT_INTERVAL:
                self.soft -= SOFT_INTERVAL
                game.soft_drop()
        else:
            self.soft = 0.0


def sample_series(duration, times, values, n=VS_SAMPLES):
    """n + 1 evenly spaced samples of a step series (values[i] holds from
    times[i] on): a small, fixed-size picture of a whole game."""
    out = []
    for i in range(n + 1):
        j = bisect_right(times, duration * i / n) - 1
        out.append(values[j] if j >= 0 else 0)
    return out


def vs_player_data(p, duration):
    times, cumulative, total = [], [], 0
    for t, points, _ in p.events:
        total += points
        times.append(t)
        cumulative.append(total)
    return {
        "score": p.score, "lines": p.lines, "pieces": p.pieces, "holds": p.holds,
        "sent": p.sent, "received": p.received, "blocked": p.blocked,
        "best_clear": p.best_clear, "level": p.level + 1, "peak": p.peak_height,
        "clear_counts": list(p.clear_counts),
        "score_curve": sample_series(duration, times, cumulative),
        "height_curve": sample_series(duration, [h[0] for h in p.height_log],
                                      [h[1] for h in p.height_log]),
    }


def vs_entry(match):
    """A finished match as a history entry (player 1's numbers fill the usual
    columns; the whole match is under "vs")."""
    duration = max(match.time, 1.0)
    players = [vs_player_data(p, duration) for p in match.players]
    if match.net and match.remote_data is not None:
        players[1] = match.remote_data        # their own, complete numbers
    elif match.net and match.opp_live is not None:
        players[1] = match.opp_live           # what they sent when the match was paused
    return {
        "when": datetime.now().isoformat(timespec="seconds"),
        "mode": "pve" if (match.ai and not match.test and match.humans == [0]) else "pvp",
        "score": players[0]["score"], "lines": players[0]["lines"], "level": 1,
        "seconds": int(match.time), "pieces": players[0]["pieces"], "peak": 0,
        "result": VS_RESULTS[match.winner], "time": round(match.time, 1),
        "vs": {"winner": match.winner, "duration": round(duration, 1),
               "players": players, **({"ai": match.ai} if match.ai else {}),
               **({"names": list(match.names), "online": True} if match.net else
                  {"names": [match.label(0), match.label(1)]} if match.test else {})},
    }


# --- PvE: the computer opponent ---------------------------------------------
# Every level looks at the same things a human sees (the board, the current
# piece, the next pieces) and plays by the same rules; levels differ in how
# long it thinks, how fast it moves, how often it picks a worse spot, and
# whether it uses hold and looks one piece ahead.
AI_LEVELS = {
    "easy": dict(label="Easy", think=1.0, step=0.22, mistake=0.45, pool=6,
                 holes=0.15, hold=False, lookahead=False, multi=False,
                 blurb="Slow, messy and forgiving. Good for learning."),
    "medium": dict(label="Medium", think=0.5, step=0.10, mistake=0.15, pool=3,
                   holes=0.36, hold=True, lookahead=False, multi=False,
                   blurb="Steady and tidy, with the odd slip."),
    "hard": dict(label="Hard", think=0.18, step=0.045, mistake=0.0, pool=1,
                 holes=0.70, hold=True, lookahead=True, multi=True,
                 blurb="Fast and clean, plans a piece ahead, goes for Tetrises."),
}
AI_LINE_BONUS = {0: 0.0, 1: 0.0, 2: 1.5, 3: 3.5, 4: 12.0}   # multi-line plans (hard)


def ai_orientations(kind):
    """Every distinct rotation of a fresh piece, as (cells, min x, max x)."""
    piece = Piece(kind)
    cells, seen, out = piece.cells, set(), []
    for _ in range(4):
        key = tuple(sorted(cells))
        if key not in seen:
            seen.add(key)
            xs = [c[0] for c in cells]
            out.append((list(cells), min(xs), max(xs)))
        n = piece.size
        cells = [(n - 1 - cy, cx) for cx, cy in cells]
    return out


def ai_grid(board):
    return [[c is not None for c in row] for row in board]


def ai_land(grid, cells, x):
    """Drop `cells` at column offset x; returns the landing y, or None."""
    def hits(y):
        for cx, cy in cells:
            gx, gy = x + cx, y + cy
            if gx < 0 or gx >= COLS or gy >= ROWS or (gy >= 0 and grid[gy][gx]):
                return True
        return False
    if hits(0):
        return None
    y = 0
    while not hits(y + 1):
        y += 1
    return y


def ai_place(grid, cells, x, y):
    """The grid after the piece locks and full rows clear, and rows cleared."""
    new = [row[:] for row in grid]
    for cx, cy in cells:
        if y + cy >= 0:
            new[y + cy][x + cx] = True
    kept = [row for row in new if not all(row)]
    cleared = ROWS - len(kept)
    return [[False] * COLS for _ in range(cleared)] + kept, cleared


def ai_score(grid, cleared, p, wells=True):
    heights, holes = [], 0
    for c in range(COLS):
        h, seen = 0, False
        for r in range(ROWS):
            if grid[r][c]:
                if not seen:
                    h, seen = ROWS - r, True
            elif seen:
                holes += 1
        heights.append(h)
    top = max(heights)
    if p["multi"] and wells and top <= 10:
        # keep the right-hand column open as a well and wait for a long piece:
        # big clears hit much harder than singles
        body = heights[:-1]
        well = sum(1 for r in range(ROWS) if grid[r][COLS - 1])
        bump = sum(abs(body[i] - body[i + 1]) for i in range(len(body) - 1))
        return (-0.51 * sum(body) + AI_LINE_BONUS[cleared] - p["holes"] * holes
                - 0.18 * bump - 1.5 * well)
    bump = sum(abs(heights[i] - heights[i + 1]) for i in range(COLS - 1))
    return (-0.51 * sum(heights) + 0.76 * cleared - p["holes"] * holes
            - 0.18 * bump - 1.5 * max(0, top - 14))


def ai_options(grid, kind, p, wells=True):
    """Every legal landing for a piece: [(score, cells, x, y, grid_after)]."""
    out = []
    for cells, lo, hi in ai_orientations(kind):
        for x in range(-lo, COLS - hi):
            y = ai_land(grid, cells, x)
            if y is None:
                continue
            after, cleared = ai_place(grid, cells, x, y)
            out.append((ai_score(after, cleared, p, wells), cells, x, y, after))
    return out


class AIController:
    """Plays one board like a person at a keyboard: thinks, then rotates,
    slides and drops one action at a time."""

    def __init__(self, level, rng=None):
        self.level = level
        self.p = AI_LEVELS[level]
        self.rng = rng or random.Random()
        self.reset()

    def reset(self):
        self.piece = None      # the piece it is currently working on
        self.plan = None       # (cells, x) it wants for that piece
        self.timer = self.p["think"]
        self.stuck = 0

    # -- choosing where a piece should go -------------------------------------
    def choose(self, game):
        """Returns (use_hold, cells, x)."""
        p, grid = self.p, ai_grid(game.board)
        queue = list(game.queue)
        # with garbage on the way, stop saving up for a big clear and just clear
        wells = getattr(game, "pending", 0) < 2
        candidates = [(False, game.piece.kind, queue[0])]
        if p["hold"] and game.can_hold:
            if game.held is not None:
                candidates.append((True, game.held, queue[0]))
            else:
                candidates.append((True, queue[0], queue[1]))
        ranked = []
        for use_hold, kind, nxt in candidates:
            options = ai_options(grid, kind, p, wells)
            options.sort(key=lambda o: o[0], reverse=True)
            if p["lookahead"]:
                options = options[:5]
                scored = []
                for score, cells, x, y, after in options:
                    follow = ai_options(after, nxt, p, wells)
                    best = max((o[0] for o in follow), default=-99.0)
                    scored.append((score + 0.8 * best, cells, x, y, after))
                options = scored
            for o in options:
                ranked.append((o[0], use_hold, o[1], o[2]))
        if not ranked:
            return False, game.piece.cells, game.piece.x
        ranked.sort(key=lambda o: o[0], reverse=True)
        pick = ranked[0]
        if self.rng.random() < p["mistake"]:
            pick = self.rng.choice(ranked[:p["pool"]])
        return pick[1], pick[2], pick[3]

    # -- carrying it out ------------------------------------------------------
    def update(self, dt, game):
        if game.game_over or game.paused:
            return
        if game.piece is not self.piece:           # a new piece appeared
            self.piece, self.plan, self.stuck = game.piece, None, 0
            self.timer = self.p["think"]
        self.timer -= dt
        while self.timer <= 0 and not game.game_over:
            self.timer += self.p["step"]
            if self.act(game):
                break

    def act(self, game):
        """One key press. Returns True if the piece changed (placed or held)."""
        if self.plan is None:
            use_hold, cells, x = self.choose(game)
            self.plan = (cells, x)
            if use_hold and game.can_hold:
                game.hold()
                self.piece = game.piece            # keep the plan for the new piece
                self.timer = self.p["step"]
                return True
        cells, x = self.plan
        piece = game.piece
        if sorted(piece.cells) != sorted(cells):
            before = list(piece.cells)
            game.rotate(True)
            self.stuck = self.stuck + 1 if piece.cells == before else 0
        elif piece.x != x:
            before = piece.x
            game.move(1 if piece.x < x else -1)
            self.stuck = self.stuck + 1 if piece.x == before else 0
        else:
            game.hard_drop()
            return True
        if self.stuck >= 4:                        # blocked: just drop it
            game.hard_drop()
            return True
        return False


# --- Online play over a LAN (plain TCP, one JSON message per line) -------------
# One player hosts (listens on a port), the other joins by IP and port. Each
# side runs its OWN board locally, so there is no input lag; the two sides only
# exchange small messages:
#   hello {name, v}   who you are            start {seed}    host: begin a match
#   s  {...}          snapshot of my board   g {n}           garbage rows for you
#   over              my board topped out    stats {d}       my final numbers
#   rematch           I want another match   ping            keep-alive
# Both sides derive the same piece sequence from the host's seed.
NET_DEFAULT_PORT = 5555
NET_PORT_RANGE = (1024, 65535)
NET_MAX_NAME = 12
NET_PROTOCOL = 2        # 2: the host's match rules travel with "start"
NET_SNAPSHOT_EVERY = 0.1     # seconds between board snapshots
NET_PING_EVERY = 1.0
NET_NUDGE_COOLDOWN = 10.0      # seconds between nudges
NET_PROBE_EVERY = 1.0        # how often a ping probe goes out
PING_GOOD, PING_OK = 60, 130     # round trip in ms: under GOOD is good, under OK is ok, else bad
PING_COLORS = {"good": (120, 230, 140), "ok": (240, 190, 70), "bad": (235, 90, 90)}


def ping_quality(ms):
    """'good' / 'ok' / 'bad' for a round trip in milliseconds (None = no answer yet)."""
    if ms is None:
        return "bad"
    return "good" if ms < PING_GOOD else "ok" if ms < PING_OK else "bad"


NET_TIMEOUT = 6.0            # no message for this long = disconnected
NET_CONNECT_TIMEOUT = 5.0
NET_MAX_BUFFER = 262144
NET_LOG_WAIT = 1.5           # wait this long for the opponent's final stats
NET_PAUSE_MAX = 3            # pauses you can hold at once (online)
NET_PAUSE_EARN = 60.0        # seconds of play to earn one more pause
NET_PAUSE_LIMIT = 180.0      # one pause lasts at most 3 minutes, then it resumes itself
NET_RESUME_DELAY = 3.0       # countdown after an online pause ends
KIND_OF_COLOR = {color: kind for kind, color in COLORS.items()}


class SeqRng:
    """A tiny deterministic generator (splitmix64), so both computers get the
    same pieces from the same seed whatever Python version they run."""

    def __init__(self, seed):
        self.state = int(seed) & 0xFFFFFFFFFFFFFFFF

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return z ^ (z >> 31)

    def choice(self, seq):
        return seq[self.next() % len(seq)]


def clean_net_name(text):
    name = "".join(c for c in str(text) if c.isprintable()).strip()[:NET_MAX_NAME]
    return name or "Player"


def parse_port(text):
    try:
        port = int(str(text).strip())
    except ValueError:
        return None
    return port if NET_PORT_RANGE[0] <= port <= NET_PORT_RANGE[1] else None


def split_host_port(text, default_port):
    """'192.168.1.5' or '192.168.1.5:6000' -> (host, port or None)."""
    text = str(text).strip()
    if text.count(":") == 1:
        host, _, port = text.partition(":")
        return host.strip(), parse_port(port)
    return text, default_port


def lan_addresses():
    """This computer's likely LAN addresses, for the host to read out."""
    found = []
    try:
        probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        probe.connect(("10.255.255.255", 1))      # no packet is sent
        found.append(probe.getsockname()[0])
        probe.close()
    except OSError:
        pass
    try:
        for ip in socket.gethostbyname_ex(socket.gethostname())[2]:
            found.append(ip)
    except OSError:
        pass
    out = []
    for ip in found:
        if ip not in out and not ip.startswith("127."):
            out.append(ip)
    return out or ["127.0.0.1"]


class NetLink:
    """A non-blocking TCP connection that sends and receives JSON messages."""

    def __init__(self, sock):
        sock.setblocking(False)
        try:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass
        self.sock = sock
        self.inbuf = b""
        self.outbuf = b""
        self.closed = False
        self.reason = ""
        self.last_rx = self.last_tx = time.monotonic()
        self.ping_ms = None          # smoothed round trip to the other side
        self.last_pong = None
        self.next_probe = 0.0

    def close(self, reason="closed"):
        if self.closed:
            return
        self.closed = True
        self.reason = self.reason or reason
        try:
            self.sock.close()
        except OSError:
            pass

    def send(self, msg):
        if self.closed:
            return
        self.outbuf += json.dumps(msg, separators=(",", ":")).encode() + b"\n"
        self.flush()

    def flush(self):
        while self.outbuf and not self.closed:
            try:
                n = self.sock.send(self.outbuf)
            except (BlockingIOError, InterruptedError):
                break
            except OSError:
                self.close("connection lost")
                return
            self.outbuf = self.outbuf[n:]
            self.last_tx = time.monotonic()
        if len(self.outbuf) > NET_MAX_BUFFER:
            self.close("connection too slow")

    def poll(self):
        """Everything that arrived since the last call, as a list of dicts."""
        msgs = []
        if self.closed:
            return msgs
        self.flush()
        while not self.closed:
            try:
                data = self.sock.recv(65536)
            except (BlockingIOError, InterruptedError):
                break
            except OSError:
                self.close("connection lost")
                break
            if not data:
                self.close("opponent disconnected")
                break
            self.inbuf += data
            self.last_rx = time.monotonic()
            if len(self.inbuf) > NET_MAX_BUFFER and b"\n" not in self.inbuf:
                self.close("bad data")
        while b"\n" in self.inbuf:
            line, _, self.inbuf = self.inbuf.partition(b"\n")
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if not (isinstance(msg, dict) and isinstance(msg.get("t"), str)):
                continue
            if msg["t"] == "pi":                     # a probe: echo it straight back
                self.send({"t": "po", "ts": msg.get("ts")})
            elif msg["t"] == "po":                   # my probe came back: that is the ping
                ts = msg.get("ts")
                if isinstance(ts, (int, float)) and not isinstance(ts, bool):
                    rtt = (time.monotonic() - ts) * 1000
                    if 0 <= rtt < 60000:
                        self.ping_ms = rtt if self.ping_ms is None else 0.7 * self.ping_ms + 0.3 * rtt
                        self.last_pong = time.monotonic()
            elif msg["t"] != "ping":
                msgs.append(msg)
        if not self.closed:
            now = time.monotonic()
            if now >= self.next_probe:
                self.next_probe = now + NET_PROBE_EVERY
                self.send({"t": "pi", "ts": now})
            if now - self.last_tx > NET_PING_EVERY:
                self.send({"t": "ping"})
            if now - self.last_rx > NET_TIMEOUT:
                self.close("connection timed out")
        return msgs


class NetSession:
    """Host or join, then the handshake. state: listening / connecting /
    ready / failed."""

    def ping_ms(self):
        """Smoothed round trip in ms, or None before the first answer or when answers
        stopped coming (a stalled link shows as bad, not as the last good number)."""
        link = self.link
        if link is None or link.ping_ms is None or link.last_pong is None:
            return None
        if time.monotonic() - link.last_pong > 3.0:
            return None
        return link.ping_ms

    def ping_waiting(self):
        """True until the first probe has been answered."""
        return self.link is None or self.link.last_pong is None

    def __init__(self, role, name):
        self.role = role
        self.my_name = clean_net_name(name)
        self.opp_name = "Opponent"
        self.link = None
        self.listener = None
        self.state = "listening" if role == "host" else "connecting"
        self.error = ""
        self.started = False        # host: the first match has been started
        self.addr = ""
        self._thread = None
        self._result = None         # join: ("ok", sock) or ("error", text)

    # -- setup ------------------------------------------------------------------
    def listen(self, port):
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.bind(("", port))
            sock.listen(1)
            sock.setblocking(False)
        except OSError:
            sock.close()
            raise
        self.listener = sock

    def connect(self, host, port):
        self.addr = f"{host}:{port}"

        def work():
            try:
                sock = socket.create_connection((host, port), timeout=NET_CONNECT_TIMEOUT)
                self._result = ("ok", sock)
            except (OSError, ValueError) as err:
                self._result = ("error", getattr(err, "strerror", None) or str(err))
        self._thread = threading.Thread(target=work, daemon=True)
        self._thread.start()

    def _attach(self, sock):
        self.link = NetLink(sock)
        self.link.send({"t": "hello", "v": NET_PROTOCOL, "name": self.my_name})
        if self.listener is not None:           # one opponent only
            self.listener.close()
            self.listener = None

    # -- per frame ----------------------------------------------------------------
    def poll(self):
        """Messages for the game (the handshake is handled here)."""
        if self.state == "failed":
            return []
        if self.link is None:
            if self.listener is not None:
                try:
                    sock, _ = self.listener.accept()
                    self._attach(sock)
                except (BlockingIOError, InterruptedError):
                    pass
                except OSError as err:
                    self.fail(str(err))
            elif self._result is not None:
                kind, value = self._result
                self._result = None
                if kind == "ok":
                    self._attach(value)
                else:
                    self.fail(f"Couldn't connect to {self.addr}: {value}")
            if self.link is None:
                return []
        msgs = self.link.poll()
        out = []
        for msg in msgs:
            if msg["t"] == "hello" and self.state != "ready":
                if msg.get("v") != NET_PROTOCOL:
                    self.fail("The other player has a different version of the game.")
                    return []
                self.opp_name = clean_net_name(msg.get("name", "Opponent"))
                if self.opp_name.casefold() == self.my_name.casefold():
                    self.opp_name = clean_net_name(self.opp_name[:NET_MAX_NAME - 4] + " (2)")
                self.state = "ready"
            elif self.state == "ready":
                out.append(msg)
        if self.link.closed and self.state != "ready":
            self.fail(self.link.reason or "connection lost")
        return out

    def fail(self, text):
        self.state = "failed"
        self.error = text
        self.close()

    def send(self, msg):
        if self.link is not None:
            self.link.send(msg)

    @property
    def closed(self):
        return self.link is None or self.link.closed

    def close(self):
        if self.listener is not None:
            try:
                self.listener.close()
            except OSError:
                pass
            self.listener = None
        if self.link is not None:
            self.link.close("left")


def encode_board(board):
    return ["".join("." if c is None else KIND_OF_COLOR.get(tuple(c), "G") for c in row)
            for row in board]


def small_int(value, lo, hi):
    return isinstance(value, int) and not isinstance(value, bool) and lo <= value <= hi


class NetMatch(VsMatch):
    """An online match. players[0] is MY board, played here; players[1] is a
    mirror of the opponent's board, redrawn from their snapshots."""
    net = True
    solo_keys = True            # you play with your normal single player keys

    @property
    def humans(self):
        return [0] if self.levels[0] is None else []

    def set_level(self, i, level):
        if i == 0:                   # the opponent's board isn't ours to hand over
            super().set_level(0, level)

    def __init__(self, session, seed, rules=None):
        self.rules = clean_rules(rules)
        self.session = session
        self.seed = seed
        self.left = False                # the opponent disconnected mid-match
        self.remote_data = None          # their final numbers
        self.rematch_me = False
        self.rematch_opp = False
        self.snap_in = 0.0
        self.final_sent = False
        self.over_at = None
        self.over_seen = False
        self.forfeit_until = 0.0         # "click again to forfeit" window
        self.pause_stock = float(NET_PAUSE_MAX)   # my pauses (+1 per minute played, max 3)
        self.pause_regen = 0.0
        self.pause_by = None             # 0 = me, 1 = the opponent
        self.pause_elapsed = 0.0
        self.opp_pauses = NET_PAUSE_MAX  # what they say they have left
        self.opp_live = None             # their full numbers, sent when a pause begins
        self.nudged = False              # the opponent nudged me during my pause
        self.nudge_at = -10 ** 9         # when I last nudged (cool-down)
        self.nudge_got_at = -10 ** 9
        super().__init__(None, None)

    @property
    def names(self):
        return (self.session.my_name, self.session.opp_name)

    def label(self, i):
        if i == 1:
            return self.session.opp_name
        return super().label(0)

    @property
    def winner_text(self):
        if self.left and self.winner == 1:
            return f"{self.session.opp_name} left"
        if not self.winner:
            return "Draw"
        return "You win!" if self.winner == 1 else f"{self.session.opp_name} wins!"

    def make_shared(self):
        return SharedPieces(SeqRng(self.seed))

    def reset(self):
        super().reset()
        self.controllers = [None, None]
        self.controller = None
        self.players[0].on_send = lambda n: self.session.send({"t": "g", "n": n})

    # -- ready check ---------------------------------------------------------------
    def mark_ready(self, i):
        first = not self.ready[i]
        super().mark_ready(i)
        if i == 0 and first:
            self.session.send({"t": "ready"})

    # -- pausing (3 at a time, one more earned per minute of play) -------------------
    def pauses_left(self):
        return int(self.pause_stock)

    def seconds_to_next_pause(self):
        return max(0, int(NET_PAUSE_EARN - self.pause_regen) + 1)

    def pause_me(self):
        self.pause_stock -= 1
        self.paused = True
        self.pause_by = 0
        self.pause_elapsed = 0.0
        self.session.send({"t": "pause", "pz": self.pauses_left()})
        self.send_live_stats()

    def send_nudge(self):
        """A friendly poke from the person waiting. Returns seconds to wait, or 0 if sent."""
        wait = self.nudge_at + NET_NUDGE_COOLDOWN - time.monotonic()
        if not (self.paused and self.pause_by == 1) or self.over:
            return 0
        if wait > 0:
            return math.ceil(wait)
        self.nudge_at = time.monotonic()
        self.session.send({"t": "nudge"})
        return 0

    def send_live_stats(self):
        self.session.send({"t": "pstats", "d": vs_player_data(self.players[0], max(self.time, 1.0))})

    def resume_me(self):
        if self.paused and self.pause_by == 0:
            self.session.send({"t": "resume"})
            self.begin_resume()

    def begin_resume(self):
        self.paused = False
        self.pause_by = None
        self.resume_in = NET_RESUME_DELAY

    def tick_pause(self, dt):
        """Every frame, even outside the match screen: a pause can't last forever."""
        if self.paused and self.pause_by == 0 and not self.over:
            self.pause_elapsed += dt
            if self.pause_elapsed >= NET_PAUSE_LIMIT:
                self.resume_me()

    # -- ending ---------------------------------------------------------------------
    def check_end(self):
        was = self.over
        done = super().check_end()
        if done and not was:
            self.over_at = time.monotonic()
            if not self.final_sent:
                self.final_sent = True
                if self.players[0].game_over:
                    self.session.send({"t": "over"})
                self.session.send({"t": "stats", "d": vs_player_data(
                    self.players[0], max(self.time, 1.0))})
        return done

    def forfeit(self):
        if not self.over:
            self.players[0].end_game()
            self.check_end()

    def opponent_left(self):
        if self.over or self.left:
            return
        self.left = True
        self.players[1].game_over = True
        self.check_end()

    def ready_to_log(self):
        return (self.remote_data is not None or self.left or self.session.closed
                or (self.over_at is not None
                    and time.monotonic() - self.over_at > NET_LOG_WAIT))

    # -- per frame ------------------------------------------------------------------
    def update(self, dt):
        if self.over or self.paused:
            return                       # (a pause freezes both boards)
        if self.waiting:
            if self.levels[0]:
                self.mark_ready(0)
            self.check_ready()
        elif self.start_in > 0:
            self.start_in = max(0.0, self.start_in - dt)
        elif self.resume_in > 0:
            self.resume_in = max(0.0, self.resume_in - dt)
        else:
            self.time += dt
            self.players[0].update(dt)
            if self.pause_stock < NET_PAUSE_MAX:       # earn pauses by playing
                self.pause_regen += dt
                if self.pause_regen >= NET_PAUSE_EARN:
                    self.pause_regen = 0.0
                    self.pause_stock = min(float(NET_PAUSE_MAX), self.pause_stock + 1)
            self.check_end()
        self.snap_in -= dt
        if self.snap_in <= 0 or self.over:
            self.snap_in = NET_SNAPSHOT_EVERY
            self.session.send(self.snapshot())

    def snapshot(self):
        g = self.players[0]
        p = g.piece
        return {"t": "s", "b": encode_board(g.board),
                "p": [p.kind, p.x, p.y, [list(c) for c in p.cells]],
                "h": g.held or "", "ch": 1 if g.can_hold else 0, "q": g.upcoming(),
                "n": [g.score, g.lines, g.sent, g.received, g.pending, g.blocked,
                      g.pieces, g.holds, g.best_clear],
                "pz": self.pauses_left()}

    def apply_snapshot(self, msg):
        """Copy the opponent's board; anything malformed is ignored."""
        m = self.players[1]
        rows, piece, queue = msg.get("b"), msg.get("p"), msg.get("q")
        nums, held = msg.get("n"), msg.get("h", "")
        if (not isinstance(rows, list) or len(rows) != ROWS
                or not all(isinstance(r, str) and len(r) == COLS for r in rows)):
            return
        if (not isinstance(piece, list) or len(piece) != 4 or piece[0] not in SHAPES
                or not small_int(piece[1], -4, COLS + 4) or not small_int(piece[2], -4, ROWS + 4)
                or not isinstance(piece[3], list) or len(piece[3]) != 4
                or not all(isinstance(c, list) and len(c) == 2 and small_int(c[0], 0, 3)
                           and small_int(c[1], 0, 3) for c in piece[3])):
            return
        if (not isinstance(queue, list) or len(queue) > 6
                or any(k not in SHAPES for k in queue)
                or (held and held not in SHAPES)
                or not isinstance(nums, list) or len(nums) != 9
                or not all(small_int(v, 0, 10 ** 9) for v in nums)):
            return
        m.board = [[None if ch == "." else (COLORS[ch] if ch in COLORS else GARBAGE_COLOR)
                    for ch in row] for row in rows]
        m.piece = Piece(piece[0])
        m.piece.cells = [(c[0], c[1]) for c in piece[3]]
        m.piece.x, m.piece.y = piece[1], piece[2]
        m.held = held or None
        m.can_hold = bool(msg.get("ch", 1))
        m.queue = deque(queue)
        (m.score, m.lines, m.sent, m.received, m.pending, m.blocked,
         m.pieces, m.holds, m.best_clear) = nums
        if small_int(msg.get("pz"), 0, NET_PAUSE_MAX):
            self.opp_pauses = msg["pz"]

    def handle(self, msg):
        kind = msg["t"]
        if kind == "s":
            self.apply_snapshot(msg)
        elif kind == "g":
            n = msg.get("n")
            if small_int(n, 1, 4) and not self.over:
                self.players[0].pending += n
        elif kind == "over":
            self.players[1].game_over = True
            self.check_end()
        elif kind == "stats":
            data = msg.get("d")
            probe = {"mode": "pvp", "vs": {"winner": 0, "duration": 1.0,
                                           "players": [data, data]}}
            if isinstance(data, dict) and clean_vs(probe) is not None:
                self.remote_data = data
        elif kind == "rematch":
            self.rematch_opp = True
        elif kind == "ready":
            self.mark_ready(1)
        elif kind == "pause":
            if self.over or self.before_start or self.resume_in > 0:
                return
            if self.paused and self.pause_by == 0:
                if self.session.role == "host":
                    return               # both paused at once: the host's pause stands
                self.pause_stock = min(float(NET_PAUSE_MAX), self.pause_stock + 1)  # refund
            if small_int(msg.get("pz"), 0, NET_PAUSE_MAX):
                self.opp_pauses = msg["pz"]      # their count after this pause
            self.paused = True
            self.pause_by = 1
            self.send_live_stats()       # so they can see my numbers on their pause screen too
        elif kind == "nudge":
            now = time.monotonic()
            if self.paused and self.pause_by == 0 and now - self.nudge_got_at > NET_NUDGE_COOLDOWN / 2:
                self.nudge_got_at = now
                self.nudged = True
        elif kind == "pstats":
            data = msg.get("d")
            probe = {"mode": "pvp", "vs": {"winner": 0, "duration": 1.0,
                                           "players": [data, data]}}
            if isinstance(data, dict) and clean_vs(probe) is not None:
                self.opp_live = data
        elif kind == "resume":
            if self.paused and self.pause_by == 1:
                self.begin_resume()


# --- UI helpers -------------------------------------------------------------
class Fonts:
    def __init__(self):
        self.title = pygame.font.SysFont("arial", 80, bold=True)
        self.menu = pygame.font.SysFont("arial", 30, bold=True)
        self.big = pygame.font.SysFont("arial", 44, bold=True)
        self.normal = pygame.font.SysFont("arial", 22, bold=True)
        self.small = pygame.font.SysFont("arial", 16, bold=True)


class Toast:
    """A small timed popup that fades out. Never blocks input."""

    def __init__(self):
        self.title = ""
        self.detail = ""
        self.warn = True
        self.timer = 0.0

    def show(self, title, detail, warn=True):
        self.title, self.detail, self.warn = title, detail, warn
        self.timer = TOAST_TIME

    def update(self, dt):
        self.timer = max(0.0, self.timer - dt)

    def draw(self, screen, fonts):
        if self.timer <= 0:
            return
        width = min(WIDTH - 80, screen.get_width() - 80)
        rect = pygame.Rect((screen.get_width() - width) // 2, HEIGHT - 72, width, 60)
        surf = pygame.Surface(rect.size, pygame.SRCALPHA)
        accent = WARN if self.warn else ACCENT
        pygame.draw.rect(surf, (28, 30, 40, 245), surf.get_rect(),
                         border_radius=10)
        pygame.draw.rect(surf, accent, surf.get_rect(), 2, border_radius=10)
        surf.blit(fonts.small.render(self.title, True, accent), (14, 8))
        detail = fit_text(fonts.small, self.detail, rect.w - 28)
        surf.blit(fonts.small.render(detail, True, TEXT), (14, 32))
        surf.set_alpha(int(255 * min(1.0, self.timer / 0.6)))
        screen.blit(surf, rect.topleft)


class Drifters:
    """Dim tetrominoes drifting down behind the menu screens."""

    def __init__(self, count=14):
        self.items = [self._new(random.uniform(0, HEIGHT))
                      for _ in range(count)]

    def _new(self, y=-100.0):
        kind = random.choice(list(SHAPES))
        cells, n = shape_cells(kind)
        for _ in range(random.randrange(4)):
            cells = [(n - 1 - cy, cx) for cx, cy in cells]
        return {"kind": kind, "cells": cells,
                "x": random.uniform(0, WIDTH - 90), "y": y,
                "speed": random.uniform(25, 60),
                "size": random.choice((14, 18, 22))}

    def update(self, dt):
        for i, it in enumerate(self.items):
            it["y"] += it["speed"] * dt
            if it["y"] > HEIGHT:
                self.items[i] = self._new()

    def draw(self, screen):
        for it in self.items:
            base = COLORS[it["kind"]]
            color = tuple(int(c * 0.22 + b * 0.78) for c, b in zip(base, BG))
            s = it["size"]
            for cx, cy in it["cells"]:
                draw_block(screen, color,
                           int(it["x"]) + cx * s, int(it["y"]) + cy * s, s)


# --- Drawing ----------------------------------------------------------------
def draw_block(screen, color, x, y, size=CELL):
    rect = pygame.Rect(x + 1, y + 1, size - 2, size - 2)
    pygame.draw.rect(screen, color, rect, border_radius=max(2, size // 6))


def draw_mini_piece(screen, kind, box, cs=None):
    """Draw a piece centered inside the rect `box` at a smaller scale
    (`cs` = size of one block in pixels)."""
    cs = cs or CELL * 3 // 4
    cells, _ = shape_cells(kind)
    xs = [c[0] for c in cells]
    ys = [c[1] for c in cells]
    w = (max(xs) - min(xs) + 1) * cs
    h = (max(ys) - min(ys) + 1) * cs
    ox = box.centerx - w // 2
    oy = box.centery - h // 2
    for cx, cy in cells:
        draw_block(screen, COLORS[kind],
                   ox + (cx - min(xs)) * cs, oy + (cy - min(ys)) * cs, cs)


def draw_panel_label(screen, font, text, x, y):
    screen.blit(font.render(text, True, DIM), (x, y))


def blit_centered(screen, surf, cx, y):
    screen.blit(surf, (cx - surf.get_width() // 2, y))


def draw_game(screen, game, bindings, fonts, cursor=0):
    screen.fill(PANEL_BG)

    # board checkerboard
    for x in range(COLS):
        for y in range(ROWS):
            color = GRID_A if (x + y) % 2 == 0 else GRID_B
            pygame.draw.rect(screen, color,
                             (BOARD_X + x * CELL, y * CELL, CELL, CELL))

    # settled blocks
    for y, row in enumerate(game.board):
        for x, color in enumerate(row):
            if color:
                draw_block(screen, color, BOARD_X + x * CELL, y * CELL)

    if not game.game_over:
        p = game.piece
        # ghost piece
        gy = game.ghost_y()
        for cx, cy in p.cells:
            rect = pygame.Rect(BOARD_X + (p.x + cx) * CELL + 2,
                               (gy + cy) * CELL + 2, CELL - 4, CELL - 4)
            pygame.draw.rect(screen, COLORS[p.kind], rect, 2, border_radius=5)
        # active piece
        for cx, cy in p.cells:
            if p.y + cy >= 0:
                draw_block(screen, COLORS[p.kind],
                           BOARD_X + (p.x + cx) * CELL, (p.y + cy) * CELL)

    pygame.draw.rect(screen, (50, 54, 66),
                     (BOARD_X, 0, BOARD_W, BOARD_H), 2)

    # left panel: hold
    draw_panel_label(screen, fonts.normal, "HOLD", 20, 20)
    hold_box = pygame.Rect(20, 50, SIDE_W - 40, 90)
    pygame.draw.rect(screen, BG, hold_box, border_radius=8)
    if game.held:
        # dim the held piece when it can't be swapped this turn
        draw_mini_piece(screen, game.held, hold_box)
        if not game.can_hold:
            shade = pygame.Surface(hold_box.size, pygame.SRCALPHA)
            shade.fill((0, 0, 0, 140))
            screen.blit(shade, hold_box.topleft)

    # right panel: next pieces, then stats
    rx = BOARD_X + BOARD_W + 20
    draw_panel_label(screen, fonts.normal, "NEXT", rx, 20)
    for i, kind in enumerate(game.upcoming()):
        box = pygame.Rect(rx, 50 + i * 100, SIDE_W - 40, 90)
        pygame.draw.rect(screen, BG, box, border_radius=8)
        draw_mini_piece(screen, kind, box)

    sy = 50 + NEXT_COUNT * 100 + 20
    for label, value in (("SCORE", game.score), ("LINES", game.lines),
                         ("LEVEL", game.level + 1),
                         ("BEST", max(game.high_score, game.score))):
        draw_panel_label(screen, fonts.small, label, rx, sy)
        screen.blit(fonts.normal.render(str(value), True, TEXT), (rx, sy + 18))
        sy += 56

    # overlays
    if game.game_over or game.paused:
        overlay = pygame.Surface((BOARD_W, BOARD_H), pygame.SRCALPHA)
        overlay.fill((0, 0, 0, 170))
        screen.blit(overlay, (BOARD_X, 0))
        if game.game_over:
            title = "Game Over"
            lines = (["New High Score!"] if game.new_record else [])
            lines += ["Press R or Enter to restart", "O: overview    Esc: menu"]
        else:
            title = "Paused"
            pause_keys = bindings.keys("pause")
            lines = ([f"Press {key_label(pause_keys[0])} to resume"]
                     if pause_keys else [])
            lines += ["Esc for menu", "Up/Down + Enter to choose"]
        cx = BOARD_X + BOARD_W // 2
        blit_centered(screen, fonts.big.render(title, True, TEXT),
                      cx, BOARD_H // 2 - 50)
        for i, line in enumerate(lines):
            color = ACCENT if line == "New High Score!" else DIM
            blit_centered(screen, fonts.small.render(line, True, color),
                          cx, BOARD_H // 2 + 10 + i * 24)
        # the highlighted button follows the keyboard or the mouse (hovering
        # moves the highlight), exactly like the main menu
        for i, (label, _, rect) in enumerate(overlay_buttons(game)):
            focused = i == cursor
            pygame.draw.rect(screen, (34, 38, 50) if focused else BG, rect,
                             border_radius=8)
            pygame.draw.rect(screen, ACCENT if focused else (50, 54, 66), rect, 2,
                             border_radius=8)
            text = fonts.normal.render(label, True, TEXT if focused else DIM)
            screen.blit(text, text.get_rect(center=rect.center))


# --------------------------------------------------------------------------
# Post-game overview: stats and charts drawn with plain pygame primitives
# --------------------------------------------------------------------------
OV_CARDS_Y = (46, 94)
OV_CHART_SCORE = (20, 146, 600, 108)
OV_CHART_POINTS = (20, 262, 600, 138)   # points + lines cleared per 15 s
OV_CHART_HEIGHT = (20, 408, 296, 124)   # tallest block over time
OV_CHART_PIECES = (324, 408, 296, 124)
OV_BUCKET = 15                          # seconds per bar in the points chart
HEIGHT_NOW = ACCENT                     # tallest block right now
HEIGHT_PEAK = WARN                      # tallest block so far


def fmt_time(seconds):
    seconds = int(seconds)
    return f"{seconds // 60}:{seconds % 60:02d}"


def nice_ceil(v):
    """Round up to 1, 2 or 5 times a power of ten (for tidy axis labels)."""
    if v <= 0:
        return 1
    mag = 10 ** math.floor(math.log10(v))
    for m in (1, 2, 5, 10):
        if v <= m * mag:
            return m * mag
    return 10 * mag


def live_data(game):
    """The running game's numbers in the same shape the history file uses."""
    return {
        "score": game.score, "time": game.time, "lines": game.lines,
        "level": game.level + 1, "peak": game.peak_height, "pieces": game.pieces,
        "holds": game.holds, "best_clear": game.best_clear,
        "events": [(t, p, k, 1) for t, p, k in game.events],
        "heights": list(game.height_log),
        "piece_counts": dict(game.piece_counts),
        "clear_counts": list(game.clear_counts),
        "detail": True,
    }


def history_data(entry):
    """A saved game as overview data. Games saved by older versions have only
    the summary, so their charts are empty (detail False)."""
    detail = entry.get("detail")
    data = {k: entry[k] for k in ("score", "lines", "level", "peak", "pieces",
                                  "holds", "best_clear")}
    data["time"] = entry["time"]
    if detail:
        data.update(detail)
        data["detail"] = True
    else:
        data.update(events=[], heights=[(0.0, 0, 0)], detail=False,
                    piece_counts={kind: 0 for kind in SHAPES},
                    clear_counts=[0] * 5)
    return data


def build_overview(game):
    """Overview of the running game (pause screen or game over)."""
    return overview_from(live_data(game), over=game.game_over,
                         title="Game Over" if game.game_over else "Paused",
                         new_record=game.game_over and game.new_record,
                         best=max(game.high_score, game.score))


def build_history_overview(entry, best):
    """Overview of a saved game, opened from the History page."""
    note = ("Topped out" if entry["result"] == "topped out" else "Quit")
    return overview_from(history_data(entry), over=True, history=True,
                         title=format_when(entry["when"]), new_record=False,
                         best=best, note=note)


def overview_from(data, over, title, new_record, best, history=False, note=None):
    """Turn recorded numbers and events into everything the overview draws."""
    duration = max(data["time"], 1.0)
    events, heights = data["events"], data["heights"]

    # score after every scoring event -> sampled into a smooth-enough curve
    times = [e[0] for e in events]
    cumulative, total = [], 0
    for e in events:
        total += e[1]
        cumulative.append(total)
    curve = []
    samples = 200
    for i in range(samples + 1):
        t = duration * i / samples
        j = bisect_right(times, t) - 1
        curve.append((t, cumulative[j] if j >= 0 else 0))
    if data["detail"]:
        curve[-1] = (curve[-1][0], data["score"])  # end exactly on the final score

    # tallest block over time: current stack height and the peak so far
    log_times = [e[0] for e in heights]
    height_curve, peak_curve = [], []
    for i in range(samples + 1):
        t = duration * i / samples
        j = max(0, bisect_right(log_times, t) - 1)
        height_curve.append((t, heights[j][1]))
        peak_curve.append((t, heights[j][2]))

    # points gained per 15 s, split by where they came from (drops, then each
    # line-clear size), plus the number of lines cleared in each slice
    n = max(1, math.ceil(duration / OV_BUCKET))
    series = {kind: [0] * n for kind in STACK_KINDS}
    bucket_lines = [0] * n
    for t, points, kind, count in events:
        i = min(n - 1, int(t // OV_BUCKET))
        series.get(kind, series["drop"])[i] += points
        bucket_lines[i] += CLEAR_LINES.get(kind, 0) * count

    minutes = duration / 60
    known = data["detail"]
    return {
        "duration": duration,
        "curve": curve,
        "height_curve": height_curve,
        "peak_curve": peak_curve,
        "series": series,
        "bucket_lines": bucket_lines,
        "line_clears": list(data["clear_counts"]),
        "piece_counts": dict(data["piece_counts"]),
        "over": over,
        "history": history,
        "detail": known,
        "title": title,
        "new_record": new_record,
        "best": best,
        "note": note,
        "cards": [
            ("Score", f"{data['score']:,}"),
            ("Time", fmt_time(data["time"])),
            ("Lines", str(data["lines"])),
            ("Level", str(data["level"])),
            ("Pieces", str(data["pieces"])),
            ("Pieces/sec", f"{data['pieces'] / duration:.2f}"),
            ("Lines/min", f"{data['lines'] / minutes:.1f}"),
            ("Points/min", f"{data['score'] / minutes:,.0f}"),
            ("Best clear", f"{data['best_clear']:,}" if known else "-"),
            ("Holds", str(data["holds"]) if known else "-"),
        ],
    }


def overview_buttons(over, history=False, vs=False):
    """Buttons under the overview: after game over, on the pause screen, or
    (history) a lone Back button."""
    if history:
        specs = [("Back", "back")]
    elif vs and over:
        specs = [("Rematch", "rematch"), ("Board", "board"), ("Menu", "menu")]
    elif vs == "watch":                # the opponent paused: nothing to resume
        specs = [("Nudge", "nudge"), ("Settings", "settings"), ("Menu", "menu")]
    elif vs == "net":                  # online: no restarting (Menu leaves = forfeit)
        specs = [("Resume", "resume"), ("Settings", "settings"), ("Menu", "menu")]
    elif over:
        specs = [("Restart", "restart"), ("Board", "board"), ("Menu", "menu")]
    else:
        specs = [("Resume", "resume"), ("Restart", "restart"),
                 ("Settings", "settings"), ("Menu", "menu")]
    buttons = []
    step, width = (190, 170) if len(specs) <= 3 else (152, 140)
    for i, (label, action) in enumerate(specs):
        rect = pygame.Rect(0, 0, width, 34)
        rect.center = (WIDTH // 2 + round((i - (len(specs) - 1) / 2) * step), 562)
        buttons.append((label, action, rect))
    return buttons


def draw_chart_panel(screen, fonts, rect, title, note=""):
    pygame.draw.rect(screen, PANEL_BG, rect, border_radius=8)
    pygame.draw.rect(screen, (40, 44, 56), rect, 1, border_radius=8)
    screen.blit(fonts.small.render(title, True, TEXT), (rect.x + 10, rect.y + 6))
    if note:
        n = fonts.small.render(note, True, DIM)
        screen.blit(n, (rect.right - 10 - n.get_width(), rect.y + 6))


def draw_legend(screen, fonts, rect, items):
    """Colored squares with labels, right-aligned in the panel's title row."""
    lx = rect.right - 10
    for text, color in items:
        t = fonts.small.render(text, True, DIM)
        lx -= t.get_width()
        screen.blit(t, (lx, rect.y + 6))
        lx -= 14
        pygame.draw.rect(screen, color, (lx, rect.y + 10, 10, 10), border_radius=2)
        lx -= 10


def draw_axes(screen, fonts, plot, duration, y_max):
    """Gridlines, y labels (0 / half / max) and x labels (start / middle / end)."""
    for frac in (0, 0.5, 1):
        y = plot.bottom - frac * plot.h
        pygame.draw.line(screen, (34, 37, 48), (plot.x, y), (plot.right, y))
        label = fonts.small.render(f"{int(y_max * frac):,}", True, DIM)
        screen.blit(label, (plot.x - 6 - label.get_width(), y - label.get_height() // 2))
    for frac in (0, 0.5, 1):
        label = fonts.small.render(fmt_time(duration * frac), True, DIM)
        x = plot.x + frac * plot.w - label.get_width() * frac
        screen.blit(label, (x, plot.bottom + 2))


def draw_overview(screen, fonts, ov, cursor):
    if ov.get("vs"):
        return draw_vs_overview(screen, fonts, ov, cursor)
    screen.fill(BG)
    blit_centered(screen, fonts.menu.render(f"{ov['title']} - Overview", True, TEXT),
                  WIDTH // 2, 8)
    if ov["history"]:
        note = ((ov["note"], ACCENT) if ov["note"] == "Topped out" else (ov["note"], DIM))
    else:
        note = (("New high score!", ACCENT) if ov["new_record"]
                else (f"Best: {ov['best']:,}", DIM))
    n = fonts.small.render(note[0], True, note[1])
    screen.blit(n, (WIDTH - 20 - n.get_width(), 18))

    # stat cards, 6 per row
    for i, (label, value) in enumerate(ov["cards"]):
        rect = pygame.Rect(20 + (i % 6) * 101, OV_CARDS_Y[i // 6], 94, 44)
        pygame.draw.rect(screen, PANEL_BG, rect, border_radius=8)
        pygame.draw.rect(screen, (40, 44, 56), rect, 1, border_radius=8)
        screen.blit(fonts.small.render(label, True, DIM), (rect.x + 8, rect.y + 4))
        screen.blit(fonts.normal.render(value, True, TEXT), (rect.x + 8, rect.y + 20))

    duration = ov["duration"]

    if not ov["detail"]:
        rect = pygame.Rect(20, 146, 600, 386)
        draw_chart_panel(screen, fonts, rect, "Charts")
        blit_centered(screen, fonts.normal.render(
            "No chart data for this game.", True, TEXT), WIDTH // 2, 310)
        blit_centered(screen, fonts.small.render(
            "It was saved by an older version, which kept only the summary.",
            True, DIM), WIDTH // 2, 344)
        draw_overview_buttons(screen, fonts, ov, cursor)
        return

    # chart 1: score over time
    rect = pygame.Rect(OV_CHART_SCORE)
    draw_chart_panel(screen, fonts, rect, "Score over time")
    plot = pygame.Rect(rect.x + 56, rect.y + 28, rect.w - 56 - 16, rect.h - 28 - 22)
    top = nice_ceil(ov["curve"][-1][1])
    draw_axes(screen, fonts, plot, duration, top)
    pts = [(plot.x + t / duration * plot.w, plot.bottom - s / top * plot.h)
           for t, s in ov["curve"]]
    pygame.draw.polygon(screen, (26, 50, 38), pts + [(plot.right, plot.bottom),
                                                    (plot.x, plot.bottom)])
    pygame.draw.lines(screen, ACCENT, False, pts, 2)

    # chart 2: points per 15 s, stacked by where they came from. Each colour
    # is a line-clear size; the number above a bar is the lines cleared in it.
    rect = pygame.Rect(OV_CHART_POINTS)
    draw_chart_panel(screen, fonts, rect, f"Points per {OV_BUCKET}s",
                     "number above a bar = lines cleared")
    lx = rect.x + 10
    for kind in STACK_KINDS:
        label = STACK_LABELS[kind]
        if kind != "drop":
            label += f" {ov['line_clears'][CLEAR_LINES[kind]]}"
        pygame.draw.rect(screen, STACK_COLORS[kind], (lx, rect.y + 28, 10, 10),
                         border_radius=2)
        text = fonts.small.render(label, True, DIM)
        screen.blit(text, (lx + 14, rect.y + 24))
        lx += 14 + text.get_width() + 18
    plot = pygame.Rect(rect.x + 56, rect.y + 46, rect.w - 56 - 16, rect.h - 46 - 22)
    series = ov["series"]
    n = len(series["drop"])
    totals = [sum(series[k][i] for k in STACK_KINDS) for i in range(n)]
    top = nice_ceil(max(totals) / 0.8) if max(totals) else 1  # headroom for the numbers
    draw_axes(screen, fonts, plot, n * OV_BUCKET, top)
    bw = plot.w / n
    for i in range(n):
        x = plot.x + i * bw
        w = max(1, int(bw) - 1)
        y = plot.bottom
        for kind in STACK_KINDS:
            if series[kind][i]:
                h = max(1.0, series[kind][i] / top * plot.h)
                pygame.draw.rect(screen, STACK_COLORS[kind], (x, y - h, w, h))
                y -= h
        if ov["bucket_lines"][i]:
            text = fonts.small.render(str(ov["bucket_lines"][i]), True, TEXT)
            if text.get_width() <= bw - 2:   # skip the numbers when bars get thin
                screen.blit(text, (x + (w - text.get_width()) / 2, y - text.get_height()))

    # chart 3: tallest block over time (line 1 = floor row)
    rect = pygame.Rect(OV_CHART_HEIGHT)
    draw_chart_panel(screen, fonts, rect, "Tallest block")
    draw_legend(screen, fonts, rect, (("peak", HEIGHT_PEAK), ("now", HEIGHT_NOW)))
    plot = pygame.Rect(rect.x + 56, rect.y + 28, rect.w - 56 - 16, rect.h - 28 - 22)
    draw_axes(screen, fonts, plot, duration, ROWS)
    now = [(plot.x + t / duration * plot.w, plot.bottom - v / ROWS * plot.h)
           for t, v in ov["height_curve"]]
    peak = [(plot.x + t / duration * plot.w, plot.bottom - v / ROWS * plot.h)
            for t, v in ov["peak_curve"]]
    pygame.draw.polygon(screen, (26, 50, 38), now + [(plot.right, plot.bottom),
                                                    (plot.x, plot.bottom)])
    pygame.draw.lines(screen, HEIGHT_PEAK, False, peak, 1)
    pygame.draw.lines(screen, HEIGHT_NOW, False, now, 2)

    # chart 4: pieces placed, per tetromino
    rect = pygame.Rect(OV_CHART_PIECES)
    draw_chart_panel(screen, fonts, rect, "Pieces placed")
    plot = pygame.Rect(rect.x + 14, rect.y + 44, rect.w - 28, rect.h - 44 - 22)
    most = max(ov["piece_counts"].values()) or 1
    slot = plot.w / len(SHAPES)
    for i, kind in enumerate(SHAPES):
        count = ov["piece_counts"][kind]
        h = plot.h * count / most
        x = plot.x + i * slot + 6
        pygame.draw.rect(screen, COLORS[kind], (x, plot.bottom - h, slot - 12, h),
                         border_radius=3)
        c = fonts.small.render(str(count), True, TEXT)
        screen.blit(c, (x + (slot - 12 - c.get_width()) / 2, plot.bottom - h - 18))
        # the piece's real shape under its bar
        box = pygame.Rect(0, 0, int(slot), 20)
        box.center = (int(x + (slot - 12) / 2), plot.bottom + 12)
        draw_mini_piece(screen, kind, box, cs=8)

    draw_overview_buttons(screen, fonts, ov, cursor)


def draw_overview_buttons(screen, fonts, ov, cursor):
    for i, (label, _, rect) in enumerate(overview_buttons(ov["over"], ov["history"], ov.get("vs"))):
        focused = i == cursor
        pygame.draw.rect(screen, (34, 38, 50) if focused else BG, rect, border_radius=8)
        pygame.draw.rect(screen, ACCENT if focused else (50, 54, 66), rect,
                         2, border_radius=8)
        text = fonts.normal.render(label, True, TEXT if focused else DIM)
        screen.blit(text, text.get_rect(center=rect.center))


# --------------------------------------------------------------------------
# 2 player screens
# --------------------------------------------------------------------------
def vs_forfeit_rect():
    """The mouse way to give up an online match (also Esc, twice)."""
    rect = pygame.Rect(0, 0, 170, 32)
    rect.center = (VS_W // 2, 556)
    return rect


def vs_buttons(match):
    """Buttons on the finished-match card: [(label, action, rect)]. (Pausing
    shows the stats overview with Resume / Restart / Menu, like solo play.)"""
    if match.over:
        specs = [("Rematch", "rematch"), ("Stats", "stats"), ("Menu", "menu")]
        if match.net and match.session.closed:
            specs = specs[1:]            # nobody to rematch
    else:
        return []
    buttons = []
    for i, (label, action) in enumerate(specs):
        rect = pygame.Rect(0, 0, 200, 40)
        rect.center = (VS_W // 2, 330 + i * 46)
        buttons.append((label, action, rect))
    return buttons


def vs_hint(bindings, prefix):
    """'A D move   S soft   W Q rotate   Space drop   E hold' for one player.
    prefix is "p1_" / "p2_" (or "" for the solo keys used against the computer)."""
    def k(name):
        keys = bindings.keys(f"{prefix}{name}")
        return key_label(keys[0]) if keys else "-"
    return (f"{k('left')} {k('right')} move    {k('soft')} soft    "
            f"{k('cw')} {k('ccw')} rotate    {k('hard')} drop    {k('hold')} hold")


def keyboard_layout():
    """A cropped keyboard: (key, label, x, y, width) in key units."""
    k = pygame
    keys = []
    for row, (start, letters) in enumerate(((1.5, "qwertyuiop"), (1.75, "asdfghjkl"))):
        for n, ch in enumerate(letters):
            keys.append((getattr(k, f"K_{ch}"), ch.upper(), start + n, row, 1))
    keys.append((k.K_SEMICOLON, ";", 10.75, 1, 1))
    keys.append((k.K_LSHIFT, "Shift", 0, 2, 2.25))
    for n, (key, label) in enumerate(((k.K_z, "Z"), (k.K_x, "X"), (k.K_c, "C"), (k.K_v, "V"),
                                      (k.K_b, "B"), (k.K_n, "N"), (k.K_m, "M"),
                                      (k.K_COMMA, ","), (k.K_PERIOD, "."), (k.K_SLASH, "/"))):
        keys.append((key, label, 2.25 + n, 2, 1))
    keys.append((k.K_RSHIFT, "Shift", 12.25, 2, 2.75))
    keys.append((k.K_RETURN, "Enter", 11.75, 1, 2.25))
    keys += [(k.K_LCTRL, "Ctrl", 0, 3, 1.75), (k.K_LALT, "Alt", 1.75, 3, 1.25),
             (k.K_SPACE, "Space", 3.0, 3, 7.0), (k.K_RALT, "Alt", 10.0, 3, 1.0),
             (k.K_RCTRL, "Ctrl", 11.0, 3, 1.75),
             (k.K_UP, "^", 16.5, 2, 1), (k.K_LEFT, "<", 15.5, 3, 1),
             (k.K_DOWN, "v", 16.5, 3, 1), (k.K_RIGHT, ">", 17.5, 3, 1)]
    return keys


KEY_ACTION_LABELS = (("left", "L"), ("right", "R"), ("soft", "Dn"), ("cw", "Rot"),
                     ("ccw", "Rot-"), ("hard", "Drop"), ("hold", "Hold"))


def key_assignments(match, bindings):
    """{key: [(label, player colour)]} for every board a person plays."""
    out = {}
    for i in match.humans:
        prefix = "" if match.solo_keys else f"p{i + 1}_"
        for name, label in KEY_ACTION_LABELS:
            for key in bindings.keys(prefix + name):
                out.setdefault(key, []).append((label, i))
    return out


_KEY_CAP_FONT = []


def key_cap_font():
    if not _KEY_CAP_FONT:
        _KEY_CAP_FONT.append(pygame.font.SysFont("arial", 12, bold=True))
    return _KEY_CAP_FONT[0]


def draw_keyboard(screen, fonts, x0, y0, assigned, unit=40):
    """Draw the cropped keyboard with each player's keys filled in their colour.
    Returns the assigned keys that aren't on this keyboard."""
    shown = set()
    for key, label, kx, ky, kw in keyboard_layout():
        rect = pygame.Rect(round(x0 + kx * unit), y0 + ky * 44, round(kw * unit) - 4, 38)
        users = assigned.get(key)
        if users:
            shown.add(key)
            color = VS_COLORS[users[0][1]]
            pygame.draw.rect(screen, color, rect, border_radius=6)
            text = users[0][0] if len(users) == 1 else "*"
            # two lines: which key it is (small, on top) and what it does (below)
            tiny = key_cap_font()
            cap = tiny.render(label, True, (14, 16, 22))
            screen.blit(cap, cap.get_rect(midtop=(rect.centerx, rect.y + 3)))
            surf = fonts.small.render(text, True, (14, 16, 22))
            screen.blit(surf, surf.get_rect(midbottom=(rect.centerx, rect.bottom - 2)))
            continue
        else:
            pygame.draw.rect(screen, (28, 31, 40), rect, border_radius=6)
            pygame.draw.rect(screen, (50, 54, 66), rect, 1, border_radius=6)
            surf = fonts.small.render(label, True, (84, 88, 100))
        screen.blit(surf, surf.get_rect(center=rect.center))
    return [k for k in assigned if k not in shown]


def vs_ready_buttons(match):
    """[(label, board index, rect)]: one Ready button per person playing."""
    boards = [i for i in match.humans if not (match.net and i == 1)]
    out = []
    for n, i in enumerate(boards):
        rect = pygame.Rect(0, 0, 230, 44)
        rect.center = (VS_W // 2 + round((n - (len(boards) - 1) / 2) * 250), 438)
        out.append((f"{match.label(i)}: Ready", i, rect))
    return out


def vs_pause_rect():
    rect = pygame.Rect(0, 0, 170, 32)
    rect.center = (VS_W // 2, 516)
    return rect


def draw_ready_screen(screen, fonts, match, bindings):
    """Before every match: your keys on a keyboard, and a ready check."""
    cx = VS_W // 2
    shade = pygame.Surface((VS_W, HEIGHT), pygame.SRCALPHA)
    shade.fill((0, 0, 0, 170))
    screen.blit(shade, (0, 0))
    card = pygame.Rect(0, 0, 880, 552)
    card.center = (cx, HEIGHT // 2)
    pygame.draw.rect(screen, (14, 16, 22), card, border_radius=14)
    pygame.draw.rect(screen, (50, 54, 66), card, 2, border_radius=14)
    blit_centered(screen, fonts.big.render("Get ready", True, TEXT), cx, card.y + 14)
    blit_centered(screen, fonts.small.render(
        "Everyone presses their hard drop key (or clicks Ready), then a 3 second countdown starts.",
        True, DIM), cx, card.y + 70)
    assigned = key_assignments(match, bindings)
    unit = 40
    x0 = cx - round(18.5 * unit) // 2
    extra = draw_keyboard(screen, fonts, x0, card.y + 104, assigned, unit)
    y = card.y + 290
    hs = match.humans
    for i in hs:
        if match.net and i == 1:
            continue
        prefix = "" if match.solo_keys else f"p{i + 1}_"
        blit_centered(screen, fonts.small.render(
            f"{match.label(i)}:  " + vs_hint(bindings, prefix), True, VS_COLORS[i]), cx, y)
        y += 24
    rl = fit_text(fonts.small, rules_summary(match.rules), VS_W - 80)
    blit_centered(screen, fonts.small.render(rl, True, DIM if match.rules == RULE_DEFAULTS else WARN),
                  cx, 396)
    if extra:
        names = ", ".join(key_label(k) for k in extra)
        blit_centered(screen, fonts.small.render(f"Also bound (not on this layout): {names}",
                                                 True, DIM), cx, y)
    for label, i, rect in vs_ready_buttons(match):
        done = match.ready[i]
        pygame.draw.rect(screen, (30, 60, 40) if done else (34, 38, 50), rect, border_radius=8)
        pygame.draw.rect(screen, (90, 200, 120) if done else VS_COLORS[i], rect, 2,
                         border_radius=8)
        text = fonts.normal.render("READY!" if done else label, True,
                                   (150, 235, 170) if done else TEXT)
        screen.blit(text, text.get_rect(center=rect.center))
    waiting_on = [match.label(i) for i in (0, 1) if not match.ready[i]]
    status = (f"Waiting for {' and '.join(waiting_on)}..." if waiting_on else "Starting...")
    blit_centered(screen, fonts.small.render(status, True, WARN), cx, card.y + 478)
    blit_centered(screen, fonts.small.render("Esc: leave", True, DIM), cx, card.y + 514)


def draw_vs_board(screen, game, x0):
    for x in range(COLS):
        for y in range(ROWS):
            color = GRID_A if (x + y) % 2 == 0 else GRID_B
            pygame.draw.rect(screen, color, (x0 + x * CELL, y * CELL, CELL, CELL))
    for y, row in enumerate(game.board):
        for x, color in enumerate(row):
            if color:
                draw_block(screen, color, x0 + x * CELL, y * CELL)
    if not game.game_over:
        p = game.piece
        gy = game.ghost_y()
        for cx, cy in p.cells:
            rect = pygame.Rect(x0 + (p.x + cx) * CELL + 2, (gy + cy) * CELL + 2,
                               CELL - 4, CELL - 4)
            pygame.draw.rect(screen, COLORS[p.kind], rect, 2, border_radius=5)
        for cx, cy in p.cells:
            if p.y + cy >= 0:
                draw_block(screen, COLORS[p.kind], x0 + (p.x + cx) * CELL,
                           (p.y + cy) * CELL)
    pygame.draw.rect(screen, (50, 54, 66), (x0, 0, BOARD_W, BOARD_H), 2)


def draw_vs(screen, match, bindings, fonts, cursor=0):
    screen.fill(PANEL_BG)
    for i, game in enumerate(match.players):
        slot, color = VS_SLOTS[i], VS_COLORS[i]
        draw_vs_board(screen, game, slot["board"])

        # incoming garbage: one red segment per queued row, filling from the floor
        pygame.draw.rect(screen, BG, (slot["meter"], 0, VS_METER_W, BOARD_H))
        if game.pending:
            h = min(game.pending, ROWS) * CELL
            pygame.draw.rect(screen, DANGER,
                             (slot["meter"], BOARD_H - h, VS_METER_W, h))

        # hold column: name, hold box, stats
        hx = slot["hold"]
        if match.net:
            words = [fit_text(fonts.small, match.names[i].upper(), VS_PANEL_W)]
        else:
            words = match.names[i].split(" ", 1) if match.levels[i] else [match.names[i]]  # "CPU HARD" -> two lines
        screen.blit(fonts.small.render(words[0], True, color), (hx, 0))
        if len(words) > 1:
            screen.blit(fonts.small.render(fit_text(fonts.small, words[1], VS_PANEL_W),
                                           True, color), (hx, 16))
        draw_panel_label(screen, fonts.small, "HOLD", hx, 34)
        box = pygame.Rect(hx, 56, VS_PANEL_W, 80)
        pygame.draw.rect(screen, BG, box, border_radius=8)
        if game.held:
            draw_mini_piece(screen, game.held, box, cs=18)
            if not game.can_hold:
                shade = pygame.Surface(box.size, pygame.SRCALPHA)
                shade.fill((0, 0, 0, 140))
                screen.blit(shade, box.topleft)
        sy = 152
        for label, value in (("SCORE", f"{game.score:,}"), ("LINES", game.lines),
                             ("SENT", game.sent), ("RECEIVED", game.received)):
            draw_panel_label(screen, fonts.small, label, hx, sy)
            screen.blit(fonts.normal.render(str(value), True, TEXT), (hx, sy + 18))
            sy += 52
        if match.net:
            left = match.pauses_left() if i == 0 else match.opp_pauses
            draw_panel_label(screen, fonts.small, "PAUSES", hx, sy)
            screen.blit(fonts.normal.render(f"{left} / {NET_PAUSE_MAX}", True, TEXT),
                        (hx, sy + 18))
            if i == 1:                   # the opponent's connection quality
                ms = match.session.ping_ms()
                quality = ping_quality(ms)
                color = DIM if match.session.ping_waiting() else PING_COLORS[quality]
                draw_panel_label(screen, fonts.small, "PING", hx, sy + 52)
                text = "--" if ms is None else f"{ms:.0f} ms"
                screen.blit(fonts.normal.render(text, True, color), (hx, sy + 70))
                pygame.draw.circle(screen, color, (hx + 6, sy + 106), 5)
                word = "..." if match.session.ping_waiting() else quality.upper()
                if ms is None and not match.session.ping_waiting():
                    word = "LAG"
                screen.blit(fonts.small.render(word, True, color), (hx + 16, sy + 97))

        # next column: the next pieces, and what is waiting to land
        nx = slot["next"]
        draw_panel_label(screen, fonts.small, "NEXT", nx, 34)
        for k, kind in enumerate(game.upcoming()):
            nbox = pygame.Rect(nx, 56 + k * 90, VS_PANEL_W, 80)
            pygame.draw.rect(screen, BG, nbox, border_radius=8)
            draw_mini_piece(screen, kind, nbox, cs=18)
        draw_panel_label(screen, fonts.small, "INCOMING", nx, 246)
        screen.blit(fonts.normal.render(str(game.pending), True,
                                        DANGER if game.pending else DIM), (nx, 264))

    cx = VS_W // 2
    if not match.over and not match.before_start:
        rect = vs_pause_rect()
        label = (f"Pause ({match.pauses_left()})" if match.net else "Pause")
        pygame.draw.rect(screen, BG, rect, border_radius=8)
        pygame.draw.rect(screen, (50, 54, 66), rect, 2, border_radius=8)
        text = fonts.small.render(label, True, DIM)
        screen.blit(text, text.get_rect(center=rect.center))
    if match.net and not match.over:
        rect = vs_forfeit_rect()
        armed = time.monotonic() < match.forfeit_until
        pygame.draw.rect(screen, (64, 26, 32) if armed else BG, rect, border_radius=8)
        pygame.draw.rect(screen, DANGER if armed else (50, 54, 66), rect, 2, border_radius=8)
        label = fonts.small.render("Click again to forfeit" if armed else "Forfeit",
                                   True, TEXT if armed else DIM)
        screen.blit(label, label.get_rect(center=rect.center))
    if match.waiting and not match.over:
        draw_ready_screen(screen, fonts, match, bindings)
    elif match.start_in > 0 and not match.paused:
        shade = pygame.Surface((VS_W, HEIGHT), pygame.SRCALPHA)
        shade.fill((0, 0, 0, 150))
        screen.blit(shade, (0, 0))
        blit_centered(screen, fonts.title.render(
            str(math.ceil(match.start_in)), True, TEXT), cx, 330)
        blit_centered(screen, fonts.small.render("Get ready...", True, DIM), cx, 430)
    elif match.resume_in > 0 and not match.over:
        shade = pygame.Surface((VS_W, HEIGHT), pygame.SRCALPHA)
        shade.fill((0, 0, 0, 150))
        screen.blit(shade, (0, 0))
        blit_centered(screen, fonts.title.render(
            str(math.ceil(match.resume_in)), True, TEXT), cx, 330)
        blit_centered(screen, fonts.small.render("Resuming...", True, DIM), cx, 430)
    elif match.net and match.paused and match.pause_by == 1 and not match.over:
        panel = pygame.Rect(0, 0, 380, 170)
        panel.center = (cx, 300)
        pygame.draw.rect(screen, (14, 16, 22), panel, border_radius=14)
        pygame.draw.rect(screen, (50, 54, 66), panel, 2, border_radius=14)
        blit_centered(screen, fonts.normal.render(
            fit_text(fonts.normal, f"{match.names[1]} paused", 350), True, VS_COLORS[1]),
            cx, 238)
        blit_centered(screen, fonts.small.render(
            f"They have {match.opp_pauses} pause{'s' if match.opp_pauses != 1 else ''} left",
            True, DIM), cx, 280)
        blit_centered(screen, fonts.small.render(
            "A 3 second countdown follows when they resume.", True, DIM), cx, 306)
    if match.over:
        shade = pygame.Surface((VS_W, HEIGHT), pygame.SRCALPHA)
        shade.fill((0, 0, 0, 170))
        screen.blit(shade, (0, 0))
        title = match.winner_text
        color = VS_COLORS[match.winner - 1] if match.winner else TEXT
        lines = ["R: rematch    Esc: menu"]
        panel = pygame.Rect(0, 0, 360, 330)     # a solid card so the text never
        panel.center = (cx, 300)                # lands on the side panels behind it
        pygame.draw.rect(screen, (14, 16, 22), panel, border_radius=14)
        pygame.draw.rect(screen, (50, 54, 66), panel, 2, border_radius=14)
        blit_centered(screen, fonts.big.render(fit_text(fonts.big, title, 330), True, color),
                      cx, 160)
        if match.net:
            if match.rematch_me:
                lines = [f"Waiting for {match.names[1]}..."]
            elif match.rematch_opp:
                lines = [f"{match.names[1]} wants a rematch"]
            elif match.session.closed:
                lines = ["Opponent disconnected"]
        for i, line in enumerate(lines):
            blit_centered(screen, fonts.small.render(line, True, DIM), cx, 256 + i * 24)
        for i, (label, _, rect) in enumerate(vs_buttons(match)):
            focused = i == cursor
            pygame.draw.rect(screen, (34, 38, 50) if focused else BG, rect, border_radius=8)
            pygame.draw.rect(screen, ACCENT if focused else (50, 54, 66), rect, 2,
                             border_radius=8)
            text = fonts.normal.render(label, True, TEXT if focused else DIM)
            screen.blit(text, text.get_rect(center=rect.center))


VS_STAT_ROWS = (
    ("Score", "score", True), ("Lines", "lines", True), ("Pieces", "pieces", True),
    ("Lines sent", "sent", True), ("Garbage taken", "received", False),
    ("Garbage blocked", "blocked", True), ("Best clear", "best_clear", True),
    ("Holds", "holds", None),
)


def build_vs_overview(entry, history=False, paused=False):
    """Overview of a finished match (live, or opened from History), or of a
    match in progress (paused)."""
    vs = entry["vs"]
    a, b = vs["players"]
    duration = max(vs["duration"], 1.0)
    rows = []
    for label, key, higher_better in VS_STAT_ROWS:
        va, vb = a[key], b[key]
        better = 0
        if higher_better is not None and va != vb:
            better = 1 if (va > vb) == higher_better else 2
        rows.append((label, f"{va:,}", f"{vb:,}", better))
    def pair(label, va, vb, fmt, higher=True):
        better = 0 if va == vb else (1 if (va > vb) == higher else 2)
        rows.append((label, fmt(va), fmt(vb), better))

    pair("Pieces/sec", a["pieces"] / duration, b["pieces"] / duration, lambda v: f"{v:.2f}")
    minutes = duration / 60
    pair("Lines/min", a["lines"] / minutes, b["lines"] / minutes, lambda v: f"{v:.1f}")
    pair("Points/min", a["score"] / minutes, b["score"] / minutes, lambda v: f"{v:,.0f}")
    extra = a.get("clear_counts") is not None and b.get("clear_counts") is not None
    if extra:
        pair("Level", a["level"], b["level"], str)
        for n, label in ((1, "Singles"), (2, "Doubles"), (3, "Triples"), (4, "Tetrises")):
            pair(label, a["clear_counts"][n], b["clear_counts"][n], str)
        pair("Tallest block", a["peak"], b["peak"], str, higher=False)
    else:
        for label in ("Level", "Singles", "Doubles", "Triples", "Tetrises", "Tallest block"):
            rows.append((label, "-", "-", 0))
    winner = vs["winner"]
    ai = vs.get("ai")
    left = vs.get("ai_left")
    names = ((f"CPU {AI_LEVELS[left]['label']}" if left else "You"),
             f"CPU {AI_LEVELS[ai]['label']}") if ai else ("Player 1", "Player 2")
    if vs.get("names"):
        names = tuple(vs["names"])
    online = bool(vs.get("online")) and bool(vs.get("names"))
    if online:
        names = ("You", names[1])        # the first column is always me
    if paused == "watch":
        note = f"{vs['names'][1] if vs.get('names') else 'Opponent'} paused"
    elif paused:
        note = "Match in progress"
    elif not winner:
        note = "Draw"
    elif online:
        note = f"You won" if winner == 1 else f"{names[1]} won"
    elif vs.get("names"):
        note = f"{names[winner - 1]} won"
    elif left:
        note = f"{names[winner - 1]} wins"
    elif ai:
        note = "You win" if winner == 1 else "CPU wins"
    else:
        note = f"Player {winner} wins"
    banner = None
    if online and not paused:            # a clear verdict, in the title
        banner = (("You won!", ACCENT) if winner == 1 else ("You lost", (235, 90, 90))
                  if winner == 2 else ("Draw", DIM))
        if history:
            note = format_when(entry["when"])
        else:
            note = f"vs {names[1]}"
    return {
        "vs": True, "over": not paused, "history": history, "detail": True,
        "title": (banner[0] if banner else "Paused" if paused else
                  format_when(entry["when"]) if history else "Match"),
        **({"title_color": banner[1], "banner": True} if banner else {}),
        "note": note, "winner": winner, "rows": rows, "players": [a, b], "names": names,
        "duration": duration, "new_record": False, "best": 0,
    }


def draw_curves(screen, plot, curves, y_max):
    for curve, color in zip(curves, VS_COLORS):
        n = len(curve)
        pts = [(plot.x + i / (n - 1) * plot.w, plot.bottom - min(v, y_max) / y_max * plot.h)
               for i, v in enumerate(curve)]
        pygame.draw.lines(screen, color, False, pts, 2)


def draw_vs_overview(screen, fonts, ov, cursor):
    screen.fill(BG)
    if ov.get("title_color"):   # (paused online matches and online results)
        blit_centered(screen, fonts.menu.render(fit_text(fonts.menu, ov["title"], 400), True,
                                                ov["title_color"]), WIDTH // 2, 8)
    else:
        blit_centered(screen, fonts.menu.render(f"{ov['title']} - Overview", True, TEXT),
                      WIDTH // 2, 8)
    winner = ov["winner"]
    n = fonts.small.render(ov["note"], True, VS_COLORS[winner - 1] if winner else DIM)
    screen.blit(n, (WIDTH - 20 - n.get_width(), 18))

    # stat table: two columns, the better value of each row in accent colour
    rect = pygame.Rect(20, 46, 600, 206)
    draw_chart_panel(screen, fonts, rect, "")
    half = (len(ov["rows"]) + 1) // 2
    for block in range(2):                       # two side-by-side blocks of rows
        bx = rect.x + block * 300
        cols = (bx + 212, bx + 288)
        for i, x in enumerate(cols):
            h = fonts.small.render(fit_text(fonts.small, ov["names"][i].upper(), (116, 70)[i]),
                                   True, VS_COLORS[i])
            screen.blit(h, (x - h.get_width(), rect.y + 6))
        for r, (label, va, vb, better) in enumerate(ov["rows"][block * half:(block + 1) * half]):
            y = rect.y + 30 + r * 19
            screen.blit(fonts.small.render(label, True, DIM), (bx + 12, y))
            for i, (text, x) in enumerate(zip((va, vb), cols)):
                surf = fonts.small.render(text, True, ACCENT if better == i + 1 else TEXT)
                screen.blit(surf, (x - surf.get_width(), y))
    pygame.draw.line(screen, (40, 44, 56), (rect.x + 300, rect.y + 8), (rect.x + 300, rect.bottom - 8))

    duration = ov["duration"]
    legend = ((ov["names"][1], VS_COLORS[1]), (ov["names"][0], VS_COLORS[0]))

    rect = pygame.Rect(20, 262, 600, 138)
    draw_chart_panel(screen, fonts, rect, "Score over time")
    draw_legend(screen, fonts, rect, legend)
    plot = pygame.Rect(rect.x + 56, rect.y + 28, rect.w - 56 - 16, rect.h - 28 - 22)
    curves = [p["score_curve"] for p in ov["players"]]
    top = nice_ceil(max(max(c) for c in curves))
    draw_axes(screen, fonts, plot, duration, top)
    draw_curves(screen, plot, curves, top)

    rect = pygame.Rect(20, 408, 600, 124)
    draw_chart_panel(screen, fonts, rect, "Tallest block")
    draw_legend(screen, fonts, rect, legend)
    plot = pygame.Rect(rect.x + 56, rect.y + 28, rect.w - 56 - 16, rect.h - 28 - 22)
    draw_axes(screen, fonts, plot, duration, ROWS)
    draw_curves(screen, plot, [p["height_curve"] for p in ov["players"]], ROWS)

    draw_overview_buttons(screen, fonts, ov, cursor)


# --------------------------------------------------------------------------
# Boss screen: procedurally generated fake code editor
# --------------------------------------------------------------------------
C_KW = (197, 134, 192)
C_FN = (220, 220, 170)
C_STR = (206, 145, 120)
C_NUM = (181, 206, 168)
C_CMT = (106, 153, 85)
C_VAR = (156, 220, 254)
C_PLAIN = (212, 212, 212)
C_CLS = (78, 201, 176)

VERBS = ["load", "parse", "update", "compute", "merge", "filter", "validate",
         "render", "fetch", "normalize", "build", "resolve", "sync", "dispatch"]
NOUNS = ["config", "buffer", "records", "session", "payload", "index", "batch",
         "report", "matrix", "cache", "node", "handler", "queue", "schema", "token"]
SUFFIXES = ["list", "map", "count", "total", "id", "path"]
CLASS_TAILS = ["Manager", "Handler", "Parser", "Loader", "Builder", "Worker"]
MODULES = ["os", "sys", "json", "math", "re", "time", "random", "itertools",
           "collections", "pathlib", "logging", "typing"]
COMMENTS = ["TODO: handle edge cases", "normalize before comparing",
            "retry on transient failure", "cache result for next pass",
            "skip empty entries", "keep ordering stable", "fall back to defaults",
            "validate input first"]
EXCEPTIONS = ["ValueError", "KeyError", "OSError", "TypeError"]


def _kw(s): return (s, C_KW)
def _fn(s): return (s, C_FN)
def _v(s): return (s, C_VAR)
def _st(s): return (s, C_STR)
def _n(s): return (s, C_NUM)
def _c(s): return (s, C_CMT)
def _p(s): return (s, C_PLAIN)
def _cls(s): return (s, C_CLS)


class CodeGenerator:
    """Generates an endless stream of plausible-looking Python.
    Each line is (indent_level, [(text, colour), ...])."""

    def __init__(self):
        self.rng = random.Random()
        self.scope = []
        self.funcs = []              # functions "defined so far", called again later
        self.in_method = False

    def noun(self):
        return self.rng.choice(NOUNS)

    def var(self):
        if self.scope and self.rng.random() < 0.7:
            return self.rng.choice(self.scope)
        return self.noun()

    def new_var(self):
        name = self.noun() if self.rng.random() < 0.5 else f"{self.noun()}_{self.rng.choice(SUFFIXES)}"
        if name not in self.scope:
            self.scope.append(name)
        return name

    def func_name(self):
        return f"{self.rng.choice(VERBS)}_{self.noun()}"

    def call_name(self):
        """Usually something that was defined earlier, like real code."""
        if self.funcs and self.rng.random() < 0.6:
            return self.rng.choice(self.funcs)
        return self.func_name()

    def type_name(self):
        return self.rng.choice(["str", "int", "float", "bool", "list", "dict", "bytes"])

    def expr(self, depth=0):
        r = self.rng.random()
        if r < 0.22:
            return [_v(self.var())]
        if r < 0.45 and depth < 2:
            args = [_v(self.var())]
            if self.rng.random() < 0.5:
                args += [_p(", ")] + self.expr(depth + 1)
            return [_fn(self.call_name()), _p("(")] + args + [_p(")")]
        if r < 0.55:
            return [_n(str(self.rng.choice([0, 1, 2, 10, 42, 100, 255, 1024])))]
        if r < 0.60:
            return [_st(f'f"{{{self.var()}}} {self.noun()}"')]
        if r < 0.65:
            return [_st(f'"{self.noun()}"')]
        if r < 0.75:
            return [_fn("len"), _p("("), _v(self.var()), _p(")")]
        if r < 0.87:
            return [_v(self.var()), _p(self.rng.choice([" + ", " - ", " * "])),
                    _n(str(self.rng.randint(1, 64)))]
        if r < 0.94:
            return [_p("["), _v("x"), _kw(" for "), _v("x"), _kw(" in "),
                    _v(self.var()), _kw(" if "), _v("x"), _p("]")]
        return [_p("{"), _st(f'"{self.noun()}"'), _p(": ")] + self.expr(depth + 1) + [_p("}")]

    def cond(self):
        r = self.rng.random()
        if r < 0.3:
            return [_kw("not "), _v(self.var())]
        if r < 0.6:
            return [_v(self.var()), _p(self.rng.choice([" > ", " < ", " == ", " != ", " >= "])),
                    _n(str(self.rng.randint(0, 100)))]
        if r < 0.8:
            return [_v(self.var()), _kw(" is not "), _kw("None")]
        return [_fn("len"), _p("("), _v(self.var()), _p(") > "), _n("0")]

    def block(self, ind, depth, lo, hi):
        out = []
        for _ in range(self.rng.randint(lo, hi)):
            out += self.stmt(ind, depth)
        return out

    def stmt_extra(self, ind, depth):
        """Less common statements: with, while, f-strings, attribute assignment."""
        r = self.rng.random()
        if r < 0.3 and depth < 2:
            out = [(ind, [_kw("with "), _fn("open"), _p("("), _v(self.var()), _p(") "), _kw("as "),
                          _v("f"), _p(":")])]
            saved = list(self.scope)
            self.scope.append("f")
            out += self.block(ind + 1, depth + 1, 1, 2)
            self.scope = saved
            return out
        if r < 0.5 and depth < 2:
            q = self.var()
            out = [(ind, [_kw("while "), _v(q), _p(":")]),
                   (ind + 1, [_v(self.new_var()), _p(" = "), _v(q), _p(".pop()")])]
            return out + self.block(ind + 1, depth + 1, 1, 2)
        if r < 0.75 and self.in_method:
            return [(ind, [_kw("self"), _p("."), _v(self.noun()), _p(" = ")] + self.expr(1))]
        if r < 0.9:
            return [(ind, [_v(self.new_var()), _p(" = "),
                           _st(f'f"{{{self.var()}}}: {{{self.var()}}}"')])]
        return [(ind, [_kw("if not "), _v(self.var()), _p(":")]),
                (ind + 1, [_kw("return "), _kw("None")])] if ind > 0 else \
               [(ind, [_v(self.new_var()), _p(" = "), _kw("None")])]

    def stmt(self, ind, depth):
        if self.rng.random() < 0.16:
            return self.stmt_extra(ind, depth)
        r = self.rng.random()
        out = []
        if r < 0.30:
            out.append((ind, [_v(self.new_var()), _p(" = ")] + self.expr()))
        elif r < 0.42:
            out.append((ind, [_v(self.var()), _p(".append(")] + self.expr(1) + [_p(")")]))
        elif r < 0.50:
            out.append((ind, [_c("# " + self.rng.choice(COMMENTS))]))
        elif r < 0.58:
            out.append((ind, [_v(self.var()), _p(self.rng.choice([" += ", " -= "])),
                              _n(str(self.rng.randint(1, 9)))]))
        elif r < 0.72 and depth < 2:
            item = self.rng.choice(["item", "row", "entry", "node", "key"])
            out.append((ind, [_kw("for "), _v(item), _kw(" in "), _v(self.var()), _p(":")]))
            saved = list(self.scope)
            self.scope.append(item)
            out += self.block(ind + 1, depth + 1, 1, 3)
            self.scope = saved
        elif r < 0.84 and depth < 2:
            out.append((ind, [_kw("if ")] + self.cond() + [_p(":")]))
            out += self.block(ind + 1, depth + 1, 1, 3)
            if self.rng.random() < 0.5:
                out.append((ind, [_kw("else"), _p(":")]))
                out += self.block(ind + 1, depth + 1, 1, 2)
        elif r < 0.92 and depth < 2:
            out.append((ind, [_kw("try"), _p(":")]))
            out += self.block(ind + 1, depth + 1, 1, 2)
            out.append((ind, [_kw("except "), _cls(self.rng.choice(EXCEPTIONS)), _p(":")]))
            out.append((ind + 1, [_fn("log"), _p("("), _st(f'"failed: {self.noun()}"'), _p(")")]))
        else:
            out.append((ind, [_fn(self.func_name()), _p("(")] + self.expr(1) + [_p(")")]))
        return out

    def function(self, ind, in_class=False, init=False):
        self.scope = []
        self.in_method = in_class
        names = [self.new_var() for _ in range(self.rng.randint(1, 3))]
        hints = self.rng.random() < 0.5
        lines = []
        static = in_class and not init and self.rng.random() < 0.2
        if static:
            lines.append((ind, [_p("@"), _fn("staticmethod")]))
        name = "__init__" if init else self.func_name()
        toks = [_kw("def "), _fn(name), _p("(")]
        first = True
        if in_class and not static:
            toks.append(_kw("self"))
            first = False
        for n in names:
            if not first:
                toks.append(_p(", "))
            first = False
            toks.append(_v(n))
            if hints:
                toks += [_p(": "), _cls(self.type_name())]
        if hints and not init:
            toks += [_p(") -> "), _cls(self.type_name()), _p(":")]
        else:
            toks.append(_p("):"))
        lines.append((ind, toks))
        if not init and self.rng.random() < 0.5:
            doc = f"{self.rng.choice(VERBS).capitalize()} the {self.noun()} and return the result."
            lines.append((ind + 1, [_st(f'"""{doc}"""')]))
        if init:
            for n in names:
                lines.append((ind + 1, [_kw("self"), _p("."), _v(n), _p(" = "), _v(n)]))
            lines += self.block(ind + 1, 1, 0, 2)
        else:
            lines += self.block(ind + 1, 0, 3, 6)
            lines.append((ind + 1, [_kw("return ")] + self.expr(1)))
            if not in_class:
                self.funcs.append(name)
                del self.funcs[:-14]
        lines.append((0, []))
        self.in_method = False
        return lines

    def klass(self):
        name = self.noun().capitalize() + self.rng.choice(CLASS_TAILS)
        if self.rng.random() < 0.3:             # a dataclass
            lines = [(0, [_p("@"), _fn("dataclass")]), (0, [_kw("class "), _cls(name), _p(":")]),
                     (1, [_st(f'"""A {self.noun()} record."""')])]
            for _ in range(self.rng.randint(2, 4)):
                typ = self.type_name()
                default = {"str": '""', "int": "0", "float": "0.0", "bool": "False"}.get(typ)
                lines.append((1, [_v(self.noun()), _p(": "), _cls(typ)] +
                              ([_p(" = "), _st(default) if default and default[0] == '"' else _n(default)]
                               if default else [])))
            lines.append((0, []))
            lines += self.function(1, True)
            return lines
        lines = [(0, [_kw("class "), _cls(name), _p(":")]),
                 (1, [_st(f'"""Wraps the {self.noun()} lifecycle."""')]),
                 (0, [])]
        lines += self.function(1, True, init=True)
        for _ in range(self.rng.randint(1, 3)):
            lines += self.function(1, True)
        return lines

    def header(self):
        lines = []
        for m in self.rng.sample(MODULES, self.rng.randint(3, 5)):
            if self.rng.random() < 0.6:
                lines.append((0, [_kw("import "), _cls(m)]))
            else:
                lines.append((0, [_kw("from "), _cls(m), _kw(" import "), _v(self.noun())]))
        if self.rng.random() < 0.4:
            lines.append((0, [_kw("from "), _cls("dataclasses"), _kw(" import "), _v("dataclass")]))
        lines += [(0, []), (0, [])]
        return lines

    def chunk(self):
        body = self.klass() if self.rng.random() < 0.3 else self.function(0)
        return body + [(0, [])]


PY_KEYWORDS = frozenset((
    "def", "class", "return", "if", "elif", "else", "for", "in", "not", "is", "None", "True",
    "False", "import", "from", "as", "while", "with", "try", "except", "finally", "raise",
    "and", "or", "lambda", "pass", "break", "continue", "yield", "assert", "del", "global",
    "async", "await"))
PY_BUILTINS = ("print", "len", "range", "open", "str", "int", "float", "list", "dict", "set",
               "tuple", "enumerate", "zip", "sorted", "isinstance", "super", "self")
_TOKEN_RE = re.compile(r"(#.*)|(f?\"[^\"]*\"?|f?'[^']*'?)|(\b\d+(?:\.\d+)?\b)|([A-Za-z_]\w*)|(\s+)|(.)")

# VS Code "Dark+" colours
VS_TITLE, VS_ACTIVITY, VS_SIDE = (60, 60, 60), (51, 51, 51), (37, 37, 38)
VS_EDITOR, VS_TAB_IDLE, VS_STATUS = (30, 30, 30), (45, 45, 45), (0, 122, 204)
VS_TEXT, VS_DIM, VS_LINE_HL, VS_LIST_SEL = (204, 204, 204), (133, 133, 133), (40, 40, 40), (55, 55, 61)
VS_BORDER = (24, 24, 24)
C_TYPE = C_CLS
C_DECO = (220, 220, 170)


def colorize(text, kind="py"):
    """Syntax colours for one line: [(text, colour), ...] covering all of it."""
    if kind == "md":
        stripped = text.lstrip()
        if stripped.startswith("#"):
            return [(text, (86, 156, 214))]
        if stripped.startswith(("- ", "* ")):
            return [(text[:len(text) - len(stripped) + 2], (86, 156, 214)),
                    (text[len(text) - len(stripped) + 2:], C_PLAIN)]
        return [(text, C_PLAIN)]
    if kind == "txt":
        m_ = re.match(r"^([\w.\-]+)(==|>=|<=|~=)?([\w.\-]*)(.*)$", text)
        if m_ and m_.group(2):
            return [(m_.group(1), C_VAR), (m_.group(2), C_PLAIN), (m_.group(3), C_NUM),
                    (m_.group(4), C_PLAIN)]
        return [(text, C_PLAIN)]
    out = []
    prev_word = ""
    stripped = text.lstrip()
    for m_ in _TOKEN_RE.finditer(text):
        comment, string, number, word, space, other = m_.groups()
        tok = m_.group(0)
        if comment:
            color = C_CMT
        elif string:
            color = C_STR
        elif number:
            color = C_NUM
        elif word:
            nxt = text[m_.end():m_.end() + 1]
            if word in PY_KEYWORDS:
                color = C_KW
            elif prev_word in ("class", "import", "from", "as") or (
                    prev_word == "@" and stripped.startswith("@")):
                color = C_CLS if prev_word != "@" else C_DECO
            elif prev_word == "def" or nxt == "(":
                color = C_FN
            elif word[:1].isupper() and word not in ("None",):
                color = C_TYPE
            elif word in ("str", "int", "float", "bool", "list", "dict", "bytes", "set", "tuple"):
                color = C_TYPE
            elif word == "self":
                color = C_KW
            else:
                color = C_VAR
        else:
            color = C_PLAIN
        if word:
            prev_word = word
        elif tok == "@":
            prev_word = "@"
        elif not space:
            prev_word = ""
        out.append((tok, color))
    return out


def plain_lines(kind, rng, count):
    """Generated non-code files: a requirements list or a README."""
    if kind == "txt":
        pkgs = ["requests", "numpy", "pygame", "pytest", "flask", "pandas", "click", "rich",
                "pydantic", "httpx", "black", "mypy"]
        rng.shuffle(pkgs)
        return [f"{p}=={rng.randint(1, 3)}.{rng.randint(0, 20)}.{rng.randint(0, 9)}"
                for p in pkgs[:max(4, count // 4)]]
    words = ("service", "config", "pipeline", "worker", "cache", "queue", "parser", "report",
             "module", "handler", "install", "usage", "testing", "options")
    out = ["# " + rng.choice(words).title() + " " + rng.choice(words).title(), ""]
    for _ in range(max(2, count // 6)):
        out.append("## " + rng.choice(words).title())
        out.append("")
        out.append(" ".join(rng.choice(words) for _ in range(rng.randint(8, 14))).capitalize() + ".")
        for _ in range(rng.randint(1, 3)):
            out.append("- " + " ".join(rng.choice(words) for _ in range(rng.randint(2, 5))))
        out.append("")
    return out


class EditorTab:
    """One open file: its text, cursor, highlight, undo history and the stream of
    generated code that hackertyping types out of."""

    def __init__(self, name, folder="src", kind="py", prefill=True):
        self.name, self.folder, self.kind = name, folder, kind
        self.dirty = False
        self.gen = CodeGenerator()
        rng = self.gen.rng
        if kind == "py":
            lines = self.gen.header() if prefill else []
            while len(lines) < (random.randint(36, 40) if prefill else 0) + 80:
                lines += self.gen.chunk()
            texts = ["    " * ind + "".join(t for t, _ in toks) for ind, toks in lines]
        else:
            texts = plain_lines(kind, rng, 40)
        written = random.randint(36, 40) if prefill and kind == "py" else (len(texts) if prefill else 0)
        written = min(written, len(texts))
        self.buf = [[t, None] for t in texts[:written]] if prefill else []
        self.buf.append(["", None])
        rest = texts[written:]
        self.pending = "".join(t + "\n" for t in rest)
        self.caret = (len(self.buf) - 1, 0)
        self.top = None                    # first visible line (set on the first draw)
        self.sel = None                    # (anchor, head), each (line, col)
        self.dragging = False
        self.undo, self.redo = [], []
        self.last_kind, self.run = None, 0
        self.popup = None                  # IntelliSense list (real typing mode)
        self.layout = {"top": 0, "lh": 18, "rows": 20, "x0": 64, "y0": 70, "y1": 580}
        self.cache = {}

    # -- the text ---------------------------------------------------------------
    def text(self, i):
        return self.buf[i][0]

    def tokens(self, i):
        entry = self.buf[i]
        if entry[1] is None:
            entry[1] = colorize(entry[0], self.kind)
        return entry[1]

    def set_text(self, i, text):
        self.buf[i] = [text, None]

    def refill(self):
        while len(self.pending) < 200:
            if self.kind == "py":
                lines = self.gen.chunk()
                self.pending += "".join("    " * ind + "".join(t for t, _ in toks) + "\n"
                                        for ind, toks in lines)
            else:
                self.pending += "".join(l + "\n" for l in plain_lines(self.kind, self.gen.rng, 20))

    def fill_to(self, n):
        """Before anything is typed, pull generated lines in until the file has n lines."""
        if self.dirty or self.caret != (len(self.buf) - 1, 0) or self.text(-1):
            return
        while len(self.buf) - 1 < n:
            self.refill()
            line, _, self.pending = self.pending.partition("\n")
            self.buf.insert(len(self.buf) - 1, [line, None])
        self.caret = (len(self.buf) - 1, 0)

    def ensure_visible(self):
        if self.top is None:
            return
        rows, line = self.layout["rows"], self.caret[0]
        if line < self.top:
            self.top = line
        elif line >= self.top + rows - 2:
            self.top = max(0, line - rows + 3)

    # -- undo -------------------------------------------------------------------
    def begin_edit(self, kind):
        """Remember the state before a change (runs of typing share one undo step)."""
        self.dirty = True
        self.redo = []
        if kind == "type" and self.last_kind == "type" and self.run < 25:
            self.run += 1
            return
        self.undo.append((list(self.buf), self.caret, self.pending))
        del self.undo[:-300]
        self.last_kind, self.run = kind, 0

    def do_undo(self):
        if self.undo:
            self.redo.append((list(self.buf), self.caret, self.pending))
            self.buf, self.caret, self.pending = self.undo.pop()
            self.sel, self.last_kind, self.popup = None, None, None
            self.ensure_visible()

    def do_redo(self):
        if self.redo:
            self.undo.append((list(self.buf), self.caret, self.pending))
            self.buf, self.caret, self.pending = self.redo.pop()
            self.sel, self.last_kind, self.popup = None, None, None
            self.ensure_visible()

    # -- typing and deleting ----------------------------------------------------
    def type_keys(self):
        """Hackertype: replace any highlight, then type one more generated character."""
        self.begin_edit("type")
        self.delete_selection(record=False)
        self.refill()
        ch, self.pending = self.pending[0], self.pending[1:]
        line, col = self.caret
        text = self.text(line)
        if ch == "\n":
            indent = len(self.pending) - len(self.pending.lstrip(" "))   # auto-indent
            self.pending = self.pending[indent:]
            self.set_text(line, text[:col])
            self.buf.insert(line + 1, [" " * indent + text[col:], None])
            self.caret = (line + 1, indent)
        else:
            self.set_text(line, text[:col] + ch + text[col:])
            self.caret = (line, col + 1)
        self.dragging = False
        self.ensure_visible()

    def insert_text(self, s, kind="type"):
        """Real typing / paste: put text at the cursor (replacing a highlight)."""
        self.begin_edit(kind)
        self.delete_selection(record=False)
        line, col = self.caret
        text = self.text(line)
        parts = s.split("\n")
        if len(parts) == 1:
            self.set_text(line, text[:col] + s + text[col:])
            self.caret = (line, col + len(s))
        else:
            tail = text[col:]
            self.set_text(line, text[:col] + parts[0])
            mid = [[p, None] for p in parts[1:-1]]
            self.buf[line + 1:line + 1] = mid + [[parts[-1] + tail, None]]
            self.caret = (line + len(parts) - 1, len(parts[-1]))
        self.dragging = False
        self.ensure_visible()

    PAIRS = {"(": ")", "[": "]", "{": "}", '"': '"', "'": "'"}

    def type_char(self, ch):
        """A key typed for real: auto-closing brackets and quotes, like VS Code."""
        line, col = self.caret
        text = self.text(line)
        nxt = text[col:col + 1]
        if not self.sel_range():
            if ch in ")]}\"'" and nxt == ch:           # type over the closing one
                self.caret = (line, col + 1)
                return
            if ch in self.PAIRS and (nxt == "" or nxt.isspace() or nxt in ")]}"):
                prev = text[col - 1:col]
                if ch in "\"'" and (prev.isalnum() or prev == ch):
                    pass
                else:
                    self.insert_text(ch + self.PAIRS[ch])
                    self.caret = (line, col + 1)
                    return
        self.insert_text(ch)

    def newline(self):
        line, col = self.caret
        text = self.text(line)
        before = text[:col]
        indent = len(before) - len(before.lstrip(" "))
        extra = 4 if before.rstrip().endswith((":", "(", "[", "{")) else 0
        after = text[col:]
        if before.rstrip().endswith(("(", "[", "{")) and after[:1] in (")", "]", "}"):
            self.insert_text("\n" + " " * (indent + extra) + "\n" + " " * indent)
            self.caret = (line + 1, indent + extra)
            return
        self.insert_text("\n" + " " * (indent + extra))

    def tab(self):
        col = self.caret[1]
        self.insert_text(" " * (4 - col % 4))

    def delete_selection(self, record=True):
        rng = self.sel_range()
        self.sel = None
        if not rng:
            return False
        if record:
            self.begin_edit("delete")
        (l1, c1), (l2, c2) = rng
        first, last = self.text(l1), self.text(l2)
        self.set_text(l1, first[:c1] + last[c2:])
        del self.buf[l1 + 1:l2 + 1]
        self.caret = (l1, c1)
        return True

    @staticmethod
    def _kind(ch):
        return 0 if (ch.isalnum() or ch == "_") else 1 if ch.isspace() else 2

    def backspace(self, word=False):
        self.dragging = False
        if self.delete_selection():
            self.ensure_visible()
            return
        line, col = self.caret
        text = self.text(line)
        if col > 0:
            self.begin_edit("delete")
            start = col - 1
            if word:
                while start > 0 and text[start - 1].isspace():
                    start -= 1
                if start > 0:
                    k = self._kind(text[start - 1])
                    while start > 0 and self._kind(text[start - 1]) == k and k != 1:
                        start -= 1
            elif text[col - 1] in self.PAIRS and text[col:col + 1] == self.PAIRS[text[col - 1]]:
                col += 1                                   # delete an empty pair together
            self.set_text(line, text[:start] + text[col:])
            self.caret = (line, start)
        elif line > 0:                                     # join with the line above
            self.begin_edit("delete")
            above = self.text(line - 1)
            self.set_text(line - 1, above + text)
            del self.buf[line]
            self.caret = (line - 1, len(above))
        self.ensure_visible()

    def delete(self, word=False):
        self.dragging = False
        if self.delete_selection():
            self.ensure_visible()
            return
        line, col = self.caret
        text = self.text(line)
        if col < len(text):
            self.begin_edit("delete")
            end = col + 1
            if word:
                while end < len(text) and text[end].isspace():
                    end += 1
                k = self._kind(text[end - 1]) if end == col + 1 else (
                    self._kind(text[end]) if end < len(text) else 1)
                end = max(end, col + 1)
                while end < len(text) and self._kind(text[end]) == k and k != 1:
                    end += 1
            self.set_text(line, text[:col] + text[end:])
        elif line + 1 < len(self.buf):                     # join the next line up
            self.begin_edit("delete")
            self.set_text(line, text + self.text(line + 1))
            del self.buf[line + 1]
        self.ensure_visible()

    # -- cursor movement (real typing mode) ----------------------------------
    def move(self, key, shift=False, ctrl=False):
        line, col = self.caret
        n = len(self.buf)
        text = self.text(line)
        rows = self.layout["rows"]
        if key == pygame.K_LEFT:
            if ctrl:
                i = col
                while i > 0 and text[i - 1].isspace():
                    i -= 1
                k = self._kind(text[i - 1]) if i > 0 else 1
                while i > 0 and self._kind(text[i - 1]) == k and k != 1:
                    i -= 1
                if col == 0 and line > 0:
                    line, i = line - 1, len(self.text(line - 1))
                line, col = line, i
            elif col > 0:
                col -= 1
            elif line > 0:
                line, col = line - 1, len(self.text(line - 1))
        elif key == pygame.K_RIGHT:
            if ctrl:
                i = col
                while i < len(text) and text[i].isspace():
                    i += 1
                k = self._kind(text[i]) if i < len(text) else 1
                while i < len(text) and self._kind(text[i]) == k and k != 1:
                    i += 1
                if col == len(text) and line + 1 < n:
                    line, i = line + 1, 0
                col = i
            elif col < len(text):
                col += 1
            elif line + 1 < n:
                line, col = line + 1, 0
        elif key == pygame.K_UP:
            if line > 0:
                line -= 1
                col = min(col, len(self.text(line)))
        elif key == pygame.K_DOWN:
            if line + 1 < n:
                line += 1
                col = min(col, len(self.text(line)))
        elif key == pygame.K_HOME:
            if ctrl:
                line, col = 0, 0
            else:
                first = len(text) - len(text.lstrip(" "))
                col = first if col != first else 0
        elif key == pygame.K_END:
            if ctrl:
                line = n - 1
            col = len(self.text(line))
        elif key == pygame.K_PAGEUP:
            line = max(0, line - rows + 2)
            col = min(col, len(self.text(line)))
        elif key == pygame.K_PAGEDOWN:
            line = min(n - 1, line + rows - 2)
            col = min(col, len(self.text(line)))
        old = self.caret
        self.caret = (line, col)
        if shift:
            anchor = self.sel[0] if self.sel else old
            self.sel = (anchor, self.caret)
        else:
            self.sel = None
        self.ensure_visible()

    # -- IntelliSense ----------------------------------------------------------
    def update_popup(self):
        """Suggest words from this file (and Python) that continue what you typed."""
        line, col = self.caret
        text = self.text(line)
        i = col
        while i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
            i -= 1
        prefix = text[i:col]
        if len(prefix) < 2 or self.sel_range():
            self.popup = None
            return
        counts = {}
        for entry in self.buf:
            for w in re.findall(r"[A-Za-z_]\w*", entry[0]):
                if w.startswith(prefix) and w != prefix:
                    counts[w] = counts.get(w, 0) + 1
        for w in tuple(PY_KEYWORDS) + PY_BUILTINS:
            if w.startswith(prefix) and w != prefix:
                counts.setdefault(w, 0)
        items = sorted(counts, key=lambda w: (-counts[w], len(w), w))[:8]
        self.popup = {"items": items, "idx": 0, "prefix": prefix} if items else None

    def accept_popup(self):
        pop = self.popup
        if not pop:
            return False
        word = pop["items"][pop["idx"]]
        line, col = self.caret
        text = self.text(line)
        start = col - len(pop["prefix"])
        self.begin_edit("type")
        self.set_text(line, text[:start] + word + text[col:])
        self.caret = (line, start + len(word))
        self.popup = None
        return True

    # -- text geometry (shared by drawing and the mouse) ---------------------
    def col_at(self, text, x, font):
        """Character boundary nearest to pixel x."""
        target = x - self.layout["x0"]
        prev = 0
        for c in range(1, len(text) + 1):
            w = font.size(text[:c])[0]
            if w >= target:
                return c if w - target < target - prev else c - 1
            prev = w
        return len(text)

    def line_at(self, y):
        lay = self.layout
        if y < lay["y0"] or y >= lay["y1"]:
            return None
        i = lay["top"] + (y - lay["y0"]) // lay["lh"]
        return i if lay["top"] <= i < len(self.buf) else None

    @staticmethod
    def word_bounds(text, col):
        if not text:
            return 0, 0

        def cls(ch):
            return 0 if (ch.isalnum() or ch == "_") else 1 if ch.isspace() else 2

        c = min(col, len(text) - 1)
        kind = cls(text[c])
        same = lambda ch: cls(ch) == kind and (kind != 2 or ch == text[c])
        a, b = c, c + 1
        while a > 0 and same(text[a - 1]):
            a -= 1
        while b < len(text) and same(text[b]):
            b += 1
        return a, b

    def sel_range(self):
        if not self.sel or self.sel[0] == self.sel[1]:
            return None
        a, b = self.sel
        return (a, b) if a <= b else (b, a)

    def selected_text(self):
        rng = self.sel_range()
        if not rng:
            return ""
        (l1, c1), (l2, c2) = rng
        if l1 == l2:
            return self.text(l1)[c1:c2]
        out = [self.text(l1)[c1:]] + [self.text(i) for i in range(l1 + 1, l2)] + [self.text(l2)[:c2]]
        return "\n".join(out)

    def sel_count(self):
        return len(self.selected_text())

    def select_all(self):
        last = len(self.buf) - 1
        self.sel = ((0, 0), (last, len(self.text(last))))
        self.caret = self.sel[1]
        self.dragging = False

    def mouse_down(self, pos, font):
        x, y = pos
        i = self.line_at(y)
        self.popup = None
        if i is None:
            self.sel, self.dragging = None, False
            return
        text = self.text(i)
        col = self.col_at(text, x, font)
        now = pygame.time.get_ticks()
        last_t, last_pos, count = self.last_click
        if now - last_t < 400 and abs(x - last_pos[0]) < 5 and abs(y - last_pos[1]) < 5:
            count = count % 3 + 1
        else:
            count = 1
        self.last_click = (now, pos, count)
        if count == 1:
            self.sel, self.dragging = ((i, col), (i, col)), True
            self.caret = (i, col)
        elif count == 2:
            a, b = self.word_bounds(text, col)
            self.sel, self.dragging = ((i, a), (i, b)), False
            self.caret = (i, b)
        else:
            self.sel, self.dragging = ((i, 0), (i, len(text))), False
            self.caret = (i, len(text))

    last_click = (-10000, (0, 0), 0)

    def mouse_move(self, pos, font):
        if not (self.dragging and self.sel):
            return
        lay = self.layout
        x, y = pos
        i = lay["top"] + (y - lay["y0"]) // lay["lh"]
        i = max(lay["top"], min(i, len(self.buf) - 1, lay["top"] + lay["rows"]))
        head = (i, self.col_at(self.text(i), x, font))
        self.sel = (self.sel[0], head)
        self.caret = head

    def mouse_up(self):
        self.dragging = False
        if self.sel and self.sel[0] == self.sel[1]:
            self.sel = None  # a plain click leaves nothing highlighted

    def scroll_by(self, lines):
        rows = self.layout["rows"]
        base = 0 if self.top is None else self.top
        self.top = max(0, min(max(0, len(self.buf) - rows + 3), base + lines))


class FakeEditor:
    """A VS Code lookalike: title bar with menus, activity bar, Explorer, tabs
    (Ctrl+N new file, Ctrl+W close, Ctrl+Tab next), breadcrumbs, minimap, status bar.

    Nothing moves on its own. In hackertype mode every key press types one more
    character of generated code at the cursor; in real-typing mode (the "Typing
    mode" key) it is an actual editor with auto-indent, auto-closing brackets,
    arrow keys, undo/redo, copy/paste and a word-completion popup.
    """

    TITLE_H, ACTIVITY_W, TAB_H, CRUMB_H, STATUS_H = 30, 44, 34, 22, 22
    SIDE_W, GUTTER, MINIMAP_W, SCROLL_W = 160, 54, 64, 10
    REPEAT_DELAY, REPEAT_EVERY = 0.4, 0.04     # held Backspace / Delete

    FILES = (("src", "dir", None),
             ("main.py", "file", "src"), ("utils.py", "file", "src"), ("config.py", "file", "src"),
             ("models.py", "file", "src"),
             ("tests", "dir", None), ("test_main.py", "file", "tests"),
             ("README.md", "file", ""), ("requirements.txt", "file", ""))
    MENUS = (("File", (("New File", "Ctrl+N", "new"), ("Open File...", "Ctrl+O", None),
                       ("Save", "Ctrl+S", "save"), ("Close Editor", "Ctrl+W", "close"),
                       ("Exit", "", None))),
             ("Edit", (("Undo", "Ctrl+Z", "undo"), ("Redo", "Ctrl+Y", "redo"),
                       ("Cut", "Ctrl+X", "cut"), ("Copy", "Ctrl+C", "copy"),
                       ("Paste", "Ctrl+V", "paste"))),
             ("Selection", (("Select All", "Ctrl+A", "all"),)),
             ("View", (("Explorer", "Ctrl+B", "sidebar"),)),
             ("Go", (("Go to File...", "Ctrl+P", None),)),
             ("Run", (("Start Debugging", "F5", None),)),
             ("Terminal", (("New Terminal", "Ctrl+`", None),)),
             ("Help", (("Welcome", "", None),)))

    def __init__(self, font):
        self.font = font
        self.ui = pygame.font.SysFont("segoeui,helveticaneue,arial,dejavusans", 12)
        self.ui_bold = pygame.font.SysFont("segoeui,helveticaneue,arial,dejavusans", 12, bold=True)
        self.small = pygame.font.SysFont("segoeui,helveticaneue,arial,dejavusans", 11)
        self.tabs = [EditorTab("main.py", "src", "py")]
        self.active = 0
        self.sidebar = True
        self.folders = {"src": True, "tests": True}
        self.typing = False          # real typing (True) or hackertype (False)
        self.menu = None             # name of the open dropdown
        self.hover = None
        self.clip = ""
        self.untitled = 0
        self.t = 0
        self.hold = {}
        self.caption = ""
        self.last_tab_click = (-10000, None)
        self.rects = {}
        self.panel = None            # None = automatic (tall windows), else True / False
        self._w, self._h = 640, 600
        self.term = ["PS C:\\Users\\dev\\project> python -m pytest -q", "",
                     "..........................                                 [100%]",
                     f"26 passed in {random.randint(2, 9) / 10 + 0.1:.2f}s", "",
                     "PS C:\\Users\\dev\\project> git status",
                     "On branch main", "Your branch is up to date with 'origin/main'.", "",
                     "nothing to commit, working tree clean", "",
                     "PS C:\\Users\\dev\\project> "]

    @property
    def tab(self):
        return self.tabs[self.active]

    # compatibility with the older single-editor API
    @property
    def sel(self):
        return self.tab.sel

    @property
    def caret(self):
        return self.tab.caret

    @property
    def buf(self):
        return self.tab.buf

    @property
    def pending(self):
        return self.tab.pending

    @property
    def top(self):
        return self.tab.top

    def text(self, i):
        return self.tab.text(i)

    def tick(self, dt_ms):
        self.t += dt_ms  # drives the cursor blink

    def type_keys(self):
        self.tab.type_keys()

    def backspace(self, word=False):
        self.tab.backspace(word)
        if self.typing:
            self.tab.update_popup()

    def delete(self, word=False):
        self.tab.delete(word)

    def select_all(self):
        self.tab.select_all()

    def hold_delete(self, dt, backspace_down, delete_down, word=False):
        """Held Backspace / Delete repeat (typing never does)."""
        for name, down, action in (("bs", backspace_down, self.backspace),
                                   ("del", delete_down, self.delete)):
            if not down:
                self.hold.pop(name, None)
                continue
            before = self.hold.get(name, 0.0)
            now = before + dt
            self.hold[name] = now
            if now >= self.REPEAT_DELAY:
                n = int((now - self.REPEAT_DELAY) / self.REPEAT_EVERY) - (
                    int((before - self.REPEAT_DELAY) / self.REPEAT_EVERY)
                    if before >= self.REPEAT_DELAY else -1)
                for _ in range(max(0, n)):
                    action(word)

    # -- files and tabs ----------------------------------------------------------
    def open_file(self, name, folder):
        for i, tb in enumerate(self.tabs):
            if tb.name == name:
                self.active = i
                return
        kind = "md" if name.endswith(".md") else "txt" if name.endswith(".txt") else "py"
        self.tabs.append(EditorTab(name, folder, kind))
        self.active = len(self.tabs) - 1

    def new_file(self):
        self.untitled += 1
        self.tabs.append(EditorTab(f"Untitled-{self.untitled}", "", "py", prefill=False))
        self.tabs[-1].kind = "txt"
        self.active = len(self.tabs) - 1

    def close_tab(self, i=None):
        i = self.active if i is None else i
        if len(self.tabs) == 1:                 # closing the last one leaves the welcome page
            self.tabs[0] = EditorTab("main.py", "src", "py")
            return
        del self.tabs[i]
        self.active = min(self.active if i > self.active else max(0, self.active - (1 if i <= self.active else 0)),
                          len(self.tabs) - 1)

    def next_tab(self, step=1):
        self.active = (self.active + step) % len(self.tabs)

    def run_command(self, name):
        tb = self.tab
        if name == "new":
            self.new_file()
        elif name == "save":
            tb.dirty = False
        elif name == "close":
            self.close_tab()
        elif name == "undo":
            tb.do_undo()
        elif name == "redo":
            tb.do_redo()
        elif name == "copy":
            self.clip = tb.selected_text() or self.clip
        elif name == "cut":
            if tb.sel_range():
                self.clip = tb.selected_text()
                tb.delete_selection()
        elif name == "paste":
            if self.clip:
                tb.insert_text(self.clip, "paste")
        elif name == "all":
            tb.select_all()
        elif name == "sidebar":
            self.sidebar = not self.sidebar
        self.menu = None

    # -- keyboard ---------------------------------------------------------------
    def key(self, key, uni, mods):
        """One key press while the editor is up (the App handles the exit keys)."""
        K = pygame
        ctrl, shift = bool(mods & K.KMOD_CTRL), bool(mods & K.KMOD_SHIFT)
        tb = self.tab
        if key == K.K_ESCAPE and self.menu:
            self.menu = None
            return
        self.menu = None
        if ctrl:
            names = {K.K_n: "new", K.K_w: "close", K.K_s: "save", K.K_b: "sidebar",
                     K.K_a: "all", K.K_c: "copy", K.K_x: "cut", K.K_v: "paste", K.K_y: "redo"}
            if key == K.K_z:
                self.run_command("redo" if shift else "undo")
            elif key in names:
                self.run_command(names[key])
            elif key in (K.K_TAB, K.K_PAGEDOWN, K.K_PAGEUP):
                self.next_tab(-1 if (shift and key == K.K_TAB) or key == K.K_PAGEUP else 1)
            elif K.K_1 <= key <= K.K_9:
                self.active = min(len(self.tabs) - 1, key - K.K_1)
            elif key == K.K_j:
                self.panel = not (self.panel_height(self._h) > 0)
            elif key in (K.K_BACKSPACE, K.K_DELETE):
                (self.backspace if key == K.K_BACKSPACE else self.delete)(True)
            elif self.typing and key in (K.K_LEFT, K.K_RIGHT, K.K_HOME, K.K_END):
                tb.move(key, shift, True)
            return
        if key == K.K_BACKSPACE:
            self.backspace(False)
            return
        if key == K.K_DELETE:
            self.delete(False)
            return
        nav = (K.K_UP, K.K_DOWN, K.K_LEFT, K.K_RIGHT, K.K_HOME, K.K_END, K.K_PAGEUP, K.K_PAGEDOWN)
        if key in nav and not (self.typing and tb.popup and key in (K.K_UP, K.K_DOWN)):
            tb.move(key, shift)                  # arrows etc. move the cursor in both modes
            tb.popup = None
            return
        if not self.typing:                      # hackertype: any other key types one character
            if key == K.K_ESCAPE or K.K_F1 <= key <= K.K_F12 or key in (
                    K.K_INSERT, K.K_PRINT, K.K_PAUSE, K.K_NUMLOCK, K.K_SCROLLOCK, K.K_LGUI, K.K_RGUI,
                    K.K_MENU):
                return
            tb.type_keys()
            return
        pop = tb.popup
        if key in (K.K_UP, K.K_DOWN) and pop:
            pop["idx"] = (pop["idx"] + (1 if key == K.K_DOWN else -1)) % len(pop["items"])
        elif key == K.K_ESCAPE:
            tb.popup = None
        elif key in (K.K_UP, K.K_DOWN, K.K_LEFT, K.K_RIGHT, K.K_HOME, K.K_END,
                     K.K_PAGEUP, K.K_PAGEDOWN):
            tb.move(key, shift)
            tb.popup = None
        elif key in (K.K_RETURN, K.K_KP_ENTER):
            if not tb.accept_popup():
                tb.newline()
        elif key == K.K_TAB:
            if not tb.accept_popup():
                tb.tab()
        elif uni and uni.isprintable():
            tb.type_char(uni)
            tb.update_popup()

    # -- layout --------------------------------------------------------------------
    def side_w(self, w):
        return (self.SIDE_W if w < 900 else 230) if self.sidebar else 0

    def panel_height(self, h):
        """The bottom panel (terminal) shows on tall windows; Ctrl+J toggles it."""
        want = (h >= 700) if self.panel is None else self.panel
        return min(190, h // 4) if want and h >= 420 else 0

    def layout(self, w, h):
        side = self.side_w(w)
        ex = self.ACTIVITY_W + side
        mm = (self.MINIMAP_W if w < 900 else 100) if w >= 520 else 0
        top = self.TITLE_H + self.TAB_H + self.CRUMB_H
        ph = self.panel_height(h)
        return {"side": side, "ex": ex, "mm": mm, "top": top, "ph": ph,
                "ew": w - ex - mm - self.SCROLL_W, "eh": h - top - self.STATUS_H - ph}

    def tab_rects(self, w):
        lay = self.layout(w, 600)
        x = self.ACTIVITY_W + lay["side"]
        avail = w - x
        widths = [max(80, self.ui.size(tb.name)[0] + 62) for tb in self.tabs]
        total = sum(widths)
        if total > avail:
            widths = [max(60, int(wd * avail / total)) for wd in widths]
        rects = []
        for wd in widths:
            rects.append(pygame.Rect(x, self.TITLE_H, wd, self.TAB_H))
            x += wd
        return rects

    def menu_rects(self):
        rects, x = [], 36
        for name, _ in self.MENUS:
            wd = self.ui.size(name)[0] + 16
            rects.append(pygame.Rect(x, 0, wd, self.TITLE_H))
            x += wd
        return rects

    def dropdown_rect(self, w):
        for (name, items), r_ in zip(self.MENUS, self.menu_rects()):
            if name == self.menu:
                return pygame.Rect(r_.x, self.TITLE_H, 230, 8 + 24 * len(items)), items
        return None, ()

    def sidebar_rows(self, w=None):
        sw = self.side_w(self._w if w is None else w) or self.SIDE_W
        rows, y = [], self.TITLE_H + 58
        for name, kind, folder in self.FILES:
            if kind == "dir":
                rows.append((pygame.Rect(self.ACTIVITY_W, y, sw, 22), name, "dir", None))
                y += 22
            elif folder == "" or self.folders.get(folder, True):
                rows.append((pygame.Rect(self.ACTIVITY_W, y, sw, 22), name, "file", folder))
                y += 22
        return rows

    # -- mouse ---------------------------------------------------------------------
    def mouse_down(self, pos, button=1, w=640, h=600):
        x, y = pos
        K = pygame
        # open dropdown first
        drop, items = self.dropdown_rect(w)
        if self.menu:
            if drop and drop.collidepoint(pos):
                idx = (y - drop.y - 4) // 24
                if 0 <= idx < len(items) and items[idx][2]:
                    self.run_command(items[idx][2])
                    return
                return
            self.menu = None
        if y < self.TITLE_H:
            for (name, _), r_ in zip(self.MENUS, self.menu_rects()):
                if r_.collidepoint(pos):
                    self.menu = None if self.menu == name else name
            return
        if x < self.ACTIVITY_W and y < self.TITLE_H + 46 + 8:
            if y >= self.TITLE_H:
                self.sidebar = not self.sidebar
            return
        lay = self.layout(w, h)
        if self.sidebar and x < self.ACTIVITY_W + lay["side"]:
            for r_, name, kind, folder in self.sidebar_rows(w):
                if r_.collidepoint(pos):
                    if kind == "dir":
                        self.folders[name] = not self.folders.get(name, True)
                    else:
                        self.open_file(name, folder)
                    return
            return
        if self.TITLE_H <= y < self.TITLE_H + self.TAB_H and x >= self.ACTIVITY_W + lay["side"]:
            now = K.time.get_ticks()
            for i, r_ in enumerate(self.tab_rects(w)):
                if r_.collidepoint(pos):
                    close_box = K.Rect(r_.right - 24, r_.y + 8, 18, 18)
                    if button == 2 or close_box.collidepoint(pos):
                        self.close_tab(i)
                    else:
                        self.active = i
                    return
            last_t, _ = self.last_tab_click
            if now - last_t < 400:                       # double-click on the empty bar
                self.new_file()
            self.last_tab_click = (now, pos)
            return
        # editor area
        if lay["top"] <= y < lay["top"] + lay["eh"]:
            mm_x = w - lay["mm"] - self.SCROLL_W
            if x >= mm_x:                  # click the minimap / scrollbar
                tb = self.tab
                frac = (y - lay["top"]) / max(1, lay["eh"])
                rows = tb.layout["rows"]
                tb.top = max(0, min(max(0, len(tb.buf) - rows + 3),
                                    int(frac * len(tb.buf) - rows / 2)))
                return
            if x >= self.ACTIVITY_W + lay["side"] and button == 1:
                self.tab.mouse_down(pos, self.font)

    def mouse_move(self, pos, w=640, h=600):
        self.hover = pos
        self.tab.mouse_move(pos, self.font)
        if self.menu:                                     # hovering another menu switches
            for (name, _), r_ in zip(self.MENUS, self.menu_rects()):
                if r_.collidepoint(pos) and pos[1] < self.TITLE_H:
                    self.menu = name

    def mouse_up(self):
        self.tab.mouse_up()

    def wheel(self, dy):
        self.tab.scroll_by(-dy * 3)

    # -- drawing ---------------------------------------------------------------
    def draw_icon(self, screen, name, x, y, size=14):
        color = (55, 118, 171) if name.endswith(".py") else (66, 165, 245) if name.endswith(".md") \
            else (150, 150, 150)
        pygame.draw.rect(screen, color, (x, y, size, size), border_radius=3)
        if name.endswith(".py"):
            pygame.draw.rect(screen, (255, 212, 59), (x + size // 2, y + size // 2, size // 2, size // 2),
                             border_radius=2)

    def draw(self, screen):
        w, h = screen.get_size()
        font, ui = self.font, self.ui
        tb = self.tab
        self._w, self._h = w, h
        lay = self.layout(w, h)
        screen.fill(VS_EDITOR)
        # --- caption follows the active file, like the real window title
        cap = f"{'● ' if tb.dirty else ''}{tb.name} - project - Visual Studio Code"
        if cap != self.caption:
            self.caption = cap
            pygame.display.set_caption(cap)

        # --- title bar
        pygame.draw.rect(screen, VS_TITLE, (0, 0, w, self.TITLE_H))
        pygame.draw.rect(screen, (0, 122, 204), (11, 8, 14, 14), border_radius=3)
        pygame.draw.polygon(screen, (255, 255, 255), [(14, 15), (18, 11), (22, 15), (18, 19)], 1)
        for (name, _), r_ in zip(self.MENUS, self.menu_rects()):
            if self.menu == name or (self.hover and r_.collidepoint(self.hover) and self.hover[1] < self.TITLE_H):
                pygame.draw.rect(screen, (80, 80, 80), r_.inflate(-4, -8), border_radius=4)
            t_ = ui.render(name, True, VS_TEXT)
            screen.blit(t_, t_.get_rect(center=r_.center))
        menus_end = self.menu_rects()[-1].right
        title = fit_text(ui, cap, max(60, w - menus_end - 130))
        t_ = ui.render(title, True, (190, 190, 190))
        screen.blit(t_, t_.get_rect(center=(menus_end + (w - menus_end - 100) // 2, self.TITLE_H // 2)))
        for k, glyph in enumerate(("-", "o", "x")):
            cx = w - 100 + k * 34 + 17
            col = (200, 200, 200)
            if glyph == "-":
                pygame.draw.line(screen, col, (cx - 5, 15), (cx + 5, 15))
            elif glyph == "o":
                pygame.draw.rect(screen, col, (cx - 5, 10, 10, 10), 1)
            else:
                pygame.draw.line(screen, col, (cx - 5, 10), (cx + 5, 20))
                pygame.draw.line(screen, col, (cx - 5, 20), (cx + 5, 10))

        # --- activity bar
        pygame.draw.rect(screen, VS_ACTIVITY, (0, self.TITLE_H, self.ACTIVITY_W, h - self.TITLE_H))
        icon_col = (255, 255, 255) if self.sidebar else (133, 133, 133)
        iy = self.TITLE_H + 14
        pygame.draw.rect(screen, icon_col, (14, iy, 12, 16), 2)                 # explorer: files
        pygame.draw.rect(screen, icon_col, (19, iy + 5, 12, 16), 2)
        if self.sidebar:
            pygame.draw.rect(screen, (255, 255, 255), (0, self.TITLE_H + 6, 2, 36))
        for k in range(1, 5):                                                    # other icons (inert)
            cy = self.TITLE_H + 14 + k * 48
            col = (133, 133, 133)
            if k == 1:
                pygame.draw.circle(screen, col, (20, cy + 6), 7, 2)
                pygame.draw.line(screen, col, (25, cy + 11), (31, cy + 18), 2)
            elif k == 2:
                pygame.draw.circle(screen, col, (17, cy + 3), 3, 2)
                pygame.draw.circle(screen, col, (17, cy + 17), 3, 2)
                pygame.draw.circle(screen, col, (28, cy + 8), 3, 2)
                pygame.draw.line(screen, col, (17, cy + 6), (17, cy + 14), 2)
            elif k == 3:
                pygame.draw.polygon(screen, col, [(15, cy), (15, cy + 18), (29, cy + 9)], 2)
            else:
                for dx, dy in ((0, 0), (9, 0), (0, 9), (9, 9)):
                    pygame.draw.rect(screen, col, (15 + dx, cy + dy, 8, 8), 2)

        # --- explorer
        if self.sidebar:
            sx = self.ACTIVITY_W
            pygame.draw.rect(screen, VS_SIDE, (sx, self.TITLE_H, lay["side"], h - self.TITLE_H))
            screen.blit(self.small.render("EXPLORER", True, (187, 187, 187)), (sx + 20, self.TITLE_H + 10))
            screen.blit(self.small.render("...", True, (187, 187, 187)), (sx + lay["side"] - 24, self.TITLE_H + 8))
            pygame.draw.rect(screen, (37, 37, 38), (sx, self.TITLE_H + 30, lay["side"], 24))
            screen.blit(self.ui_bold.render("v  PROJECT", True, (204, 204, 204)), (sx + 6, self.TITLE_H + 35))
            for r_, name, kind, folder in self.sidebar_rows(w):
                active = kind == "file" and name == tb.name
                if active:
                    pygame.draw.rect(screen, VS_LIST_SEL, r_)
                elif self.hover and r_.collidepoint(self.hover):
                    pygame.draw.rect(screen, (42, 45, 46), r_)
                indent = 22 if kind == "file" and folder else 8
                if kind == "dir":
                    open_ = self.folders.get(name, True)
                    cx, cy = r_.x + 10, r_.centery
                    pts = [(cx - 4, cy - 3), (cx + 4, cy - 3), (cx, cy + 3)] if open_ else \
                          [(cx - 3, cy - 4), (cx - 3, cy + 4), (cx + 3, cy)]
                    pygame.draw.polygon(screen, (200, 200, 200), pts)
                    screen.blit(ui.render(name, True, VS_TEXT), (r_.x + 22, r_.y + 3))
                else:
                    self.draw_icon(screen, name, r_.x + indent + 4, r_.y + 4, 13)
                    screen.blit(ui.render(name, True, VS_TEXT), (r_.x + indent + 24, r_.y + 3))
            pygame.draw.line(screen, VS_BORDER, (sx + lay["side"] - 1, self.TITLE_H),
                             (sx + lay["side"] - 1, h - self.STATUS_H))

        # --- tab bar + breadcrumbs
        ex = lay["ex"]
        pygame.draw.rect(screen, VS_SIDE, (ex, self.TITLE_H, w - ex, self.TAB_H))
        for i, r_ in enumerate(self.tab_rects(w)):
            active = i == self.active
            pygame.draw.rect(screen, VS_EDITOR if active else VS_TAB_IDLE, r_)
            pygame.draw.line(screen, VS_BORDER, (r_.right - 1, r_.y), (r_.right - 1, r_.bottom))
            if active:
                pygame.draw.rect(screen, (0, 122, 204), (r_.x, r_.y, r_.w - 1, 2))
            tab = self.tabs[i]
            self.draw_icon(screen, tab.name, r_.x + 10, r_.y + 10, 13)
            label = fit_text(ui, tab.name, r_.w - 62)
            screen.blit(ui.render(label, True, (255, 255, 255) if active else (150, 150, 150)),
                        (r_.x + 30, r_.y + 9))
            cx, cy = r_.right - 15, r_.centery
            hovering = self.hover and pygame.Rect(r_.right - 24, r_.y + 8, 18, 18).collidepoint(self.hover)
            if tab.dirty and not hovering:
                pygame.draw.circle(screen, (220, 220, 220), (cx, cy), 4)
            elif active or hovering or tab.dirty:
                col = (220, 220, 220)
                pygame.draw.line(screen, col, (cx - 4, cy - 4), (cx + 4, cy + 4))
                pygame.draw.line(screen, col, (cx - 4, cy + 4), (cx + 4, cy - 4))
        by = self.TITLE_H + self.TAB_H
        pygame.draw.rect(screen, VS_EDITOR, (ex, by, w - ex, self.CRUMB_H))
        crumb = f"{tb.folder} > {tb.name}" if tb.folder else tb.name
        screen.blit(self.small.render(crumb.replace(">", ">"), True, (160, 160, 160)), (ex + 14, by + 4))

        # --- editor text
        lines_x = ex + self.GUTTER
        rows = lay["eh"] // (font.get_linesize() + 2)
        lh = font.get_linesize() + 2
        y0 = lay["top"] + 4
        tb.layout.update({"rows": rows, "lh": lh, "x0": lines_x + 6, "y0": y0,
                          "y1": lay["top"] + lay["eh"]})
        if tb.top is None:
            tb.fill_to(rows - 3)                 # a tall window starts full of "written" code
            tb.top = max(0, tb.caret[0] - rows + 3)
        tb.top = max(0, min(tb.top, max(0, len(tb.buf) - 1)))
        top = tb.top
        tb.layout["top"] = top
        clip = pygame.Rect(lines_x, lay["top"], lay["ew"] - self.GUTTER, lay["eh"])
        sel = tb.sel_range()
        cursor_pos = None
        screen.set_clip(pygame.Rect(ex, lay["top"], lay["ew"] + 0, lay["eh"]))
        y = y0
        indent_w = font.size("    ")[0]
        for i in range(top, min(top + rows + 1, len(tb.buf))):
            text = tb.text(i)
            if i == tb.caret[0]:
                pygame.draw.rect(screen, VS_LINE_HL, (ex, y - 1, lay["ew"], lh))
                pygame.draw.rect(screen, (58, 58, 58), (ex, y - 1, lay["ew"], lh), 1)
            num_col = (200, 200, 200) if i == tb.caret[0] else (110, 110, 110)
            num = font.render(str(i + 1), True, num_col)
            screen.blit(num, (ex + self.GUTTER - 14 - num.get_width(), y))
            # indent guides
            lead = len(text) - len(text.lstrip(" "))
            if not text.strip():                       # blank line: guides from the neighbours
                lead = 0
            for g in range(1, lead // 4 + (1 if lead % 4 == 0 and lead else 0)):
                gx = lines_x + 6 + g * indent_w - 1
                pygame.draw.line(screen, (64, 64, 64), (gx, y - 1), (gx, y + lh - 2))
            if sel and sel[0][0] <= i <= sel[1][0]:
                c1 = min(sel[0][1], len(text)) if i == sel[0][0] else 0
                c2 = min(sel[1][1], len(text)) if i == sel[1][0] else len(text)
                x1 = lines_x + 6 + font.size(text[:c1])[0]
                x2 = lines_x + 6 + font.size(text[:c2])[0]
                if i != sel[1][0]:
                    x2 += 6
                if x2 > x1:
                    pygame.draw.rect(screen, (38, 79, 120), (x1, y - 1, x2 - x1, lh))
            x = lines_x + 6
            for part, color in tb.tokens(i):
                if part:
                    surf = tb.cache.get((part, color))
                    if surf is None:
                        surf = font.render(part, True, color)
                        if len(tb.cache) < 2000:
                            tb.cache[(part, color)] = surf
                    screen.blit(surf, (x, y))
                    x += surf.get_width()
            if i == tb.caret[0]:
                cursor_pos = (lines_x + 6 + font.size(text[:tb.caret[1]])[0], y)
            y += lh
        screen.set_clip(None)

        # blinking caret
        if cursor_pos and (self.t // 500) % 2 == 0:
            pygame.draw.rect(screen, (174, 175, 173), (cursor_pos[0] + 1, cursor_pos[1], 2, lh - 3))

        # IntelliSense popup
        pop = tb.popup if self.typing else None
        if pop and cursor_pos:
            items = pop["items"]
            width = max(150, max(ui.size(it)[0] for it in items) + 40)
            box = pygame.Rect(cursor_pos[0] - ui.size(pop["prefix"])[0] * 0 - 2, cursor_pos[1] + lh, width, 22 * len(items) + 4)
            box.x = min(box.x, w - box.w - 4)
            pygame.draw.rect(screen, (37, 37, 38), box)
            pygame.draw.rect(screen, (69, 69, 69), box, 1)
            for k, it in enumerate(items):
                row = pygame.Rect(box.x + 2, box.y + 2 + k * 22, box.w - 4, 22)
                if k == pop["idx"]:
                    pygame.draw.rect(screen, (4, 57, 94), row)
                pygame.draw.rect(screen, (117, 190, 255) if it not in PY_KEYWORDS else (197, 134, 192),
                                 (row.x + 6, row.y + 6, 10, 10), 1)
                pre = ui.render(it[:len(pop["prefix"])], True, (24, 163, 255))
                rest = ui.render(it[len(pop["prefix"]):], True, VS_TEXT)
                screen.blit(pre, (row.x + 24, row.y + 3))
                screen.blit(rest, (row.x + 24 + pre.get_width(), row.y + 3))

        # --- minimap + scrollbar
        mm_x = w - lay["mm"] - self.SCROLL_W
        if lay["mm"]:
            pygame.draw.rect(screen, VS_EDITOR, (mm_x, lay["top"], lay["mm"] + self.SCROLL_W, lay["eh"]))
            total = len(tb.buf)
            per = 3
            fit = lay["eh"] // per
            start = 0 if total <= fit else max(0, min(total - fit, int(top / max(1, total - rows) * (total - fit))))
            for k in range(start, min(total, start + fit)):
                yy = lay["top"] + (k - start) * per
                xx = mm_x + 4
                for part, color in tb.tokens(k)[:14]:
                    if part.strip():
                        pygame.draw.rect(screen, (color[0] * 3 // 5 + 20, color[1] * 3 // 5 + 20,
                                                  color[2] * 3 // 5 + 20),
                                         (xx, yy, max(1, min(len(part), lay["mm"] - 4 - (xx - mm_x - 4))), 2))
                    xx += len(part)
                    if xx - mm_x > lay["mm"] - 4:
                        break
            vy = lay["top"] + (top - start) * per
            veil = pygame.Surface((lay["mm"], max(6, rows * per)), pygame.SRCALPHA)
            veil.fill((200, 200, 200, 28))
            screen.blit(veil, (mm_x, vy))
        thumb_h = max(24, int(lay["eh"] * min(1.0, rows / max(1, len(tb.buf)))))
        thumb_y = lay["top"] + int((lay["eh"] - thumb_h) * (top / max(1, len(tb.buf) - rows)) if len(tb.buf) > rows else 0)
        pygame.draw.rect(screen, (78, 78, 78), (w - self.SCROLL_W, thumb_y, self.SCROLL_W - 1, thumb_h))

        # --- bottom panel (terminal)
        if lay["ph"]:
            py = h - self.STATUS_H - lay["ph"]
            pygame.draw.rect(screen, VS_EDITOR, (ex, py, w - ex, lay["ph"]))
            pygame.draw.line(screen, (60, 60, 60), (ex, py), (w, py))
            tx = ex + 16
            for k, label in enumerate(("PROBLEMS", "OUTPUT", "DEBUG CONSOLE", "TERMINAL", "PORTS")):
                col = (231, 231, 231) if label == "TERMINAL" else (150, 150, 150)
                t_ = self.small.render(label, True, col)
                screen.blit(t_, (tx, py + 8))
                if label == "TERMINAL":
                    pygame.draw.line(screen, (231, 231, 231), (tx, py + 24), (tx + t_.get_width(), py + 24))
                tx += t_.get_width() + 20
            line_h = font.get_linesize()
            avail = (lay["ph"] - 36) // line_h
            shown = self.term[-avail:]
            screen.set_clip(pygame.Rect(ex, py + 30, w - ex, lay["ph"] - 30))
            for k, text in enumerate(shown):
                screen.blit(font.render(text, True, (204, 204, 204)), (ex + 16, py + 32 + k * line_h))
            if (self.t // 500) % 2 == 0:
                lx = ex + 16 + font.size(shown[-1])[0]
                pygame.draw.rect(screen, (204, 204, 204), (lx, py + 32 + (len(shown) - 1) * line_h + 2, 8, line_h - 4))
            screen.set_clip(None)

        # --- status bar
        pygame.draw.rect(screen, VS_STATUS, (0, h - self.STATUS_H, w, self.STATUS_H))
        pygame.draw.rect(screen, (22, 130, 93), (0, h - self.STATUS_H, 0, self.STATUS_H))
        left = ui.render("main*" if any(t.dirty for t in self.tabs) else "main", True, (255, 255, 255))
        pygame.draw.circle(screen, (255, 255, 255), (14, h - 15), 3, 1)
        pygame.draw.circle(screen, (255, 255, 255), (14, h - 7), 3, 1)
        pygame.draw.line(screen, (255, 255, 255), (14, h - 12), (14, h - 10))
        screen.blit(left, (24, h - self.STATUS_H + 4))
        screen.blit(ui.render("x 0   ! 0", True, (255, 255, 255)), (24 + left.get_width() + 16, h - self.STATUS_H + 4))
        lang = {"py": "Python", "md": "Markdown", "txt": "Plain Text"}[tb.kind]
        status = f"Ln {tb.caret[0] + 1}, Col {tb.caret[1] + 1}"
        if tb.sel_count():
            status += f" ({tb.sel_count()} selected)"
        right = f"{status}     Spaces: 4     UTF-8     LF     {lang}"
        r_ = ui.render(right, True, (255, 255, 255))
        screen.blit(r_, (w - r_.get_width() - 12, h - self.STATUS_H + 4))

        # --- dropdown menu on top of everything
        drop, items = self.dropdown_rect(w)
        if drop:
            pygame.draw.rect(screen, (37, 37, 38), drop)
            pygame.draw.rect(screen, (69, 69, 69), drop, 1)
            for k, (label, shortcut, cmd) in enumerate(items):
                row = pygame.Rect(drop.x + 2, drop.y + 4 + k * 24, drop.w - 4, 24)
                if self.hover and row.collidepoint(self.hover):
                    pygame.draw.rect(screen, (4, 57, 94), row)
                col = VS_TEXT if cmd else (110, 110, 110)
                screen.blit(ui.render(label, True, col), (row.x + 22, row.y + 4))
                sc = ui.render(shortcut, True, (150, 150, 150) if cmd else (95, 95, 95))
                screen.blit(sc, (row.right - sc.get_width() - 14, row.y + 4))


# --- Settings page layout ---------------------------------------------------
ROW_TOP = 130
ROW_H = 26
BTN_GAP = 36
SLOT_X = (300, 450)
SLOT_W = 130


def net_rect(i):
    return pygame.Rect((WIDTH - 500) // 2, 160 + i * 50, 500, 44)


RULE_ROWS = (("1 line sends", "a1", "step"), ("2 lines send", "a2", "step"),
             ("3 lines send", "a3", "step"), ("4 lines send", "a4", "step"),
             ("Max garbage per piece", "cap", "step"),
             ("Cancel incoming garbage", "cancel", "toggle"),
             ("Garbage holes", "messy", "toggle"),
             ("Reset to defaults", "reset", "button"), ("Back", "back", "button"))


def rules_rect(i):
    return pygame.Rect((WIDTH - 540) // 2, 92 + i * 46, 540, 40)


def rules_value_rect(i):
    r_ = rules_rect(i)
    return pygame.Rect(r_.right - 190, r_.y + 4, 176, 32)


def net_wait_rect():
    return pygame.Rect((WIDTH - 300) // 2, 480, 300, 46)


def submenu_rect(i):
    rect = pygame.Rect(0, 0, 500, 46)
    rect.center = (WIDTH // 2, 250 + i * 54)
    return rect


def menu_rect(i):
    rect = pygame.Rect(0, 0, 280, 46)
    rect.center = (WIDTH // 2, 250 + i * 54)
    return rect


def settings_slot_rect(row, col):
    return pygame.Rect(SLOT_X[col], ROW_TOP + row * ROW_H + 3, SLOT_W, ROW_H - 8)


def settings_button_rect(j):
    base = ROW_TOP + (len(ACTIONS) + 1) * ROW_H + 10  # one extra row: games remembered
    rect = pygame.Rect(0, 0, 240, 32)
    rect.center = (WIDTH // 2, base + j * BTN_GAP + 16)
    return rect


def history_stepper_rect():
    """The < value > box of the 'Games Remembered' row on the settings page."""
    return settings_slot_rect(len(ACTIONS), 0)


HISTORY_ROWS = 14        # table rows that fit on the history page
HISTORY_ROW_H = 26
HISTORY_TOP = 134
HISTORY_COLUMNS = (("When", 36, "left"), ("Score", 240, "right"),
                   ("Lines", 315, "right"), ("Lvl", 375, "right"),
                   ("Time", 455, "right"), ("End", 490, "left"))


def history_back_rect():
    rect = pygame.Rect(0, 0, 200, 34)
    rect.center = (WIDTH // 2, 552)
    return rect


# 2 player controls page: one key per player per action
VK_X = (260, 420)
VK_W = 140


def vk_slot_rect(row, col):
    return pygame.Rect(VK_X[col], ROW_TOP + row * ROW_H + 3, VK_W, ROW_H - 8)


def vk_button_rect(j):
    rect = pygame.Rect(0, 0, 300, 32)
    rect.center = (WIDTH // 2, ROW_TOP + len(VS_ACTIONS) * ROW_H + 70 + j * BTN_GAP + 16)
    return rect


def overlay_buttons(game):
    """Clickable buttons on the pause / game-over overlay: [(label, action, rect)]."""
    if game.game_over:
        specs = [("Restart", "restart"), ("Overview", "overview"), ("Menu", "menu")]
    elif game.paused:
        specs = [("Resume", "resume"), ("Menu", "menu")]
    else:
        return []
    cx = BOARD_X + BOARD_W // 2
    buttons = []
    for i, (label, action) in enumerate(specs):
        rect = pygame.Rect(0, 0, 200, 40)
        rect.center = (cx, 416 + i * 46)
        buttons.append((label, action, rect))
    return buttons


class App:
    def __init__(self):
        pygame.init()
        pygame.display.set_caption("Tetris")
        # The window can be resized (or maximized). The game draws on a fixed-size
        # canvas that is scaled to fit; the decoy editor uses the whole window.
        self.logical = (WIDTH, HEIGHT)
        self.window = pygame.display.set_mode(self.logical, getattr(pygame, "RESIZABLE", 0))
        self.win_size_set = self.logical
        self.user_resized = False
        self.view = (0, 0, 1.0)              # canvas offset x, y and scale inside the window
        self.screen = self.make_canvas() or self.window
        self.clock = pygame.time.Clock()
        self.fonts = Fonts()

        self.bindings = Bindings()
        self.game = Game()
        self.game_started = False
        self.toast = Toast()
        self.drifters = Drifters()

        self.state = "menu"          # "menu", "settings" or "playing"
        self.menu_cursor = 0
        self.settings_row = 0
        self.settings_col = 0
        self.capturing = False       # waiting for a key to bind

        self.held_dir = 0            # -1 left, +1 right, 0 none
        self.das_timer = 0.0
        self.soft_timer = 0.0

        self.overlay_cursor = 0  # highlighted pause / game-over button
        self.overview = None
        self.overview_cursor = 0
        self.over_shown = False   # game-over overview already shown for this game
        self.history_size = self.game.history_size
        self.history_games = []
        self.history_scroll = 0
        self.history_sel = 0

        # online play
        self.net = None              # NetSession while hosting / joining / playing
        self.net_cfg = load_net_settings()
        self.rules = load_rules()    # 2 player match rules (the host's apply online)
        self.rules_row = 0
        self.rules_back = ("mode3", 0, 0)
        self.net_row = 0
        self.solo_level = None       # hidden test menu: CPU level playing a solo game
        self.solo_ai = None
        self.last_unicode = ""       # text of the key being handled (for typing)
        self.back_presses = 0        # Backspace streak on Settings (hidden test menu)
        self.live_backs = 0          # Backspace streak during a game
        self.settings_ctx = None     # which pause screen Settings was opened from

        # 2 player
        self.vs_ai_left = None
        self.vs_ai = None            # difficulty of the current 2 player match (None = PvP)
        self.settings_from_pause = False   # settings were opened from a pause screen
        self.sub_cursor = 0          # highlighted item on the mode pages
        self.vs = None               # the running VsMatch
        self.vs_input = [PlayerInput(), PlayerInput()]
        self.vs_cursor = 0
        self.vs_end_at = 0           # when the match ended (ticks), for the input lock
        self.vk_row = 0              # 2 player controls page
        self.vk_col = 0
        self.wide = False            # window is the two-board size

        # decoy (boss) screen
        self.mono = pygame.font.SysFont(
            "consolas,menlo,dejavusansmono,couriernew,monospace", 15)
        self.hidden = False
        self.boss = None
        self.minimize_at = None   # when to minimize after the decoy has been drawn
        self.grace_until = pygame.time.get_ticks() + 800  # ignore start-up focus noise

    # -- navigation ---------------------------------------------------------
    def quit(self):
        self.net_close()
        self.game.record_score()  # keep a record set in an unfinished game
        self.game.log_game("quit")  # and list that game in the history
        pygame.quit()
        sys.exit()

    def menu_items(self):
        items = []
        solo = self.game_started and not self.game.game_over
        versus = self.vs is not None and not self.vs.over
        if solo and versus:
            items += [("Resume 1 Player", "resume"), ("Resume 2 Player", "resume_vs")]
        elif versus:
            items.append(("Resume", "resume_vs"))
        elif solo:
            items.append(("Resume", "resume"))
        items.append(("New Game", "new") if solo or versus else ("Play", "new"))
        items += [("History", "history"), ("Settings", "settings"), ("Quit", "quit")]
        return items

    def go_menu(self, select=None):
        if isinstance(self.vs, NetMatch):
            self.net_close()           # leaving an online match ends it
        if self.state == "vs" and self.vs is not None and not self.vs.over:
            self.vs.paused = True      # the match waits for Resume
        if self.state in ("playing", "overview") and not self.game.game_over:
            self.game.paused = True
            self.game.record_score()
        self.state = "menu"
        self.capturing = False
        self.menu_cursor = 0
        if select:
            for i, (_, action) in enumerate(self.menu_items()):
                if action == select:
                    self.menu_cursor = i

    def begin_game(self, new):
        if new:
            self.game.log_game("quit")  # an unfinished game still goes in the history
            self.game.reset()
            self.game.test = self.solo_level is not None
            self.solo_ai = AIController(self.solo_level) if self.solo_level else None
            self.game_started = True
            self.over_shown = False
        self.game.paused = False
        self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
        self.state = "playing"
        if self.bindings.conflicts():
            self.toast.show("Conflicting keybinds",
                            "Some keys trigger more than one action. "
                            "You can change them in Settings.")

    # -- key handling -------------------------------------------------------
    def on_focus_lost(self):
        """Clicking another window shows the decoy editor on every screen (no
        minimizing). A running solo or local game pauses; an online match keeps
        going behind it. (Resizing the window fires focus events too: ignored.)"""
        if not self.hidden and pygame.time.get_ticks() > self.grace_until:
            self.enter_hidden()

    def pause_for_focus_loss(self):
        """Clicking another window pauses a running game; nothing else happens.
        (Online matches can't be paused, so they just keep going.)"""
        if self.state == "playing" and not self.game.game_over:
            self.game.paused = True
        elif self.state == "vs" and self.vs and not self.vs.over and not self.vs.net:
            self.vs.paused = True
            self.vs_cursor = 0

    def enter_hidden(self):
        """Pause and swap the window for a decoy code editor."""
        if self.hidden:
            return
        self.hidden = True
        if self.state == "playing" and not self.game.game_over:
            self.game.paused = True  # stays paused when you come back
        elif self.state == "vs" and self.vs and not self.vs.over and not self.vs.net:
            self.vs.paused = True    # a 2 player match pauses too (online ones can't)
            self.vs_cursor = 0
        self.capturing = False
        self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
        for inp in self.vs_input:
            inp.reset()
        self.boss = FakeEditor(self.mono)  # fresh code every time
        pygame.display.set_caption(BOSS_TITLE)

    def boss_key(self):
        """Show the decoy editor, then minimize. The minimize waits a few frames
        so the decoy is what the taskbar thumbnail shows, not the game. If the
        decoy is already up (F1), this only minimizes: F1 is what toggles it."""
        self.enter_hidden()
        self.minimize_at = pygame.time.get_ticks() + MINIMIZE_DELAY_MS

    def unhide(self):
        self.minimize_at = None
        self.hidden = False
        pygame.display.set_caption("Tetris")
        self.grace_until = pygame.time.get_ticks() + 500

    def on_key(self, key):
        if self.hidden:
            # each key press "types" more code. The hackertype key brings the game
            # back; the boss key only minimizes (it brings the game back only if
            # no hackertype key is bound, so you can never get locked out)
            exit_keys = list(self.bindings.keys("decoy")) or list(self.bindings.keys("boss")) \
                or [pygame.K_BACKQUOTE]
            if key in self.bindings.keys("boss") and key not in exit_keys:
                self.boss_key()
                return
            modifiers = (pygame.K_LSHIFT, pygame.K_RSHIFT, pygame.K_LCTRL,
                         pygame.K_RCTRL, pygame.K_LALT, pygame.K_RALT,
                         pygame.K_CAPSLOCK)
            if key in exit_keys:
                self.unhide()
            elif not self.boss:
                pass
            elif key in modifiers:
                pass
            elif key in self.bindings.keys("typemode"):
                self.boss.typing = not self.boss.typing      # hackertype <-> real typing
            else:
                self.boss.key(key, self.last_unicode, pygame.key.get_mods())
            return
        capturing = self.state in ("settings", "vskeys") and self.capturing
        if not capturing and "boss" in self.bindings.actions_for_key(key):
            self.boss_key()  # works on every screen
            return
        if not capturing and "decoy" in self.bindings.actions_for_key(key):
            self.enter_hidden()  # same fake editor, but the window stays put
            return
        if self.state in ("playing", "vs", "overview") and not capturing:
            # hidden: Backspace x5 during a game opens the swap menu
            self.live_backs = self.live_backs + 1 if key == pygame.K_BACKSPACE else 0
            if self.live_backs >= 5:
                self.live_backs = 0
                if self.open_live_dev():
                    return
        if self.state == "menu":
            self.menu_key(key)
        elif self.state == "settings":
            # hidden test menu: F9, or Backspace five times in a row
            self.back_presses = self.back_presses + 1 \
                if key == pygame.K_BACKSPACE and not self.capturing else 0
            if (key == pygame.K_F9 or self.back_presses >= 5) and not self.capturing:
                self.back_presses = 0
                self.open_dev_from_settings()
            else:
                self.settings_key(key)
        elif self.state == "dev":
            self.dev_key(key)
        elif self.state == "overview":
            self.overview_key(key)
        elif self.state == "history":
            self.history_key(key)
        elif self.state in ("mode", "mode2", "mode3", "mode4"):
            self.submenu_key(key)
        elif self.state == "vskeys":
            self.vskeys_key(key)
        elif self.state == "net":
            self.net_key(key)
        elif self.state == "rules":
            self.rules_key(key)
        elif self.state == "net_wait":
            if key in (pygame.K_ESCAPE, pygame.K_BACKSPACE, *ENTER_KEYS):
                self.net_cancel()
        elif self.state == "vs":
            self.vs_key(key)
        else:
            self.game_key(key)

    def menu_activate(self, action):
        if action == "resume":
            self.begin_game(new=False)
        elif action == "new":
            self.open_mode()
        elif action == "history":
            self.open_history()
        elif action == "settings":
            self.open_settings()
        elif action == "resume_vs":
            self.resume_vs()
        elif action == "quit":
            self.quit()

    def open_settings(self, from_pause=False):
        """Settings can be opened from the main menu or from a pause screen;
        leaving goes back to where it was opened (so Resume still works)."""
        self.state = "settings"
        self.settings_from_pause = from_pause
        self.settings_ctx = ((("vs" if self.overview and self.overview.get("vs") else "solo")
                              if from_pause else None))
        self.settings_row = 0
        self.capturing = False

    # -- online (LAN) ------------------------------------------------------------
    NET_TEXT_ROWS = 3          # name, port, host IP

    def open_net(self):
        self.state = "net"
        self.net_row = 3

    def net_rows(self):
        c = self.net_cfg
        return [("Your name", c["name"]), ("Port", str(c["port"])),
                ("Host IP (to join)", c["ip"]),
                ("Host a game", ""), ("Join a game", ""),
                ("Match rules (host)", ""), ("Back", "")]

    def net_type(self, ch):
        """Typing into the selected text field."""
        c, row = self.net_cfg, self.net_row
        if row == 0 and ch.isprintable() and len(c["name"]) < NET_MAX_NAME:
            c["name"] += ch
        elif row == 1 and ch.isdigit() and len(str(c["port"])) < 5:
            c["port"] = int(str(c["port"]) + ch) if c["port"] else int(ch)
        elif row == 2 and (ch.isalnum() or ch in ".:-") and len(c["ip"]) < 45:
            c["ip"] += ch

    def net_backspace(self):
        c, row = self.net_cfg, self.net_row
        if row == 0:
            c["name"] = c["name"][:-1]
        elif row == 1:
            c["port"] = int(str(c["port"])[:-1] or 0)
        elif row == 2:
            c["ip"] = c["ip"][:-1]

    def net_key(self, key):
        n = len(self.net_rows())
        text_row = self.net_row < self.NET_TEXT_ROWS
        if key == pygame.K_ESCAPE:
            self.net_leave()
        elif key == pygame.K_UP:
            self.net_row = (self.net_row - 1) % n
        elif key in (pygame.K_DOWN, pygame.K_TAB):
            self.net_row = (self.net_row + 1) % n
        elif key == pygame.K_BACKSPACE:
            self.net_backspace()
        elif key in ENTER_KEYS or (key == pygame.K_SPACE and not text_row):
            if text_row:
                self.net_row += 1
            else:
                self.net_activate(self.net_row)
        elif text_row and len(self.last_unicode) == 1:
            self.net_type(self.last_unicode)

    def net_click(self, pos):
        for i in range(len(self.net_rows())):
            if net_rect(i).collidepoint(pos):
                self.net_row = i
                if i >= self.NET_TEXT_ROWS:
                    self.net_activate(i)
                return

    # -- match rules page ------------------------------------------------------------
    def open_rules(self):
        self.rules_back = (self.state, self.sub_cursor, self.net_row)
        self.state = "rules"
        self.rules_row = 0

    def rules_close(self):
        save_rules(self.rules)
        state, cursor, net_row = self.rules_back
        self.state = state
        if state == "net":
            self.net_row = 5
        else:
            self.sub_cursor = len(self.SUBMENUS[state][1]) - 2   # the "Match rules" entry

    def rules_change(self, row, delta):
        """Step / flip one setting (delta -1 / +1; a toggle flips either way)."""
        label, key, kind = RULE_ROWS[row]
        if kind == "step":
            lo, hi = RULE_LIMITS[key]
            v = self.rules[key] + delta
            self.rules[key] = lo if v > hi else hi if v < lo else v     # wraps around
        elif kind == "toggle":
            self.rules[key] = not self.rules[key]
        elif key == "reset":
            self.rules = clean_rules(None)
        else:
            self.rules_close()

    def rules_key(self, key):
        n = len(RULE_ROWS)
        kind = RULE_ROWS[self.rules_row][2]
        if key == pygame.K_ESCAPE:
            self.rules_close()
        elif key in (pygame.K_UP, pygame.K_w):
            self.rules_row = (self.rules_row - 1) % n
        elif key in (pygame.K_DOWN, pygame.K_s, pygame.K_TAB):
            self.rules_row = (self.rules_row + 1) % n
        elif key in (pygame.K_LEFT, pygame.K_a) and kind != "button":
            self.rules_change(self.rules_row, -1)
        elif key in (pygame.K_RIGHT, pygame.K_d) and kind != "button":
            self.rules_change(self.rules_row, 1)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            self.rules_change(self.rules_row, 1)

    def rules_click(self, pos):
        for i in range(len(RULE_ROWS)):
            if rules_rect(i).collidepoint(pos):
                self.rules_row = i
                box = rules_value_rect(i)
                delta = -1 if (box.collidepoint(pos) and pos[0] < box.x + 44) else 1
                self.rules_change(i, delta)
                return

    def draw_rules(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        blit_centered(s, f.big.render("Match rules", True, TEXT), WIDTH // 2, 18)
        for i, (label, key, kind) in enumerate(RULE_ROWS):
            r_, sel = rules_rect(i), i == self.rules_row
            if sel:
                pygame.draw.rect(s, (34, 38, 50), r_, border_radius=8)
                pygame.draw.rect(s, ACCENT, r_, 2, border_radius=8)
            col = TEXT if sel else DIM
            if kind == "button":
                t = f.normal.render(label, True, col)
                s.blit(t, t.get_rect(center=r_.center))
                continue
            t = f.normal.render(label, True, col)
            s.blit(t, t.get_rect(midleft=(r_.x + 16, r_.centery)))
            box = rules_value_rect(i)
            pygame.draw.rect(s, (28, 31, 40), box, border_radius=6)
            pygame.draw.rect(s, ACCENT if sel else (50, 54, 66), box, 2 if sel else 1,
                             border_radius=6)
            v = self.rules[key]
            text = (str(v) if kind == "step" else ("On" if v else "Off") if key == "cancel"
                    else ("Messy" if v else "One hole"))
            if kind == "step" and key != "cap":
                text += " rows" if v != 1 else " row"
            t = f.small.render(text, True, TEXT)
            s.blit(t, t.get_rect(center=box.center))
            for glyph, gx in (("<", box.x + 16), (">", box.right - 16)):
                a_ = f.small.render(glyph, True, ACCENT if sel else DIM)
                s.blit(a_, a_.get_rect(center=(gx, box.centery)))
        blit_centered(s, f.small.render(
            "Garbage is sent to the other player. Online, the host's rules apply to both.",
            True, DIM), WIDTH // 2, HEIGHT - 70)
        blit_centered(s, f.small.render(
            "Up/Down to select, Left/Right or click < > to change, Esc: back",
            True, DIM), WIDTH // 2, HEIGHT - 46)

    def net_leave(self):
        save_net_settings(dict(self.net_cfg))
        self.state = "mode3"
        self.sub_cursor = 1

    def net_activate(self, row):
        if row == 3:
            self.net_host()
        elif row == 4:
            self.net_join()
        elif row == 5:
            self.open_rules()
        elif row == 6:
            self.net_leave()

    def net_check_name_port(self):
        c = self.net_cfg
        c["name"] = clean_net_name(c["name"])
        port = parse_port(c["port"])
        if port is None:
            self.toast.show("Invalid port", "Use a number from 1024 to 65535.")
            return None
        return port

    def net_host(self):
        port = self.net_check_name_port()
        if port is None:
            return
        session = NetSession("host", self.net_cfg["name"])
        try:
            session.listen(port)
        except OSError as err:
            self.toast.show("Can't host on that port", err.strerror or str(err))
            return
        save_net_settings(dict(self.net_cfg))
        session.addr = ", ".join(f"{ip}:{port}" for ip in lan_addresses())
        self.net = session
        self.state = "net_wait"

    def net_join(self):
        port = self.net_check_name_port()
        if port is None:
            return
        host, p = split_host_port(self.net_cfg["ip"], port)
        if not host:
            self.toast.show("Enter the host's IP", "Ask the host for the address they see.")
            return
        if p is None:
            self.toast.show("Invalid port", "Use a number from 1024 to 65535.")
            return
        save_net_settings(dict(self.net_cfg))
        session = NetSession("join", self.net_cfg["name"])
        session.connect(host, p)
        self.net = session
        self.state = "net_wait"

    def net_cancel(self):
        self.net_close()
        self.state = "net"

    def net_close(self):
        if self.net is not None:
            self.net.close()
        self.net = None
        if isinstance(self.vs, NetMatch):
            self.vs = None

    def net_forfeit_ask(self):
        """Esc / the Forfeit button: the second press within 3 s gives up."""
        m = self.vs
        if time.monotonic() < m.forfeit_until:
            m.forfeit_until = 0.0
            m.forfeit()
        else:
            m.forfeit_until = time.monotonic() + 3.0
            self.toast.show("Forfeit the match?", "Press Esc again (or click Forfeit again).",
                            warn=False)

    def net_begin_match(self, seed, rules=None):
        self.vs_ai = self.vs_ai_left = None
        self.vs = NetMatch(self.net, seed, rules)
        for inp in self.vs_input:
            inp.reset()
        self.vs_cursor = 0
        self.state = "vs"
        if self.bindings.conflicts():
            self.toast.show("Conflicting keybinds",
                            "Some keys trigger more than one action. "
                            "You can change them in Settings.")

    def net_pump(self, dt):
        s = self.net
        if s is None:
            return
        msgs = s.poll()
        m = self.vs if isinstance(self.vs, NetMatch) and self.vs.session is s else None
        if self.state == "net_wait":
            if s.state == "failed":
                self.toast.show("Connection failed", s.error or "Couldn't connect.")
                self.net_close()
                self.state = "net"
                return
            if s.state == "ready" and s.role == "host" and not s.started:
                s.started = True
                seed = random.SystemRandom().randrange(1, 2 ** 31)
                s.send({"t": "start", "seed": seed, "rules": self.rules})
                self.net_begin_match(seed, self.rules)
                return
        for msg in msgs:
            if msg["t"] == "start":
                seed = msg.get("seed")
                waiting = self.state == "net_wait" or (m is not None and m.over and m.rematch_me)
                if s.role == "join" and waiting and small_int(seed, 1, 2 ** 31):
                    self.net_begin_match(seed, clean_rules(msg.get("rules")))
                    m = self.vs
            elif m is not None:
                m.handle(msg)
        m = self.vs if isinstance(self.vs, NetMatch) and self.vs.session is s else None
        if m is None:
            return
        m.tick_pause(dt)
        if m.nudged:
            m.nudged = False
            self.toast.show(f"{m.names[1]} nudged you",
                            "They're ready - resume when you are.", warn=False)
        if s.link is not None and s.link.closed:
            m.opponent_left()
        on_pause_screen = (self.state == "settings" and self.settings_from_pause) or (
            self.state == "overview" and not self.overview["over"] and not self.overview["history"]
            and self.overview.get("vs"))
        if (self.state == "overview" and m.paused and not m.over
                and self.overview.get("vs") in ("net", "watch")
                and self.overview["vs"] != ("net" if m.pause_by == 0 else "watch")):
            self.open_vs_overview(paused=True)       # the pause changed hands
        elif on_pause_screen and (m.over or not m.paused):
            # the match moved on without me (ended, auto-resumed, or the opponent's
            # pause won): back to the board
            self.state = "vs"
            self.settings_from_pause = False
            self.vs_cursor = 0
        if (s.role == "host" and m.over and m.rematch_me and m.rematch_opp
                and not s.closed):
            seed = random.SystemRandom().randrange(1, 2 ** 31)
            s.send({"t": "start", "seed": seed, "rules": self.rules})
            self.net_begin_match(seed, self.rules)

    def net_rect_hint(self):
        return None

    def draw_net(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        blit_centered(s, f.big.render("Online - LAN", True, TEXT), WIDTH // 2, 56)
        blit_centered(s, f.small.render(
            "One player hosts, the other joins with the host's IP. Same network.",
            True, DIM), WIDTH // 2, 128)
        for i, (label, value) in enumerate(self.net_rows()):
            r, sel = net_rect(i), i == self.net_row
            if sel:
                pygame.draw.rect(s, (34, 38, 50), r, border_radius=10)
                pygame.draw.rect(s, ACCENT, r, 2, border_radius=10)
            col = TEXT if sel else DIM
            if i < self.NET_TEXT_ROWS:
                lab = f.menu.render(label, True, col)
                s.blit(lab, lab.get_rect(midleft=(r.x + 16, r.centery)))
                shown = value + ("_" if sel and int(time.monotonic() * 2) % 2 == 0 else "")
                if i == 2 and not value and not sel:
                    shown, vcol = "e.g. 192.168.1.20", (84, 88, 100)
                else:
                    vcol = col
                v = f.menu.render(fit_text(f.menu, shown, 250), True, vcol)
                s.blit(v, v.get_rect(midright=(r.right - 16, r.centery)))
            else:
                txt = f.menu.render(label, True, col)
                s.blit(txt, txt.get_rect(center=r.center))
        blit_centered(s, f.small.render(
            "Type to edit, Up/Down or Tab to move, Enter to confirm, Esc: back",
            True, DIM), WIDTH // 2, HEIGHT - 70)
        blit_centered(s, f.small.render(
            "Host: leave Host IP empty. Join: type the host's IP (a:port works too).",
            True, DIM), WIDTH // 2, HEIGHT - 44)

    def draw_net_wait(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        sess = self.net
        if sess is None:
            return
        if sess.role == "host":
            blit_centered(s, f.big.render("Hosting", True, TEXT), WIDTH // 2, 120)
            blit_centered(s, f.normal.render("Waiting for a player to join...", True, WARN),
                          WIDTH // 2, 210)
            blit_centered(s, f.small.render("Tell them to choose Join and enter:", True, DIM),
                          WIDTH // 2, 270)
            for k, addr in enumerate(sess.addr.split(", ")[:4]):
                blit_centered(s, f.menu.render(addr, True, TEXT), WIDTH // 2, 310 + k * 40)
        else:
            blit_centered(s, f.big.render("Joining", True, TEXT), WIDTH // 2, 120)
            blit_centered(s, f.normal.render(f"Connecting to {sess.addr}...", True, WARN),
                          WIDTH // 2, 230)
        rect = net_wait_rect()
        pygame.draw.rect(s, (34, 38, 50), rect, border_radius=10)
        pygame.draw.rect(s, ACCENT, rect, 2, border_radius=10)
        txt = f.menu.render("Cancel", True, TEXT)
        s.blit(txt, txt.get_rect(center=rect.center))

    # -- hidden test menus ---------------------------------------------------------
    #   solo: Settings > Backspace x5 (or F9 / click the title) - a CPU plays a solo game
    #   duel: 2 Player / PvP / PvE pages > Backspace x5 - two CPUs (or you and a CPU) in a 2 player match
    DEV_LEVELS = (None, "easy", "medium", "hard")        # left board: None = you
    LIVE_MODES = ("live_solo", "live_vs")
    DEV_PAGES = ("mode2", "mode3", "mode4")   # 2 Player, PvP and PvE pages open the duel menu
    dev_from = ("mode3", 0)

    def open_dev(self, mode="solo"):
        self.state = "dev"
        self.dev_mode = mode
        if not hasattr(self, "dev_left"):
            self.dev_left, self.dev_right = None, "medium"
        if not hasattr(self, "dev_solo"):
            self.dev_solo = "medium"
        self.dev_row = len(self.dev_rows()) - 2

    def dev_cycle_rows(self):
        """How many rows at the top cycle through choices."""
        if self.dev_mode == "live_vs":
            return 1 if self.vs.net else 2
        return {"solo": 1, "duel": 2, "live_solo": 1}[self.dev_mode]

    def dev_rows(self):
        def lab(v): return "You (your keys)" if v is None else f"CPU {AI_LEVELS[v]['label']}"
        if self.dev_mode == "live_solo":
            return [("Controller", lab(self.solo_level)), ("Resume game", "")]
        if self.dev_mode == "live_vs":
            rows = [("Your board" if self.vs.net else "Left board", lab(self.vs.levels[0]))]
            if not self.vs.net:
                rows.append(("Right board", lab(self.vs.levels[1])))
            return rows + [("Resume match", "")]
        if self.dev_mode == "solo":
            return [("CPU level", f"CPU {AI_LEVELS[self.dev_solo]['label']}"),
                    ("Start solo game", ""), ("Back", "")]
        return [("Left board", lab(self.dev_left)), ("Right board", lab(self.dev_right)),
                ("Start match", ""), ("Back", "")]

    def dev_rect(self, i):
        return pygame.Rect((WIDTH - 500) // 2, 230 + i * 56, 500, 46)

    def open_dev_from_settings(self):
        """The hidden menu on Settings follows what you were doing: a 2 player
        match or a solo game in progress gets the swap menu (with a way back
        into it); with no game running it starts a CPU solo game."""
        from_vs = self.settings_ctx == "vs"
        from_solo = self.settings_ctx == "solo"
        vs_live = self.vs is not None and not self.vs.over
        solo_live = self.game_started and not self.game.game_over
        if from_vs or (self.settings_ctx is None and vs_live):
            use = "vs" if vs_live else None
        elif from_solo or solo_live:
            use = "solo" if solo_live else None
        else:
            use = None
        if use == "vs":
            if not self.vs.net:
                self.vs.paused = True
            self.dev_mode = "live_vs"
        elif use == "solo":
            self.game.paused = True
            self.dev_mode = "live_solo"
        else:
            self.open_dev("solo")
            return
        self.settings_from_pause = False
        self.state = "dev"
        self.dev_row = len(self.dev_rows()) - 1     # highlight "Resume"

    def open_live_dev(self):
        """Backspace x5 during a game: swap who plays (a person or a CPU level).
        Returns False if there is nothing to swap right now."""
        solo = self.state == "playing" or (
            self.state == "overview" and not self.overview.get("vs")
            and not self.overview["history"])
        versus = self.state == "vs" or (
            self.state == "overview" and self.overview.get("vs")
            and not self.overview["history"])
        if solo and not self.game.game_over:
            self.game.paused = True
            self.dev_mode = "live_solo"
        elif versus and self.vs is not None and not self.vs.over:
            if not self.vs.net:
                self.vs.paused = True        # (an online match can't wait)
            self.dev_mode = "live_vs"
        else:
            return False
        self.state = "dev"
        self.dev_row = len(self.dev_rows()) - 1
        return True

    def dev_resume(self):
        if self.dev_mode == "live_solo":
            self.game.paused = False
            self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
            self.state = "playing"
        else:
            if not self.vs.net:
                self.vs.paused = False
            for inp in self.vs_input:
                inp.reset()
            self.vs_cursor = 0
            self.state = "vs"

    def dev_change(self, row, d):
        lv = ("easy", "medium", "hard")
        if self.dev_mode in self.LIVE_MODES:
            if row >= self.dev_cycle_rows():
                return
            cycle = self.DEV_LEVELS
            if self.dev_mode == "live_solo":
                level = cycle[(cycle.index(self.solo_level) + d) % 4]
                self.solo_level = level
                self.solo_ai = AIController(level) if level else None
                if level:
                    self.game.test = True    # CPU-played games never reach the records
                self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
            else:
                level = cycle[(cycle.index(self.vs.levels[row]) + d) % 4]
                self.vs.set_level(row, level)
                for inp in self.vs_input:
                    inp.reset()
            return
        if self.dev_mode == "solo":
            if row == 0:
                self.dev_solo = lv[(lv.index(self.dev_solo) + d) % 3]
        elif row == 0:
            i = self.DEV_LEVELS.index(self.dev_left)
            self.dev_left = self.DEV_LEVELS[(i + d) % 4]
        elif row == 1:
            self.dev_right = lv[(lv.index(self.dev_right) + d) % 3]

    def dev_back(self):
        if self.dev_mode in self.LIVE_MODES:
            self.dev_resume()
        elif self.dev_mode == "solo":
            self.open_settings()
        else:
            self.state, self.sub_cursor = self.dev_from     # back to the page it came from

    def dev_activate(self, row):
        n = len(self.dev_rows())
        if self.dev_mode in self.LIVE_MODES:
            if row < self.dev_cycle_rows():
                self.dev_change(row, 1)
            else:
                self.dev_resume()
        elif row == n - 1:
            self.dev_back()
        elif row == n - 2:
            if self.dev_mode == "solo":
                self.solo_level = self.dev_solo
                self.begin_game(new=True)
            else:
                self.begin_vs(self.dev_right, self.dev_left)
        else:
            self.dev_change(row, 1)

    def dev_key(self, key):
        n = len(self.dev_rows())
        if key in (pygame.K_UP, pygame.K_w):
            self.dev_row = (self.dev_row - 1) % n
        elif key in (pygame.K_DOWN, pygame.K_s):
            self.dev_row = (self.dev_row + 1) % n
        elif key in (pygame.K_LEFT, pygame.K_a):
            self.dev_change(self.dev_row, -1)
        elif key in (pygame.K_RIGHT, pygame.K_d):
            self.dev_change(self.dev_row, 1)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            self.dev_activate(self.dev_row)
        elif key in (pygame.K_ESCAPE, pygame.K_BACKSPACE):
            self.dev_back()

    def dev_click(self, pos, button):
        for i in range(len(self.dev_rows())):
            r = self.dev_rect(i)
            if r.collidepoint(pos):
                self.dev_row = i
                if i < self.dev_cycle_rows() and (button == 3 or pos[0] < r.x + 60):
                    self.dev_change(i, -1)
                else:
                    self.dev_activate(i)
                return

    def draw_dev(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        blit_centered(s, f.big.render("Test menu", True, TEXT), WIDTH // 2, 100)
        blit_centered(s, f.small.render(
            ("Swap who plays - applies at once. Esc resumes. Not saved to scores or History."
             if self.dev_mode in self.LIVE_MODES else
             "Pick a CPU level; it plays a solo game. Not saved to scores or History."
             if self.dev_mode == "solo" else
             "Pick who plays each board. Test matches aren't saved to History."),
            True, DIM), WIDTH // 2, 176)
        for i, (label, value) in enumerate(self.dev_rows()):
            r, sel = self.dev_rect(i), i == self.dev_row
            if sel:
                pygame.draw.rect(s, (34, 38, 50), r, border_radius=10)
                pygame.draw.rect(s, ACCENT, r, 2, border_radius=10)
            col = TEXT if sel else DIM
            if value:
                lab = f.menu.render(label, True, col)
                s.blit(lab, lab.get_rect(midleft=(r.x + 20, r.centery)))
                v = f.menu.render(f"<  {value}  >" if sel else value, True, col)
                s.blit(v, v.get_rect(midright=(r.right - 20, r.centery)))
            else:
                txt = f.menu.render(label, True, col)
                s.blit(txt, txt.get_rect(center=r.center))
        blit_centered(s, f.small.render(
            "Up/Down select, Left/Right change, Enter start, Esc back. Click works too.",
            True, DIM), WIDTH // 2, HEIGHT - 70)

    def leave_settings(self):
        self.capturing = False
        if self.settings_from_pause:
            self.settings_from_pause = False
            self.state = "overview"      # the pause screen it was opened from
        else:
            self.go_menu(select="settings")

    def resume_vs(self):
        m = self.vs
        m.paused = False
        for inp in self.vs_input:
            inp.reset()
        self.vs_cursor = 0
        self.state = "vs"

    def menu_key(self, key):
        items = self.menu_items()
        if key in (pygame.K_UP, pygame.K_w):
            self.menu_cursor = (self.menu_cursor - 1) % len(items)
        elif key in (pygame.K_DOWN, pygame.K_s):
            self.menu_cursor = (self.menu_cursor + 1) % len(items)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            self.menu_activate(items[self.menu_cursor][1])
        elif key == pygame.K_ESCAPE and items[0][1] in ("resume", "resume_vs"):
            self.menu_activate(items[0][1])

    def settings_key(self, key):
        n = len(ACTIONS)
        if self.capturing:
            self.capturing = False
            if key != pygame.K_ESCAPE:       # Esc cancels, anything else binds
                self.assign(ACTIONS[self.settings_row][0],
                            self.settings_col, key)
            return

        if key == pygame.K_ESCAPE:
            self.leave_settings()
        elif key == pygame.K_UP:
            self.settings_row = (self.settings_row - 1) % (n + 4)
        elif key == pygame.K_DOWN:
            self.settings_row = (self.settings_row + 1) % (n + 4)
        elif key in (pygame.K_LEFT, pygame.K_RIGHT) and self.settings_row < n:
            self.settings_col ^= 1
        elif key in (pygame.K_LEFT, pygame.K_RIGHT) and self.settings_row == n:
            step = 5 if pygame.key.get_mods() & pygame.KMOD_SHIFT else 1
            self.change_history_size(-step if key == pygame.K_LEFT else step)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            if self.settings_row < n:
                self.capturing = True
            elif self.settings_row > n:
                self.settings_activate(self.settings_row)
        elif key == pygame.K_DELETE and self.settings_row < n:
            action = ACTIONS[self.settings_row][0]
            self.bindings.map[action][self.settings_col] = None
            self.bindings.save()
        elif key == pygame.K_DELETE and self.settings_row == n:
            self.change_history_size(DEFAULT_HISTORY_SIZE - self.history_size)

    # -- mouse --------------------------------------------------------------
    def settings_activate(self, row):
        """The Reset Keybinds / Back buttons (Enter key or click)."""
        if row == len(ACTIONS) + 1:
            self.bindings.reset()
            self.toast.show("Keybinds reset",
                            "Restored the default controls.", warn=False)
        elif row == len(ACTIONS) + 2:
            self.open_vskeys()
        else:
            self.leave_settings()

    def settings_hit(self, pos):
        """What is under the mouse on the settings page: (kind, row, col)."""
        n = len(ACTIONS)
        for i in range(n):
            for col in (0, 1):
                if settings_slot_rect(i, col).collidepoint(pos):
                    return ("slot", i, col)
            y = ROW_TOP + i * ROW_H
            if pygame.Rect(30, y, WIDTH - 60, ROW_H - 2).collidepoint(pos):
                return ("row", i, None)
        stepper = history_stepper_rect()
        if stepper.collidepoint(pos):
            return ("stepper", n, -1 if pos[0] < stepper.centerx else 1)
        if pygame.Rect(30, ROW_TOP + n * ROW_H, WIDTH - 60, ROW_H - 2).collidepoint(pos):
            return ("row", n, None)
        for j in (0, 1, 2):
            if settings_button_rect(j).collidepoint(pos):
                return ("button", n + 1 + j, None)
        return None

    def settings_click(self, pos, button):
        hit = self.settings_hit(pos)
        if self.capturing:
            # any click ends the capture; clicking a different box starts a new one
            was = (self.settings_row, self.settings_col)
            self.capturing = False
            if (not hit or hit[0] != "slot" or button != 1
                    or (hit[1], hit[2]) == was):
                return
        if not hit:
            return
        kind, row, col = hit
        self.settings_row = row
        if kind == "slot":
            self.settings_col = col
            if button == 1:
                self.capturing = True
            else:  # right-click clears the binding
                self.bindings.map[ACTIONS[row][0]][col] = None
                self.bindings.save()
        elif kind == "stepper" and button == 1:
            self.change_history_size(col)  # col is -1 (left half) or +1 (right half)
        elif kind == "button" and button == 1:
            self.settings_activate(row)

    def change_history_size(self, delta):
        """Change how many past games are kept (saved straight away; the file
        itself is trimmed the next time a game is added)."""
        low, high = HISTORY_SIZE_RANGE
        size = max(low, min(high, self.history_size + delta))
        if size != self.history_size:
            self.history_size = size
            self.game.history_size = size
            save_history_size(size)

    # -- history page -------------------------------------------------------
    def open_history(self):
        self.history_games = load_games(self.history_size)
        self.history_scroll = 0
        self.history_sel = 0
        self.state = "history"

    def history_scroll_by(self, delta):
        most = max(0, len(self.history_games) - HISTORY_ROWS)
        self.history_scroll = max(0, min(most, self.history_scroll + delta))

    def history_select(self, index):
        """Move the selected row and scroll just enough to keep it in view."""
        last = len(self.history_games)       # one past the last game = the Back button
        self.history_sel = max(0, min(last, index))
        if self.history_sel == last:
            return
        if self.history_sel < self.history_scroll:
            self.history_scroll = self.history_sel
        elif self.history_sel >= self.history_scroll + HISTORY_ROWS:
            self.history_scroll = self.history_sel - HISTORY_ROWS + 1

    def open_game_detail(self, index):
        if 0 <= index < len(self.history_games):
            self.history_sel = index
            best = max(self.game.high_score, self.game.score)
            entry = self.history_games[index]
            if entry["mode"] in ("pvp", "pve"):
                self.overview = build_vs_overview(entry, history=True)
            else:
                self.overview = build_history_overview(entry, best)
            self.overview_cursor = 0
            self.state = "overview"

    def history_key(self, key):
        if key == pygame.K_ESCAPE:
            self.go_menu(select="history")
        elif key in (*ENTER_KEYS, pygame.K_SPACE):
            if self.history_sel >= len(self.history_games):   # Back is focused
                self.go_menu(select="history")
            else:
                self.open_game_detail(self.history_sel)
        elif key in (pygame.K_UP, pygame.K_w):
            self.history_select(self.history_sel - 1)
        elif key in (pygame.K_DOWN, pygame.K_s):
            self.history_select(self.history_sel + 1)
        elif key in (pygame.K_LEFT, pygame.K_BACKSPACE):
            self.go_menu(select="history")
        elif key == pygame.K_PAGEUP:
            self.history_select(self.history_sel - HISTORY_ROWS)
        elif key == pygame.K_PAGEDOWN:
            self.history_select(min(self.history_sel + HISTORY_ROWS,
                                    max(0, len(self.history_games) - 1)))
        elif key == pygame.K_HOME:
            self.history_select(0)
        elif key == pygame.K_END:
            self.history_select(max(0, len(self.history_games) - 1))

    def history_row_at(self, pos):
        """Index of the game row under the mouse, or None."""
        x, y = pos
        if not 30 <= x <= WIDTH - 30 or y < HISTORY_TOP - 2:
            return None
        row = (y - (HISTORY_TOP - 2)) // HISTORY_ROW_H
        index = self.history_scroll + row
        if row < HISTORY_ROWS and index < len(self.history_games):
            return index
        return None

    def game_click(self, pos, button):
        game = self.game
        if button != 1:
            return
        for i, (_, action, rect) in enumerate(overlay_buttons(game)):
            if rect.collidepoint(pos):
                self.overlay_cursor = i
                self.overlay_activate(action)
                return

    # -- post-game overview -------------------------------------------------
    def open_overview(self):
        self.overview = build_overview(self.game)
        self.overview_cursor = 0  # Resume (paused) or Restart (game over)
        self.state = "overview"

    def overview_activate(self, action):
        game = self.game
        if action == "resume" and self.overview.get("vs"):
            if self.vs.net:
                self.vs.resume_me()          # starts the 3 second countdown for both
            else:
                self.vs.paused = False
            for inp in self.vs_input:
                inp.reset()
            self.state = "vs"
        elif action == "resume":
            game.paused = False
            self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
            self.state = "playing"
        elif action == "rematch" or (action == "restart" and self.overview.get("vs")):
            self.restart_vs()
        elif action == "restart":
            self.begin_game(new=True)
        elif action == "nudge":
            wait = self.vs.send_nudge() if isinstance(self.vs, NetMatch) else 0
            if wait:
                self.toast.show("Nudge sent already", f"You can nudge again in {wait} s.", warn=False)
            else:
                self.toast.show("Nudge sent", f"{self.vs.names[1]} has been given a friendly poke.",
                                warn=False)
        elif action == "settings":
            self.open_settings(from_pause=True)
        elif action == "back":
            self.state = "history"  # list keeps its scroll position and selection
        elif action == "board" and self.overview.get("vs"):
            self.state = "vs"       # back to the finished match
            self.vs_cursor = 1
        elif action == "board":
            self.state = "playing"  # the final stack, with the game-over buttons
            self.overlay_cursor = 1
        else:
            self.go_menu()

    def overview_key(self, key):
        over = self.overview["over"]
        buttons = overview_buttons(over, self.overview["history"], self.overview.get("vs"))
        if self.overview["history"]:
            if key in (pygame.K_ESCAPE, pygame.K_BACKSPACE, pygame.K_SPACE, *ENTER_KEYS):
                self.overview_activate("back")
            return
        watching = self.overview.get("vs") == "watch"
        if not over and not watching and "pause" in self.bindings.actions_for_key(key):
            self.overview_activate("resume")  # the pause key toggles pause
        elif key == pygame.K_ESCAPE:
            if not watching:             # (the opponent's pause: Esc won't throw the match away)
                self.go_menu()
        elif key in (pygame.K_LEFT, pygame.K_UP, pygame.K_a, pygame.K_w):
            self.overview_cursor = (self.overview_cursor - 1) % len(buttons)
        elif key in (pygame.K_RIGHT, pygame.K_DOWN, pygame.K_d, pygame.K_s):
            self.overview_cursor = (self.overview_cursor + 1) % len(buttons)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            self.overview_activate(buttons[self.overview_cursor][1])
        elif key == pygame.K_r and not watching:
            self.overview_activate("restart")

    def overlay_activate(self, action):
        game = self.game
        if action == "resume":
            game.paused = False
            self.held_dir, self.das_timer, self.soft_timer = 0, 0.0, 0.0
        elif action == "restart":
            self.begin_game(new=True)
        elif action == "overview":
            self.open_overview()
        else:
            self.go_menu()

    def on_mouse_move(self, pos):
        if self.hidden:
            if self.boss:
                self.boss.mouse_move(pos, *self.window_size())
        elif self.state == "menu":
            for i in range(len(self.menu_items())):
                if menu_rect(i).collidepoint(pos):
                    self.menu_cursor = i
        elif self.state == "playing":
            for i, (_, _, rect) in enumerate(overlay_buttons(self.game)):
                if rect.collidepoint(pos):
                    self.overlay_cursor = i
        elif self.state == "overview":
            for i, (_, _, rect) in enumerate(overview_buttons(self.overview["over"], self.overview["history"], self.overview.get("vs"))):
                if rect.collidepoint(pos):
                    self.overview_cursor = i
        elif self.state == "history":
            index = self.history_row_at(pos)
            if index is not None:
                self.history_sel = index
            elif history_back_rect().collidepoint(pos):
                self.history_sel = len(self.history_games)
        elif self.state in ("mode", "mode2", "mode3", "mode4"):
            for i in range(len(self.submenu_items())):
                if submenu_rect(i).collidepoint(pos):
                    self.sub_cursor = i
        elif self.state == "rules":
            for i in range(len(RULE_ROWS)):
                if rules_rect(i).collidepoint(pos):
                    self.rules_row = i
        elif self.state in ("net", "net_wait"):
            for i in range(len(self.net_rows())) if self.state == "net" else [0]:
                if (net_rect(i) if self.state == "net" else net_wait_rect()).collidepoint(pos):
                    self.net_row = i
        elif self.state == "vs":
            for i, (_, _, rect) in enumerate(vs_buttons(self.vs)):
                if rect.collidepoint(pos):
                    self.vs_cursor = i
        elif self.state == "vskeys" and not self.capturing:
            hit = self.vskeys_hit(pos)
            if hit:
                self.vk_row = hit[1]
                if hit[0] == "slot":
                    self.vk_col = hit[2]
        elif self.state == "settings" and not self.capturing:
            hit = self.settings_hit(pos)
            if hit:
                self.settings_row = hit[1]
                if hit[0] == "slot":
                    self.settings_col = hit[2]

    def on_mouse_down(self, event):
        if self.hidden:
            if event.button in (1, 2) and self.boss:
                self.boss.mouse_down(event.pos, event.button, *self.window_size())
            return
        if event.button not in (1, 3):  # ignore the wheel's legacy button events
            return
        if self.state == "menu":
            if event.button == 1:
                items = self.menu_items()
                for i in range(len(items)):
                    if menu_rect(i).collidepoint(event.pos):
                        self.menu_cursor = i
                        self.menu_activate(items[i][1])
                        return
        elif self.state == "dev":
            self.dev_click(event.pos, event.button)
        elif self.state == "settings":
            if (event.button == 1 and not self.capturing
                    and pygame.Rect(WIDTH // 2 - 90, 0, 180, 40).collidepoint(event.pos)):
                self.open_dev_from_settings()   # hidden: click the "Settings" title
            else:
                self.settings_click(event.pos, event.button)
        elif self.state in ("mode", "mode2", "mode3", "mode4"):
            if event.button == 1:
                for i, (_, action, _) in enumerate(self.submenu_items()):
                    if submenu_rect(i).collidepoint(event.pos):
                        self.sub_cursor = i
                        self.submenu_activate(action)
                        return
        elif self.state == "vskeys":
            self.vskeys_click(event.pos, event.button)
        elif self.state == "net":
            if event.button == 1:
                self.net_click(event.pos)
        elif self.state == "rules":
            if event.button in (1, 3):
                self.rules_click(event.pos)
        elif self.state == "net_wait":
            if event.button == 1 and net_wait_rect().collidepoint(event.pos):
                self.net_cancel()
        elif self.state == "vs":
            m = self.vs
            if event.button == 1 and m.waiting and not m.over:
                for _, i, rect in vs_ready_buttons(m):
                    if rect.collidepoint(event.pos):
                        m.mark_ready(i)
            elif (event.button == 1 and m.net and not m.over and not m.waiting
                    and vs_forfeit_rect().collidepoint(event.pos)):
                self.net_forfeit_ask()
            elif (event.button == 1 and not m.over and not m.before_start
                    and vs_pause_rect().collidepoint(event.pos)):
                self.vs_pause()
            elif event.button == 1:
                for i, (_, action, rect) in enumerate(vs_buttons(self.vs)):
                    if rect.collidepoint(event.pos):
                        self.vs_cursor = i
                        self.vs_activate(action)
                        break
        elif self.state == "history":
            if event.button == 1:
                if history_back_rect().collidepoint(event.pos):
                    self.go_menu(select="history")
                else:
                    index = self.history_row_at(event.pos)
                    if index is not None:
                        self.open_game_detail(index)
        elif self.state == "overview":
            if event.button == 1:
                for i, (_, action, rect) in enumerate(overview_buttons(self.overview["over"], self.overview["history"], self.overview.get("vs"))):
                    if rect.collidepoint(event.pos):
                        self.overview_cursor = i
                        self.overview_activate(action)
                        break
        else:
            self.game_click(event.pos, event.button)

    def on_mouse_up(self, event):
        if self.hidden and self.boss and event.button == 1:
            self.boss.mouse_up()

    def on_wheel(self, event):
        if self.hidden and self.boss:
            self.boss.wheel(event.y)
        elif self.state == "history":
            self.history_scroll_by(-event.y * 2)

    def assign(self, action, slot, key):
        """Bind a key. Conflicts get a reminder but are always allowed."""
        self.bindings.map[action][slot] = key
        self.bindings.save()
        group = "vs" if action.startswith(("p1_", "p2_")) else "solo"
        others = [ACTION_NAMES[a] for a in self.bindings.actions_for_key(key, group)
                  if a != action]
        if others:
            shown = others[:2]
            if len(others) > 2:
                shown.append(f"+{len(others) - 2} more")
            self.toast.show(
                "Conflicting keybind",
                f"{key_label(key)} is also bound to {', '.join(shown)}. "
                "Both will trigger.")

    def game_key(self, key):
        game = self.game
        if key == pygame.K_ESCAPE:
            self.go_menu()
            return
        buttons = overlay_buttons(game)
        if buttons and "pause" not in self.bindings.actions_for_key(key):
            if key in (pygame.K_UP, pygame.K_w):
                self.overlay_cursor = (self.overlay_cursor - 1) % len(buttons)
                return
            if key in (pygame.K_DOWN, pygame.K_s):
                self.overlay_cursor = (self.overlay_cursor + 1) % len(buttons)
                return
            if key in ENTER_KEYS or key == pygame.K_SPACE:
                self.overlay_activate(buttons[self.overlay_cursor][1])
                return
        if game.game_over:
            if key == pygame.K_r:
                self.begin_game(new=True)
            elif key == pygame.K_o:
                self.open_overview()
            return

        # A conflicting key triggers every action bound to it.
        for action in self.bindings.actions_for_key(key):
            if action == "pause":
                game.paused = not game.paused
            elif game.paused or self.solo_ai is not None:
                continue                     # (a CPU test game ignores the keyboard)
            elif action == "left":
                game.move(-1)
            elif action == "right":
                game.move(1)
            elif action == "cw":
                game.rotate(True)
            elif action == "ccw":
                game.rotate(False)
            elif action == "hard":
                game.hard_drop()
            elif action == "hold":
                game.hold()

    # -- play modes: Play > 1 Player / 2 Player > PvP / PvE -------------------
    SUBMENUS = {
        "mode": ("Play", [("1 Player", "solo", True), ("2 Player", "two", True),
                          ("Back", "back", True)]),
        "mode2": ("2 Player", [("PvP", "pvp", True), ("PvE", "pve", True),
                               ("Back", "back", True)]),
        "mode4": ("PvE - pick a difficulty",
                  [("Easy", "easy", True), ("Medium", "medium", True),
                   ("Hard", "hard", True), ("Match rules", "rules", True),
                   ("Back", "back", True)]),
        "mode3": ("PvP", [("Local - one keyboard", "local", True),
                          ("Online - LAN (host or join)", "online", True),
                          ("Match rules", "rules", True),
                          ("Back", "back", True)]),
    }

    def open_mode(self):
        self.state = "mode"
        self.sub_cursor = 0

    def submenu_items(self):
        return self.SUBMENUS[self.state][1]

    def submenu_activate(self, action):
        if action == "solo":
            self.solo_level = None           # a normal, human game
            self.begin_game(new=True)
        elif action == "two":
            self.state = "mode2"
            self.sub_cursor = 0
        elif action == "pvp":
            self.state = "mode3"
            self.sub_cursor = 0
        elif action == "local":
            self.begin_vs(None)
        elif action == "online":
            self.open_net()
        elif action == "rules":
            self.open_rules()
        elif action == "pve":
            self.state = "mode4"
            self.sub_cursor = 1          # Medium is the default highlight
        elif action in AI_LEVELS:
            self.begin_vs(action)
        else:
            self.submenu_back()

    def submenu_back(self):
        if self.state == "mode4":
            self.state = "mode2"
            self.sub_cursor = 1
        elif self.state == "mode3":
            self.state = "mode2"
            self.sub_cursor = 0
        elif self.state == "mode2":
            self.state = "mode"
            self.sub_cursor = 1
        else:
            self.go_menu(select="new")

    def submenu_key(self, key):
        if self.state in self.DEV_PAGES:    # hidden: Backspace x5 -> two-CPU test menu
            self.back_presses = self.back_presses + 1 if key == pygame.K_BACKSPACE else 0
            if self.back_presses >= 5:
                self.back_presses = 0
                self.dev_from = (self.state, self.sub_cursor)
                self.open_dev("duel")
                return
        items = self.submenu_items()
        if key in (pygame.K_UP, pygame.K_w):
            self.sub_cursor = (self.sub_cursor - 1) % len(items)
        elif key in (pygame.K_DOWN, pygame.K_s):
            self.sub_cursor = (self.sub_cursor + 1) % len(items)
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            self.submenu_activate(items[self.sub_cursor][1])
        elif key in (pygame.K_ESCAPE, pygame.K_LEFT) or (
                key == pygame.K_BACKSPACE and self.state not in self.DEV_PAGES):
            self.submenu_back()

    def draw_submenu(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        title, items = self.SUBMENUS[self.state]
        blit_centered(s, f.big.render(title, True, TEXT), WIDTH // 2, 120)
        for i, (label, _, enabled) in enumerate(items):
            selected = i == self.sub_cursor
            rect = submenu_rect(i)
            if selected:
                pygame.draw.rect(s, (34, 38, 50), rect, border_radius=10)
                pygame.draw.rect(s, ACCENT if enabled else (70, 74, 86), rect, 2,
                                 border_radius=10)
            color = (TEXT if selected else DIM) if enabled else (84, 88, 100)
            text = f.menu.render(label, True, color)
            s.blit(text, text.get_rect(center=rect.center))
        if self.state == "mode4":       # what the highlighted level is like
            action = items[self.sub_cursor][1]
            if action in AI_LEVELS:
                blit_centered(s, f.small.render(AI_LEVELS[action]["blurb"], True, DIM),
                              WIDTH // 2, 470)
        blit_centered(s, f.small.render(
            "Up/Down or mouse to select, Enter or click to confirm, Esc: back",
            True, DIM), WIDTH // 2, HEIGHT - 70)

    # -- 2 player match -------------------------------------------------------
    def restart_vs(self):
        """Rematch / Restart: online needs both players to agree first."""
        if isinstance(self.vs, NetMatch):
            m = self.vs
            if m.session.closed:
                self.toast.show("Opponent disconnected", "Go back to the menu.", warn=False)
                return
            if not m.rematch_me:
                m.rematch_me = True
                m.session.send({"t": "rematch"})
            self.state = "vs"
            self.vs_cursor = 0
        else:
            self.begin_vs(self.vs_ai, self.vs_ai_left)

    def begin_vs(self, ai=None, ai_left=None):
        self.vs_ai = ai
        self.vs_ai_left = ai_left
        self.vs = VsMatch(ai, ai_left, self.rules)
        for inp in self.vs_input:
            inp.reset()
        self.vs_cursor = 0
        self.state = "vs"
        if ai and self.bindings.conflicts():
            self.toast.show("Conflicting keybinds",
                            "Some keys trigger more than one action. "
                            "You can change them in Settings.")
        elif not ai and self.bindings.conflicts("vs"):
            self.toast.show("Conflicting keybinds",
                            "Some 2 player keys trigger more than one action. "
                            "Fix them in Settings > 2 Player Controls.")

    def make_canvas(self):
        try:
            return pygame.Surface(self.logical)
        except (AttributeError, TypeError):
            return None

    def window_size(self):
        try:
            return self.window.get_size()
        except AttributeError:
            return self.logical

    def sync_window(self):
        """The two-board screen needs a wider canvas than everything else. (Until you
        resize the window yourself it follows that size; after that it just scales.)"""
        wide = self.state == "vs"
        if wide != self.wide:
            self.wide = wide
            self.logical = (VS_W if wide else WIDTH, HEIGHT)
            if not self.user_resized:
                self.window = pygame.display.set_mode(self.logical, getattr(pygame, "RESIZABLE", 0))
                self.win_size_set = self.logical
            self.screen = self.make_canvas() or self.window
            self.grace_until = pygame.time.get_ticks() + 800   # ignore resize focus noise

    def present(self):
        """Show the frame: scale the game canvas into the (resizable) window."""
        try:
            win = pygame.display.get_surface() or self.window
            ww, wh = win.get_size()
        except AttributeError:
            pygame.display.flip()
            return
        self.window = win
        if (ww, wh) != self.win_size_set:                    # the player resized the window
            self.user_resized = True
            self.grace_until = pygame.time.get_ticks() + 800
            if ww < 320 or wh < 300:
                win = pygame.display.set_mode((max(320, ww), max(300, wh)), pygame.RESIZABLE)
                self.window = win
                ww, wh = win.get_size()
            self.win_size_set = (ww, wh)
        if not (self.hidden and self.boss) and self.screen is not win:
            lw, lh = self.logical
            k = min(ww / lw, wh / lh)
            nw, nh = max(1, int(lw * k)), max(1, int(lh * k))
            ox, oy = (ww - nw) // 2, (wh - nh) // 2
            self.view = (ox, oy, k)
            if (nw, nh) != (ww, wh):
                win.fill((0, 0, 0))
            if (nw, nh) == (lw, lh):
                win.blit(self.screen, (ox, oy))
            else:
                win.blit(pygame.transform.smoothscale(self.screen, (nw, nh)), (ox, oy))
        pygame.display.flip()

    def to_canvas(self, event):
        """Mouse events arrive in window pixels; the game works in canvas pixels."""
        if self.hidden or self.screen is self.window or not hasattr(event, "pos"):
            return event
        ox, oy, k = self.view
        pos = (int((event.pos[0] - ox) / k), int((event.pos[1] - oy) / k))
        return pygame.event.Event(event.type, {**event.dict, "pos": pos})

    def on_vs_over(self):
        """The match just ended: remember it in the history, once."""
        m = self.vs
        self.vs_end_at = pygame.time.get_ticks()
        self.vs_cursor = 0
        if not m.logged:
            m.logged = True
            if not m.test:                 # test-menu matches stay out of the history
                add_game(vs_entry(m), self.history_size)

    def vs_activate(self, action):
        m = self.vs
        if action == "resume":
            m.paused = False
            for inp in self.vs_input:
                inp.reset()
        elif action in ("restart", "rematch"):
            self.restart_vs()
        elif action == "stats":
            self.open_vs_overview()
        else:
            self.go_menu()

    def open_vs_overview(self, paused=False):
        watch = self.vs.net and paused and self.vs.pause_by == 1
        self.overview = build_vs_overview(clean_game(vs_entry(self.vs)),
                                          paused="watch" if watch else paused)
        if self.vs.net and paused:
            m = self.vs
            self.overview["vs"] = "watch" if watch else "net"
            who = 1 if watch else 0                  # who paused (0 = me)
            self.overview["title"] = "You paused" if who == 0 else f"{m.names[1]} paused"
            self.overview["title_color"] = VS_COLORS[who]
            self.overview["note"] = ""
            if watch:
                self.overview["title"] += " - waiting"
            self.overview["rows"].append(("Pauses left", f"{m.pauses_left()}",
                                          f"{m.opp_pauses}", 0))
        self.overview_cursor = 0
        self.state = "overview"

    def vs_pause(self):
        """The pause key or the Pause button. Online pauses are limited (3 at a
        time, one more earned per minute of play); the opponent is told."""
        m = self.vs
        if m.over or m.before_start:
            return
        if m.net:
            if not m.live:
                return
            if m.pauses_left() < 1:
                self.toast.show("No pauses left",
                                f"You earn one every minute played - next in {m.seconds_to_next_pause()} s.",
                                warn=False)
                return
            m.pause_me()
        else:
            m.paused = True
        self.vs_cursor = 0

    def vs_key(self, key):
        m = self.vs
        acts = self.bindings.actions_for_key(key)
        buttons = vs_buttons(m)
        if key == pygame.K_ESCAPE:
            if m.over or m.waiting:
                self.go_menu()               # (before the start there is nothing to forfeit)
            elif m.net:
                self.net_forfeit_ask()
            else:
                m.paused = True
                self.vs_cursor = 0
            return
        if m.waiting:                        # the ready check: hard drop = I'm ready
            for action in acts:
                if m.solo_keys and action == "hard" and m.humans:
                    m.mark_ready(m.humans[0])
                elif action in ("p1_hard", "p2_hard") and not m.solo_keys:
                    idx = int(action[1]) - 1
                    if idx in m.humans:
                        m.mark_ready(idx)
            return
        if buttons:
            if m.over and pygame.time.get_ticks() < self.vs_end_at + VS_INPUT_LOCK * 1000:
                return          # players are still mashing keys
            if key in (pygame.K_UP, pygame.K_w):
                self.vs_cursor = (self.vs_cursor - 1) % len(buttons)
            elif key in (pygame.K_DOWN, pygame.K_s):
                self.vs_cursor = (self.vs_cursor + 1) % len(buttons)
            elif key in ENTER_KEYS or key == pygame.K_SPACE:
                self.vs_activate(buttons[self.vs_cursor][1])
            elif key == pygame.K_r and m.over:
                self.vs_activate("rematch")
            return
        for action in acts:
            if action == "pause":
                self.vs_pause()
                return
            if m.before_start or m.resume_in > 0:
                continue
            if m.solo_keys:              # one person: their single player keys
                if action not in ("left", "right", "cw", "ccw", "hard", "hold"):
                    continue
                game, name = m.players[m.humans[0]], action
            elif action.startswith(("p1_", "p2_")):
                idx = int(action[1]) - 1
                if idx not in m.humans:  # a CPU's board ignores keys
                    continue
                game, name = m.players[idx], action[3:]
            else:
                continue
            if name == "left":
                game.move(-1)
            elif name == "right":
                game.move(1)
            elif name == "cw":
                game.rotate(True)
            elif name == "ccw":
                game.rotate(False)
            elif name == "hard":
                game.hard_drop()
            elif name == "hold":
                game.hold()
            if m.check_end():
                self.on_vs_over()
                return

    def update_vs(self, dt, keys=True):
        m = self.vs
        if m is None:
            return
        if m.live and keys:
            pressed = pygame.key.get_pressed()
            for i, game in enumerate(m.players):
                if m.net and i == 1:
                    continue                                 # their board arrives by network
                if m.controllers[i] is not None:
                    m.controllers[i].update(dt, game)        # a computer's board
                else:
                    prefix = "" if m.solo_keys else f"p{i + 1}_"    # PvE / online: your solo keys
                    self.vs_input[i].update(dt, pressed, game, self.bindings, prefix)
                if m.check_end():
                    break
        m.update(dt)      # countdown, gravity and locking
        if m.net and m.over and not m.over_seen:
            m.over_seen = True
            self.vs_end_at = pygame.time.get_ticks()
            self.vs_cursor = 0
        if m.over and not m.logged:
            if not m.net or m.ready_to_log():
                self.on_vs_over()
        elif m.paused and not m.over:
            self.open_vs_overview(paused=True)   # the overview is the pause screen

    # -- 2 player controls page -------------------------------------------------
    def open_vskeys(self):
        self.state = "vskeys"
        self.vk_row = 0
        self.vk_col = 0
        self.capturing = False

    def vk_action(self, row, col):
        return f"p{col + 1}_{VS_ACTIONS[row][0]}"

    def vskeys_back(self):
        self.state = "settings"
        self.settings_row = len(ACTIONS) + 2
        self.capturing = False

    def vskeys_activate(self, row):
        if row == len(VS_ACTIONS):
            self.bindings.reset_vs()
            self.toast.show("2 Player keys reset",
                            "Restored the default 2 player controls.", warn=False)
        else:
            self.vskeys_back()

    def vskeys_key(self, key):
        n = len(VS_ACTIONS)
        if self.capturing:
            self.capturing = False
            if key != pygame.K_ESCAPE:
                self.assign(self.vk_action(self.vk_row, self.vk_col), 0, key)
            return
        if key == pygame.K_ESCAPE:
            self.vskeys_back()
        elif key == pygame.K_UP:
            self.vk_row = (self.vk_row - 1) % (n + 2)
        elif key == pygame.K_DOWN:
            self.vk_row = (self.vk_row + 1) % (n + 2)
        elif key in (pygame.K_LEFT, pygame.K_RIGHT) and self.vk_row < n:
            self.vk_col ^= 1
        elif key in ENTER_KEYS or key == pygame.K_SPACE:
            if self.vk_row < n:
                self.capturing = True
            else:
                self.vskeys_activate(self.vk_row)
        elif key in (pygame.K_DELETE, pygame.K_BACKSPACE) and self.vk_row < n:
            self.bindings.map[self.vk_action(self.vk_row, self.vk_col)][0] = None
            self.bindings.save()

    def vskeys_hit(self, pos):
        """What is under the mouse on the 2 player controls page: (kind, row, col)."""
        n = len(VS_ACTIONS)
        for i in range(n):
            for col in (0, 1):
                if vk_slot_rect(i, col).collidepoint(pos):
                    return ("slot", i, col)
            if pygame.Rect(30, ROW_TOP + i * ROW_H, WIDTH - 60, ROW_H - 2).collidepoint(pos):
                return ("row", i, None)
        for j in (0, 1):
            if vk_button_rect(j).collidepoint(pos):
                return ("button", n + j, None)
        return None

    def vskeys_click(self, pos, button):
        hit = self.vskeys_hit(pos)
        if self.capturing:
            was = (self.vk_row, self.vk_col)
            self.capturing = False
            if (not hit or hit[0] != "slot" or button != 1
                    or (hit[1], hit[2]) == was):
                return
        if not hit:
            return
        kind, row, col = hit
        self.vk_row = row
        if kind == "slot":
            self.vk_col = col
            if button == 1:
                self.capturing = True
            else:
                self.bindings.map[self.vk_action(row, col)][0] = None
                self.bindings.save()
        elif kind == "button" and button == 1:
            self.vskeys_activate(row)

    def draw_vskeys(self):
        s, f = self.screen, self.fonts
        n = len(VS_ACTIONS)
        s.fill(BG)
        self.drifters.draw(s)
        blit_centered(s, f.big.render("2 Player Controls", True, TEXT), WIDTH // 2, 18)
        hint = ("Press the new key, or Esc / click to cancel" if self.capturing else
                "Enter or click: rebind    Delete or right-click: clear    Esc: back")
        blit_centered(s, f.small.render(hint, True, DIM), WIDTH // 2, 74)
        blit_centered(s, f.small.render(
            "Local 2 player only. PvE and online play use your single player keys.",
            True, DIM), WIDTH // 2, 90)
        for i, x in enumerate(VK_X):
            h = f.small.render(f"PLAYER {i + 1}", True, VS_COLORS[i])
            s.blit(h, (x + (VK_W - h.get_width()) // 2, 106))

        conflicts = self.bindings.conflicts("vs")
        for i, (_, name) in enumerate(VS_ACTIONS):
            y = ROW_TOP + i * ROW_H
            row_selected = i == self.vk_row
            if row_selected:
                pygame.draw.rect(s, (30, 34, 46), (30, y, WIDTH - 60, ROW_H - 2),
                                 border_radius=8)
            s.blit(f.normal.render(name, True, TEXT if row_selected else DIM), (50, y + 3))
            for col in (0, 1):
                key = self.bindings.map[self.vk_action(i, col)][0]
                box = vk_slot_rect(i, col)
                is_cursor = row_selected and col == self.vk_col
                waiting = is_cursor and self.capturing
                fill, border, color = (28, 31, 40), (50, 54, 66), TEXT
                if key in conflicts:
                    fill, border, color = (64, 26, 32), DANGER, (255, 150, 155)
                if is_cursor:
                    border = WARN if waiting else ACCENT
                if waiting:
                    fill = (50, 44, 24)
                pygame.draw.rect(s, fill, box, border_radius=6)
                pygame.draw.rect(s, border, box, 2 if is_cursor else 1, border_radius=6)
                text = f.small.render("Press key..." if waiting else key_label(key),
                                      True, color)
                s.blit(text, text.get_rect(center=box.center))

        blit_centered(s, f.small.render(
            "Pause, Boss Key and Hackertype are shared - change them in Settings.",
            True, DIM), WIDTH // 2, ROW_TOP + n * ROW_H + 24)
        for j, label in enumerate(("Reset 2 Player Controls", "Back")):
            rect = vk_button_rect(j)
            selected = self.vk_row == n + j
            if selected:
                pygame.draw.rect(s, (34, 38, 50), rect, border_radius=8)
                pygame.draw.rect(s, ACCENT, rect, 2, border_radius=8)
            text = f.normal.render(label, True, TEXT if selected else DIM)
            s.blit(text, text.get_rect(center=rect.center))
        if conflicts:
            blit_centered(s, f.small.render(
                "Red keys are shared by more than one 2 player action (allowed).",
                True, (255, 150, 155)), WIDTH // 2, 540)

    # -- per-frame update ---------------------------------------------------
    def current_dir(self, pressed):
        left = self.bindings.is_down("left", pressed)
        right = self.bindings.is_down("right", pressed)
        if left and not right:
            return -1
        if right and not left:
            return 1
        return 0

    def update(self, dt):
        self.net_pump(dt)       # online messages keep flowing on every screen
        if self.hidden:
            if self.boss:
                self.boss.tick(dt * 1000)  # cursor blink
                try:                       # held Backspace / Delete keep deleting
                    down = pygame.key.get_pressed()
                    self.boss.hold_delete(dt, down[pygame.K_BACKSPACE], down[pygame.K_DELETE],
                                          bool(pygame.key.get_mods() & pygame.KMOD_CTRL))
                except (TypeError, IndexError, AttributeError):
                    pass
            if isinstance(self.vs, NetMatch) and self.state == "vs":
                self.update_vs(dt, keys=False)   # an online match can't be paused
            return
        self.toast.update(dt)
        self.drifters.update(dt)
        if self.state == "vs":
            self.update_vs(dt)
            return
        if self.state == "dev" and self.dev_mode == "live_vs" and self.vs.net:
            self.update_vs(dt, keys=False)       # the opponent keeps playing
            return
        if self.state != "playing":
            return

        game = self.game
        if not (game.paused or game.game_over):
            self.overlay_cursor = 0  # next pause / game-over starts on the first button
            if self.solo_ai is not None:
                self.solo_ai.update(dt, game)        # the computer plays this board
                pressed = None
            else:
                pressed = pygame.key.get_pressed()

            # Auto-repeat for sideways movement. The first step happens on
            # KEYDOWN; this handles holding the key.
            direction = self.current_dir(pressed) if pressed is not None else 0
            if direction != self.held_dir:
                self.held_dir, self.das_timer = direction, 0.0
            if self.held_dir:
                self.das_timer += dt
                while self.das_timer >= DAS:
                    self.das_timer -= ARR
                    game.move(self.held_dir)

            # Soft drop while the key is held
            if pressed is not None and self.bindings.is_down("soft", pressed):
                self.soft_timer += dt
                while self.soft_timer >= SOFT_INTERVAL:
                    self.soft_timer -= SOFT_INTERVAL
                    game.soft_drop()
            else:
                self.soft_timer = 0.0

        game.update(dt)

        # the overview is the pause screen, and it also appears when a game ends
        if game.game_over:
            if not self.over_shown:
                self.over_shown = True
                self.open_overview()
        elif game.paused:
            self.open_overview()

    # -- drawing ------------------------------------------------------------
    def draw_menu(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)

        # TETRIS, one color per letter
        palette = list(COLORS.values())
        letters = [f.title.render(ch, True, palette[i % len(palette)])
                   for i, ch in enumerate("TETRIS")]
        gap = 6
        x = (WIDTH - (sum(l.get_width() for l in letters)
                      + gap * (len(letters) - 1))) // 2
        for surf in letters:
            s.blit(surf, (x, 90))
            x += surf.get_width() + gap

        best = max(self.game.high_score, self.game.score)
        if best > 0:
            blit_centered(s, f.normal.render(f"High Score: {best}", True, WARN),
                          WIDTH // 2, 190)

        for i, (label, _) in enumerate(self.menu_items()):
            selected = i == self.menu_cursor
            rect = menu_rect(i)
            if selected:
                pygame.draw.rect(s, (34, 38, 50), rect, border_radius=10)
                pygame.draw.rect(s, ACCENT, rect, 2, border_radius=10)
            text = f.menu.render(label, True, TEXT if selected else DIM)
            s.blit(text, text.get_rect(center=rect.center))

        blit_centered(s, f.small.render(
            "Up/Down or mouse to select, Enter or click to confirm", True, DIM),
            WIDTH // 2, HEIGHT - 28)

    def draw_history(self):
        s, f = self.screen, self.fonts
        s.fill(BG)
        self.drifters.draw(s)
        games = self.history_games
        best = max(self.game.high_score, self.game.score)

        blit_centered(s, f.big.render("History", True, TEXT), WIDTH // 2, 18)
        blit_centered(s, f.small.render(
            f"Last {len(games)} of up to {self.history_size} games      "
            f"Best score: {best:,}", True, DIM), WIDTH // 2, 76)

        for label, x, align in HISTORY_COLUMNS:
            head = f.small.render(label, True, DIM)
            s.blit(head, (x - head.get_width() if align == "right" else x, 108))

        if not games:
            blit_centered(s, f.normal.render(
                "No games yet - finish one and it shows up here.", True, DIM),
                WIDTH // 2, 250)

        shown = games[self.history_scroll:self.history_scroll + HISTORY_ROWS]
        for i, game in enumerate(shown):
            y = HISTORY_TOP + i * HISTORY_ROW_H
            if (self.history_scroll + i) % 2 == 0:
                pygame.draw.rect(s, (24, 27, 35), (30, y - 2, WIDTH - 60, HISTORY_ROW_H - 2),
                                 border_radius=6)
            if self.history_scroll + i == self.history_sel:
                pygame.draw.rect(s, (34, 38, 50), (30, y - 2, WIDTH - 60, HISTORY_ROW_H - 2),
                                 border_radius=6)
                pygame.draw.rect(s, ACCENT, (30, y - 2, WIDTH - 60, HISTORY_ROW_H - 2),
                                 1, border_radius=6)
            is_best = game["mode"] == "solo" and game["score"] > 0 and game["score"] == best
            if game["mode"] in ("pvp", "pve"):
                a, b = (p["score"] for p in game["vs"]["players"])
                if game["mode"] == "pve":
                    who = {"p1 won": "won", "p2 won": "lost"}.get(game["result"], "draw")
                    tag = f"PvE {AI_LEVELS[game['vs']['ai']]['label']}: {who}"
                elif game["vs"].get("names"):
                    who = {"p1 won": "won", "p2 won": "lost"}.get(game["result"], "draw")
                    tag = fit_text(self.fonts.small, f"vs {game['vs']['names'][1]}: {who}", 150)
                else:
                    who = {"p1 won": "P1 won", "p2 won": "P2 won"}.get(game["result"], "Draw")
                    tag = f"PvP: {who}"
                cells = (format_when(game["when"]), f"{a} - {b}", "-", "-",
                         fmt_time(game["seconds"]), tag)
            else:
                cells = (format_when(game["when"]), f"{game['score']:,}", str(game["lines"]),
                         str(game["level"]), fmt_time(game["seconds"]),
                         "Topped out" if game["result"] == "topped out" else "Quit")
            for (label, x, align), text in zip(HISTORY_COLUMNS, cells):
                color = ACCENT if (is_best and label == "Score") else TEXT
                surf = f.small.render(text, True, color)
                s.blit(surf, (x - surf.get_width() if align == "right" else x, y + 2))

        if len(games) > HISTORY_ROWS:
            track = pygame.Rect(WIDTH - 22, HISTORY_TOP, 6, HISTORY_ROWS * HISTORY_ROW_H)
            pygame.draw.rect(s, (30, 34, 46), track, border_radius=3)
            thumb_h = max(16, track.h * HISTORY_ROWS // len(games))
            most = len(games) - HISTORY_ROWS
            thumb_y = track.y + (track.h - thumb_h) * self.history_scroll // most
            pygame.draw.rect(s, ACCENT, (track.x, thumb_y, track.w, thumb_h), border_radius=3)

        blit_centered(s, f.small.render(
            "Up/Down or wheel: browse     Enter or click: all stats     Esc or Left: back", True, DIM),
            WIDTH // 2, 508)
        rect = history_back_rect()
        focused = self.history_sel >= len(games)
        pygame.draw.rect(s, (34, 38, 50) if focused else BG, rect, border_radius=8)
        pygame.draw.rect(s, ACCENT if focused else (50, 54, 66), rect, 2, border_radius=8)
        text = f.normal.render("Back", True, TEXT if focused else DIM)
        s.blit(text, text.get_rect(center=rect.center))

    def draw_settings(self):
        s, f = self.screen, self.fonts
        n = len(ACTIONS)
        s.fill(BG)
        self.drifters.draw(s)

        blit_centered(s, f.big.render("Settings", True, TEXT), WIDTH // 2, 18)
        hint = ("Press the new key, or Esc / click to cancel" if self.capturing else
                "Enter or click: rebind    Delete or right-click: clear    Esc: back")
        blit_centered(s, f.small.render(hint, True, DIM), WIDTH // 2, 74)

        for x, label in zip(SLOT_X, ("PRIMARY", "SECONDARY")):
            h = f.small.render(label, True, DIM)
            s.blit(h, (x + (SLOT_W - h.get_width()) // 2, 106))

        conflicts = self.bindings.conflicts()
        for i, (action, name) in enumerate(ACTIONS):
            y = ROW_TOP + i * ROW_H
            row_selected = i == self.settings_row
            if row_selected:
                pygame.draw.rect(s, (30, 34, 46),
                                 (30, y, WIDTH - 60, ROW_H - 2),
                                 border_radius=8)
            s.blit(f.normal.render(name, True, TEXT if row_selected else DIM),
                   (50, y + 3))

            for col in (0, 1):
                key = self.bindings.map[action][col]
                box = settings_slot_rect(i, col)
                is_cursor = row_selected and col == self.settings_col
                waiting = is_cursor and self.capturing

                fill, border, color = (28, 31, 40), (50, 54, 66), TEXT
                if key in conflicts:
                    fill, border, color = (64, 26, 32), DANGER, (255, 150, 155)
                if is_cursor:
                    border = WARN if waiting else ACCENT
                if waiting:
                    fill = (50, 44, 24)
                label = "Press key..." if waiting else key_label(key)

                pygame.draw.rect(s, fill, box, border_radius=6)
                pygame.draw.rect(s, border, box, 2 if is_cursor else 1,
                                 border_radius=6)
                text = f.small.render(label, True, color)
                s.blit(text, text.get_rect(center=box.center))

        # how many past games to remember
        y = ROW_TOP + n * ROW_H
        row_selected = self.settings_row == n
        if row_selected:
            pygame.draw.rect(s, (30, 34, 46), (30, y, WIDTH - 60, ROW_H - 2),
                             border_radius=8)
        s.blit(f.normal.render("Games Remembered", True, TEXT if row_selected else DIM),
               (50, y + 3))
        box = history_stepper_rect()
        pygame.draw.rect(s, (28, 31, 40), box, border_radius=6)
        pygame.draw.rect(s, ACCENT if row_selected else (50, 54, 66), box,
                         2 if row_selected else 1, border_radius=6)
        value = f.small.render(str(self.history_size), True, TEXT)
        s.blit(value, value.get_rect(center=box.center))
        for glyph, gx in (("<", box.x + 14), (">", box.right - 14)):
            arrow = f.small.render(glyph, True, ACCENT if row_selected else DIM)
            s.blit(arrow, arrow.get_rect(center=(gx, box.centery)))
        s.blit(f.small.render("past games to keep", True, DIM), (SLOT_X[1], y + 5))

        for j, label in enumerate(("Reset Keybinds", "2 Player Controls", "Back")):
            rect = settings_button_rect(j)
            selected = self.settings_row == n + 1 + j
            if selected:
                pygame.draw.rect(s, (34, 38, 50), rect, border_radius=8)
                pygame.draw.rect(s, ACCENT, rect, 2, border_radius=8)
            text = f.normal.render(label, True, TEXT if selected else DIM)
            s.blit(text, text.get_rect(center=rect.center))

        if conflicts:
            blit_centered(s, f.small.render(
                "Red keys are shared by more than one action (allowed).",
                True, (255, 150, 155)), WIDTH // 2, 570)

    def draw(self):
        if self.hidden and self.boss:
            self.boss.draw(self.window)
            return
        if self.state == "playing":
            draw_game(self.screen, self.game, self.bindings, self.fonts,
                      self.overlay_cursor)
        elif self.state == "menu":
            self.draw_menu()
        elif self.state == "history":
            self.draw_history()
        elif self.state == "overview":
            draw_overview(self.screen, self.fonts, self.overview, self.overview_cursor)
        elif self.state in ("mode", "mode2", "mode3", "mode4"):
            self.draw_submenu()
        elif self.state == "vskeys":
            self.draw_vskeys()
        elif self.state == "dev":
            self.draw_dev()
        elif self.state == "net":
            self.draw_net()
        elif self.state == "rules":
            self.draw_rules()
        elif self.state == "net_wait":
            self.draw_net_wait()
        elif self.state == "vs":
            draw_vs(self.screen, self.vs, self.bindings, self.fonts, self.vs_cursor)
        else:
            self.draw_settings()
        self.toast.draw(self.screen, self.fonts)
        tag = key_cap_font().render(f"v{VERSION}", True, (96, 100, 114))
        self.screen.blit(tag, tag.get_rect(bottomright=((VS_W if self.wide else WIDTH) - 6, HEIGHT - 4)))

    # -- main loop ----------------------------------------------------------
    def run(self):
        while True:
            # Clamp dt so a stalled window can't cause a burst of game steps
            dt = min(self.clock.tick(60) / 1000.0, 0.1)

            for event in pygame.event.get():
                if event.type == pygame.QUIT:
                    self.quit()
                elif event.type == pygame.WINDOWFOCUSLOST:
                    self.on_focus_lost()
                elif event.type == pygame.WINDOWMINIMIZED:
                    self.enter_hidden()
                elif event.type == pygame.KEYDOWN:
                    self.last_unicode = getattr(event, "unicode", "") or ""
                    self.on_key(event.key)
                elif event.type == pygame.MOUSEMOTION:
                    self.on_mouse_move(self.to_canvas(event).pos)
                elif event.type == pygame.MOUSEBUTTONDOWN:
                    self.on_mouse_down(self.to_canvas(event))
                elif event.type == pygame.MOUSEBUTTONUP:
                    self.on_mouse_up(self.to_canvas(event))
                elif event.type == pygame.MOUSEWHEEL:
                    self.on_wheel(event)

            self.sync_window()
            self.update(dt)
            self.draw()
            self.present()
            if self.minimize_at is not None and pygame.time.get_ticks() >= self.minimize_at:
                self.minimize_at = None
                pygame.display.iconify()   # the decoy has been on screen by now


def main():
    App().run()


if __name__ == "__main__":
    main()
