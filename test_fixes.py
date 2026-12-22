"""Regression checks for fixed bugs. Uses a temporary folder, never your real saves.
Run: python test_fixes.py"""
import os
import socket
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

os.environ["SDL_VIDEODRIVER"] = "dummy"
import pygame

import tetrisnew as T

folder = tempfile.TemporaryDirectory()
T.HISTORY_FILE = Path(folder.name, "history.json")
T.KEYBINDS_FILE = Path(folder.name, "keybinds.json")
T.LEGACY_HIGHSCORE_FILE = Path(folder.name, "old.json")


def online():
    app = T.App()
    app.net = SimpleNamespace(my_name="A", opp_name="B", role="join", closed=False, link=None,
                              state="ready", send=lambda msg: None, poll=list, close=lambda: None)
    app.net_begin_match(5)
    app.vs.waiting, app.vs.start_in = False, 0
    return app, app.vs


# restarting from the pause screen keeps a new high score
app = T.App()
app.begin_game(new=True)
app.game.score, app.game.pieces, app.game.paused = 5000, 3, True
app.update(0.01)
app.on_key(pygame.K_r)
assert T.load_high_score() == app.game.high_score == 5000

# a superscript digit in the Port box is ignored
app.open_net()
app.net_row, app.last_unicode = 1, "\u00b2"
app.on_key(178)
assert app.net_cfg["port"] == T.NET_DEFAULT_PORT

# keys do nothing while a CPU plays your online board
app, match = online()
match.set_level(0, "easy")
app.on_key(pygame.K_LEFT)

# R on an online pause screen doesn't ask for a rematch
app, match = online()
match.pause_me()
app.update(0.01)
app.on_key(pygame.K_r)
assert not match.rematch_me

# topping out with a hard drop waits for the opponent's numbers before logging
app, match = online()
game = match.players[0]
game.board = [[None] * T.COLS] * 2 + [[T.GARBAGE_COLOR] * 9 + [None] for _ in range(18)]
while not match.over:
    app.on_key(pygame.K_RETURN)
assert not match.logged

# both players topping out at the same moment is a draw for both
match.handle({"t": "over"})
assert match.winner == 0

# a pause that arrives while my countdown is still finishing counts
app, match = online()
match.resume_in = 0.05
match.handle({"t": "pause", "pz": 2})
assert match.paused

# malformed messages are ignored
snap, stats = match.snapshot(), T.vs_player_data(match.players[0], 1.0)
for bad in (dict(snap, p=[[1], 0, 0, [[0, 0]] * 4]), dict(snap, q=[{}]), dict(snap, h=[1]),
            {"t": "stats", "d": dict(stats, score_curve=[10 ** 400] * (T.VS_SAMPLES + 1))}):
    match.handle(bad)
assert match.remote_data is None
ours, theirs = socket.socketpair()
link = T.NetLink(ours)
theirs.sendall(b"[" * 100000 + b'\n{"t":"po","ts":1' + b"0" * 400 + b'}\n{"t":"ready"}\n')
got, deadline = [], time.monotonic() + 5
while not got and time.monotonic() < deadline:
    got = link.poll()
assert got == [{"t": "ready"}]
ours.close()
theirs.close()

# damaged save files don't stop the game
T.merge_history_files({"games": 5}, {"games": [{"when": ["x"]}]}, True)
assert T.clean_game({"mode": "pve", "vs": {"ai": [1]}})["vs"] is None
T.update_config(keybinds={"left": [10 ** 20, None]})
assert T.Bindings().map["left"] == [None, None]

# editor: the cursor stays inside the file
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("one\n\ntwo\n")
tab.sel, tab.caret = ((1, 0), (3, 0)), (3, 0)
tab.move_lines(1)                        # the highlight ended on the last line
assert tab.caret == (3, 3) and tab.selected_text() == "\ntwo"
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("one\n\ntwo")
tab.sel, tab.caret = ((1, 0), (2, 3)), (2, 3)
tab.indent_lines()                       # the blank line isn't indented
assert tab.sel == ((1, 0), (2, 7)) and tab.caret == (2, 7)
editor = T.FakeEditor()
editor.tabs, editor.active = [tab], 0
tab.sel, tab.caret = ((2, 4), (2, 7)), (2, 7)
editor.open_find(True)
editor.find["r"] = ""
editor.find_replace(everything=True)
assert tab.text(2) == "    " and tab.caret == (2, 4) and tab.sel is None
folder.cleanup()
print("ok")
