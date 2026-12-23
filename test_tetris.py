"""Checks the computer player's drop logic against a slow, obvious version, and that
online attacks of every size the match rules allow arrive.
Run: python test_tetris.py"""
import random
from types import SimpleNamespace

from tetrisnew import AI_LEVELS, COLS, ROWS, RULE_LIMITS, SHAPES, NetMatch, ai_options


def slow_land(grid, cells, x):
    def fits(y):
        return all(y + cy < ROWS and not grid[y + cy][x + cx] for cx, cy in cells)
    y = 0
    while fits(y):
        y += 1
    return y - 1


rng = random.Random(1)
for _ in range(200):
    top = rng.randint(0, ROWS)
    grid = [[y >= top and rng.random() < 0.7 for _ in range(COLS)] for y in range(ROWS)]
    before = [row[:] for row in grid]
    for kind in SHAPES:
        for _, cells, x, y, after in ai_options(grid, kind, AI_LEVELS["hard"]):
            assert y == slow_land(grid, cells, x)
            filled = sum(map(sum, grid)) + 4 - sum(map(sum, after))
            assert len(after) == ROWS and filled % COLS == 0      # only whole rows vanish
    assert grid == before                                         # planning never edits the board

session = SimpleNamespace(my_name="A", opp_name="B", role="host", closed=False,
                          send=lambda msg: None)
match, most = NetMatch(session, 1), max(RULE_LIMITS[f"a{n}"][1] for n in range(1, 5))
for rows in range(1, most + 1):
    match.players[0].pending = 0
    match.handle({"t": "g", "n": rows})
    assert match.players[0].pending == rows
for bad in (0, -1, most + 1, True, "3", None):
    match.handle({"t": "g", "n": bad})
    assert match.players[0].pending == most
print("ok")
