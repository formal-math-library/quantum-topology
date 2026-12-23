import Canon.FiniteTypeFoundations.QTangleIntegral.Presents

/-!
# The diagrams of the relations between crossings, maxima and minima

For each relation of the ribbon category of framed tangles two q-tangle diagrams with the same
boundary words, one for each side. A letter is `true` for a strand directed upwards, so it is the
negation of the sign of the slab.

## Main definitions

* `FiniteTypeFoundations.Relations.strand`, `pair`: vertical strands.
* `FiniteTypeFoundations.Relations.doubleCrossing`, `braidLeft`, `braidRight`: crossings only.
* `FiniteTypeFoundations.Relations.cupSlideOver`, `cupSlideUnder`, `cupBeforeStrand`,
  `cupAfterStrand`: a strand passes a minimum.
* `FiniteTypeFoundations.Relations.capSlideOver`, `capSlideUnder`, `capBeforeStrand`,
  `capAfterStrand`: a strand passes a maximum.
* `FiniteTypeFoundations.Relations.zig`, `zag`, `curlRight`, `curlLeft`: one strand.
-/

namespace FiniteTypeFoundations.Relations

open Kontsevich

/-- The word `(x y) z`. -/
abbrev leftTriple (x y z : Bool) : NonAssocWord Bool := .of x * .of y * .of z

/-- The word `x (y z)`. -/
abbrev rightTriple (x y z : Bool) : NonAssocWord Bool := .of x * (.of y * .of z)

/-- The points of a strand, listed downwards, in the direction of the strand. -/
abbrev along (up : Bool) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := if up then l.reverse else l

/-- The move from `x (y z)` on top to `(x y) z` below. -/
def moveDown (x y z : Bool) : Level :=
  ⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide), rightTriple x y z,
    leftTriple x y z, rfl, rfl, by cases x <;> cases y <;> cases z <;> decide⟩

/-- The move from `(x y) z` on top to `x (y z)` below. -/
def moveUp (x y z : Bool) : Level :=
  ⟨.move true (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide), leftTriple x y z,
    rightTriple x y z, rfl, rfl, by cases x <;> cases y <;> cases z <;> decide⟩

/-- A crossing of the two left strands, `(x y) z` on top and `(y x) z` below. -/
def crossLeft (p x y z : Bool) : Level :=
  ⟨.crossing p (.of () * .of ()) 0 (hi := by decide), leftTriple x y z, leftTriple y x z,
    rfl, rfl, by cases p <;> cases x <;> cases y <;> cases z <;> decide⟩

/-- A crossing of the two right strands, `x (y z)` on top and `x (z y)` below. -/
def crossRight (p x y z : Bool) : Level :=
  ⟨.crossing p (.of () * .of ()) 1 (hi := by decide), rightTriple x y z, rightTriple x z y,
    rfl, rfl, by cases p <;> cases x <;> cases y <;> cases z <;> decide⟩

/-- A minimum left of a strand. -/
def cupLeftLevel (a c : Bool) : Level :=
  ⟨.cup (.of () * .of ()) 0 (hi := by decide), leftTriple a (!a) c, .of c, rfl, rfl,
    by cases a <;> cases c <;> decide⟩

/-- A minimum right of a strand. -/
def cupRightLevel (a c : Bool) : Level :=
  ⟨.cup (.of () * .of ()) 1 (hi := by decide), rightTriple c a (!a), .of c, rfl, rfl,
    by cases a <;> cases c <;> decide⟩

/-- A maximum left of a strand. -/
def capLeftLevel (a c : Bool) : Level :=
  ⟨.cap (.of () * .of ()) 0 (hi := by decide), .of c, leftTriple a (!a) c, rfl, rfl,
    by cases a <;> cases c <;> decide⟩

/-- A maximum right of a strand. -/
def capRightLevel (a c : Bool) : Level :=
  ⟨.cap (.of () * .of ()) 1 (hi := by decide), .of c, rightTriple c a (!a), rfl, rfl,
    by cases a <;> cases c <;> decide⟩

/-- One vertical strand. -/
def strand (a : Bool) : QTangleDecomposition (Fin 1) where
  levels := []
  top := .of a
  bottom := .of a
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(0, 0)]
  walk_nodup := fun _ => ⟨by decide, by cases a <;> decide⟩
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Two vertical strands. -/
def pair (a b : Bool) : QTangleDecomposition (Fin 2) where
  levels := []
  top := .of a * .of b
  bottom := .of a * .of b
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0)], [(0, 1)]]
  walk_nodup := by cases a <;> cases b <;> decide
  covers := by cases a <;> cases b <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := by cases a <;> cases b <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A crossing of type `p` and above it one of the other type. -/
def doubleCrossing (p a b : Bool) : QTangleDecomposition (Fin 2) where
  levels :=
    [⟨.crossing (!p) (.of ()) 0 (hi := by decide), .of a * .of b, .of b * .of a, rfl, rfl,
        by cases p <;> cases a <;> cases b <;> decide⟩,
      ⟨.crossing p (.of ()) 0 (hi := by decide), .of b * .of a, .of a * .of b, rfl, rfl,
        by cases p <;> cases a <;> cases b <;> decide⟩]
  top := .of a * .of b
  bottom := .of a * .of b
  joins := rfl
  closed := fun _ => false
  walk := ![along a [(0, 0), (1, 1), (2, 0)], along b [(0, 1), (1, 0), (2, 1)]]
  walk_nodup := by cases p <;> cases a <;> cases b <;> decide
  covers := by cases p <;> cases a <;> cases b <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases b <;> decide
  walk_arc := by cases p <;> cases a <;> cases b <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Three positive crossings, the lowest one of the two left strands. -/
def braidLeft (a b c : Bool) : QTangleDecomposition (Fin 3) where
  levels := [crossLeft true c b a, moveUp b c a, crossRight true b c a, moveDown b a c,
    crossLeft true b a c]
  top := leftTriple c b a
  bottom := leftTriple a b c
  joins := rfl
  closed := fun _ => false
  walk := ![along a [(0, 2), (1, 2), (2, 2), (3, 1), (4, 1), (5, 0)],
    along b [(0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 1)],
    along c [(0, 0), (1, 1), (2, 1), (3, 2), (4, 2), (5, 2)]]
  walk_nodup := by cases a <;> cases b <;> cases c <;> decide
  covers := by cases a <;> cases b <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases b <;> cases c <;> decide
  walk_arc := by cases a <;> cases b <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Three positive crossings, the lowest one of the two right strands. -/
def braidRight (a b c : Bool) : QTangleDecomposition (Fin 3) where
  levels := [moveUp c b a, crossRight true c b a, moveDown c a b, crossLeft true c a b,
    moveUp a c b, crossRight true a c b, moveDown a b c]
  top := leftTriple c b a
  bottom := leftTriple a b c
  joins := rfl
  closed := fun _ => false
  walk := ![along a [(0, 2), (1, 2), (2, 1), (3, 1), (4, 0), (5, 0), (6, 0), (7, 0)],
    along b [(0, 1), (1, 1), (2, 2), (3, 2), (4, 2), (5, 2), (6, 1), (7, 1)],
    along c [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 2), (7, 2)]]
  walk_nodup := by cases a <;> cases b <;> cases c <;> decide
  covers := by cases a <;> cases b <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases b <;> cases c <;> decide
  walk_arc := by cases a <;> cases b <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand on the left of a minimum passes over to its right. -/
def cupSlideOver (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [moveUp a (!a) c, crossRight true a (!a) c, moveDown a c (!a),
    crossLeft true a c (!a), moveUp c a (!a), cupRightLevel a c]
  top := leftTriple a (!a) c
  bottom := .of c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 2), (1, 2), (2, 1), (3, 1), (4, 0), (5, 0), (6, 0)],
    along a [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (2, 2),
      (1, 1), (0, 1)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A minimum on the left of a strand. -/
def cupBeforeStrand (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [cupLeftLevel a c]
  top := leftTriple a (!a) c
  bottom := .of c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 2), (1, 0)], along a [(0, 0), (0, 1)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand on the right of a minimum passes under to its left. -/
def cupSlideUnder (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [moveDown c a (!a), crossLeft true c a (!a), moveUp a c (!a),
    crossRight true a c (!a), moveDown a (!a) c, cupLeftLevel a c]
  top := rightTriple c a (!a)
  bottom := .of c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 0), (2, 1), (3, 1), (4, 2), (5, 2), (6, 0)],
    along a [(0, 1), (1, 1), (2, 0), (3, 0), (4, 0), (5, 0), (5, 1), (4, 1), (3, 2), (2, 2),
      (1, 2), (0, 2)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A minimum on the right of a strand. -/
def cupAfterStrand (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [cupRightLevel a c]
  top := rightTriple c a (!a)
  bottom := .of c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 0)], along a [(0, 1), (0, 2)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand on the left of a maximum passes over to its right. -/
def capSlideOver (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [capLeftLevel a c, moveUp a (!a) c, crossRight true a (!a) c, moveDown a c (!a),
    crossLeft true a c (!a), moveUp c a (!a)]
  top := .of c
  bottom := rightTriple c a (!a)
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 2), (2, 2), (3, 1), (4, 1), (5, 0), (6, 0)],
    along (!a) [(6, 1), (5, 1), (4, 0), (3, 0), (2, 0), (1, 0), (1, 1), (2, 1), (3, 2), (4, 2),
      (5, 2), (6, 2)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A maximum on the right of a strand. -/
def capAfterStrand (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [capRightLevel a c]
  top := .of c
  bottom := rightTriple c a (!a)
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 0)], along (!a) [(1, 1), (1, 2)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand on the right of a maximum passes under to its left. -/
def capSlideUnder (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [capRightLevel a c, moveDown c a (!a), crossLeft true c a (!a), moveUp a c (!a),
    crossRight true a c (!a), moveDown a (!a) c]
  top := .of c
  bottom := leftTriple a (!a) c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 2), (6, 2)],
    along (!a) [(6, 0), (5, 0), (4, 0), (3, 0), (2, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2),
      (5, 1), (6, 1)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A maximum on the left of a strand. -/
def capBeforeStrand (a c : Bool) : QTangleDecomposition (Fin 2) where
  levels := [capLeftLevel a c]
  top := .of c
  bottom := leftTriple a (!a) c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 2)], along (!a) [(1, 0), (1, 1)]]
  walk_nodup := by cases a <;> cases c <;> decide
  covers := by cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand with a maximum on the right and a minimum on the left. -/
def zig (a : Bool) : QTangleDecomposition (Fin 1) where
  levels :=
    [⟨.cap (.of () * .of ()) 1 (hi := by decide), .of a, rightTriple a (!a) a, rfl, rfl,
        by cases a <;> decide⟩,
      moveDown a (!a) a,
      ⟨.cup (.of () * .of ()) 0 (hi := by decide), leftTriple a (!a) a, .of a, rfl, rfl,
        by cases a <;> decide⟩]
  top := .of a
  bottom := .of a
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along a [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (1, 2), (2, 2), (3, 0)]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand with a maximum on the left and a minimum on the right. -/
def zag (a : Bool) : QTangleDecomposition (Fin 1) where
  levels :=
    [⟨.cap (.of () * .of ()) 0 (hi := by decide), .of a, leftTriple a (!a) a, rfl, rfl,
        by cases a <;> decide⟩,
      moveUp a (!a) a,
      ⟨.cup (.of () * .of ()) 1 (hi := by decide), rightTriple a (!a) a, .of a, rfl, rfl,
        by cases a <;> decide⟩]
  top := .of a
  bottom := .of a
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along a [(0, 0), (1, 2), (2, 2), (2, 1), (1, 1), (1, 0), (2, 0), (3, 0)]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A curl to the right of a strand. -/
def curlRight (p a : Bool) : QTangleDecomposition (Fin 1) where
  levels :=
    [⟨.cap (.of () * .of ()) 1 (hi := by decide), .of a, rightTriple a a (!a), rfl, rfl,
        by cases a <;> decide⟩,
      moveDown a a (!a), crossLeft p a a (!a), moveUp a a (!a),
      ⟨.cup (.of () * .of ()) 1 (hi := by decide), rightTriple a a (!a), .of a, rfl, rfl,
        by cases a <;> decide⟩]
  top := .of a
  bottom := .of a
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along a [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (4, 2), (3, 2), (2, 2),
    (1, 2), (1, 1), (2, 1), (3, 0), (4, 0), (5, 0)]
  walk_nodup := by cases p <;> cases a <;> decide
  covers := by cases p <;> cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases p <;> cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A curl to the left of a strand. -/
def curlLeft (p a : Bool) : QTangleDecomposition (Fin 1) where
  levels :=
    [⟨.cap (.of () * .of ()) 0 (hi := by decide), .of a, leftTriple (!a) a a, rfl, rfl,
        by cases a <;> decide⟩,
      moveUp (!a) a a, crossRight p (!a) a a, moveDown (!a) a a,
      ⟨.cup (.of () * .of ()) 0 (hi := by decide), leftTriple (!a) a a, .of a, rfl, rfl,
        by cases a <;> decide⟩]
  top := .of a
  bottom := .of a
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along a [(0, 0), (1, 2), (2, 2), (3, 1), (4, 1), (4, 0), (3, 0), (2, 0),
    (1, 0), (1, 1), (2, 1), (3, 2), (4, 2), (5, 0)]
  walk_nodup := by cases p <;> cases a <;> decide
  covers := by cases p <;> cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases p <;> cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

end FiniteTypeFoundations.Relations
