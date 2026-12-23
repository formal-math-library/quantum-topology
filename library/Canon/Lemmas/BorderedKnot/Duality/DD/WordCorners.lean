/-
The corners of a generator of a word of crossings.
-/
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWord

/-!
# Corners of generators of words of crossings

A generator of the bimodule of a word of crossings is a corner for each crossing and a state
above; here are the corners, the last crossing first.

This file contains auxiliary definitions only.

## Main definitions

* `BorderedKnot.wordCorners`: the corners.
-/

namespace BorderedKnot

variable {m k : ℕ} {S : Finset ℕ}

/-- The corner of a generator of a crossing of either kind. -/
def cornerOf : (p : Bool) → {i : ℕ} → (crossingOf p m k S i).Gen → Corner
  | true, _, g => CrossingState.corner g
  | false, _, g => CrossingState.corner g

/-- The corners of a generator of a word of crossings, the last crossing first. -/
def wordCorners : (st : List (Bool × ℕ)) → (crossingWord m k S st).Gen → List Corner
  | [], _ => []
  | x :: st, g => cornerOf x.1 g.1.1 :: wordCorners st g.1.2

end BorderedKnot
