/-
Words of crossings as bimodules.
-/
import Canon.Lemmas.BorderedKnot.CrossingRule
import Canon.Lemmas.BorderedKnot.Invariance.Identity

/-!
# Words of crossings

A word of crossings, the last one first, gives the box product of their bimodules over the
straight bimodule.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.crossingOf`: the bimodule of a crossing of either kind.
* `BorderedKnot.crossingWord`: the bimodule of a word of crossings.

## Main results

* `BorderedKnot.crossingOf_length`: crossings take at most two inputs.
-/

namespace BorderedKnot

/-- The bimodule of a crossing, positive for `true`. -/
noncomputable abbrev crossingOf (p : Bool) (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    DAOperations m k (S.image (Equiv.swap i (i + 1))) m k S :=
  if p then positiveCrossing m k S i else negativeCrossing m k S i

/-- A crossing of either kind takes at most two inputs. -/
theorem crossingOf_length {m k : ℕ} {S : Finset ℕ} (p : Bool) {i : ℕ}
    (x : (crossingOf p m k S i).Gen) (as : List (PureElement m k S))
    (y : (crossingOf p m k S i).Gen) (h : 2 < as.length) :
    (crossingOf p m k S i).op x as y = 0 := by
  cases p
  · exact (congrArg SliceAlgebra.opposite (CrossingLocal.op_long y x
      (as.reverse.map PureElement.opposite) (by simp; omega))).trans (map_zero _)
  · exact CrossingLocal.op_long x y as h

/-- The upward points below a word of crossings. -/
def upwardBelow : List (Bool × ℕ) → Finset ℕ → Finset ℕ
  | [], S => S
  | x :: st, S => (upwardBelow st S).image (Equiv.swap x.2 (x.2 + 1))

/-- The bimodule of a word of crossings, the last one first. -/
noncomputable def crossingWord (m k : ℕ) (S : Finset ℕ) :
    (st : List (Bool × ℕ)) → DAOperations m k (upwardBelow st S) m k S
  | [] => straight m k S
  | x :: st => (crossingOf x.1 m k (upwardBelow st S) x.2).box (crossingWord m k S st)

end BorderedKnot
