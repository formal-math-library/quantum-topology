/-
A crossing passes the leftmost minimum away from it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Operations
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Windows

/-!
# A crossing passes the leftmost minimum

The products of a crossing and the leftmost minimum, in either order, have the same operations on
letters with partners and are equivalent.

## Main results

* `BorderedKnot.isInvariantMove_crossingFirst`: the move.
-/

namespace BorderedKnot

open Diagram

/-- A crossing passes the leftmost minimum away from it. -/
theorem isInvariantMove_crossingFirst {d : ℕ} (hd : 1 ≤ d) :
    IsInvariantMove [Piece.crossing true (d + 2), Piece.cup 1]
      [Piece.cup 1, Piece.crossing true d] :=
  isInvariantMove_crossingFirst_of fun _ _ _ _ hdm hS h12 =>
    isEquivalentAlong_minPast hd hdm hS h12 (n := 3)
      (fun x as y => minimumBelowCrossing_op_length hd h12 hdm x y as)
      (fun x as y => crossingBelowMinimum_op_length h12 x y as)
      fun x w y hw => minimumBelowCrossing_op hd h12 hdm x y w hw

end BorderedKnot
