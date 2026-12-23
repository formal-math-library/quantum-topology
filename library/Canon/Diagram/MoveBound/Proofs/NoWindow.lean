/-
No window of the radius used in the rounds on a tight sheet.
-/
import Canon.Diagram.MoveBound.Proofs.UnknotBound
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.NoWindow

/-!
# No window of the radius of the rounds

A tight sheet has no window of radius `17600 n ^ 2 + 1`, so none of the radius `windowRadius n`
used in the rounds.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsTight.not_isWindow_windowRadius`.
-/

namespace LowDimensionalTopology.Matching.Sheet

/-- **A tight sheet has no window of the radius of the rounds.** -/
theorem IsTight.not_isWindow_windowRadius {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R}
    (hS : S.IsTight) (x : S.Saddle) :
    ¬ IsWindow S.pointTurn S.polyTurn S.IsGood (windowRadius n) x :=
  hS.not_isWindow (by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (NeZero.pos n)
    unfold windowRadius
    omega) x

end LowDimensionalTopology.Matching.Sheet
