/-
The standard volume of affinely independent points.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelOrientation
import Canon.Lemmas.HandleCalculus.LineField.Transition

/-!
# Standard volume

Affinely independent points of coordinate space have nonzero standard volume.

## Main results

* `Canon.ShadowRow.standardVolume_ne_zero`: the volume is nonzero.
-/

open Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.Orientation (standardVolume)
open scoped Matrix

noncomputable section

namespace Canon.ShadowRow

/-- The coordinates of affinely independent points have nonzero standard volume. -/
theorem standardVolume_ne_zero {n : ℕ} {p : Fin (n + 1) → Fin n → ℝ}
    (hp : AffineIndependent ℝ p) : standardVolume p ≠ 0 := fun h => by
  obtain ⟨b, hb, hb0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine hb (funext fun i => hp.eq_zero_of_sum_eq_zero ?_ ?_ i (Finset.mem_univ i))
  · simpa [Matrix.vecMul, dotProduct] using congrFun hb0 0
  · ext k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hb0 k.succ

end Canon.ShadowRow

end
