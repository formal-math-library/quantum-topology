import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists

/-!
# Orthogonal projections to the spans of framings

An orthogonal projection of rank `k` which fixes the vectors of a framing by `k` vectors is the
projection to their span.

## Main results

* `CobordismGeneral.Generation.frameProjection_eq_mulVec`.
-/

open Matrix

noncomputable section

namespace CobordismGeneral.Generation

/-- The projection to the span of a basis of the range of an orthogonal projection is that
projection. -/
theorem frameProjection_eq_mulVec {k N : ℕ} {H M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsNegativeProjection H k M) {B : Fin k → Coord N} (hB : LinearIndependent ℝ B)
    (hfix : ∀ i, M *ᵥ B i = B i) (u : Coord N) : frameProjection B u = M *ᵥ u := by
  set x := frameProjection B u with hx
  have h₁ : M *ᵥ (u - x) = 0 :=
    mulVec_eq_zero_of_orthogonal hM hB hfix fun i ↦ dotProduct_sub_frameProjection hB i u
  have h₂ : M *ᵥ (x - M *ᵥ x) = 0 := by rw [mulVec_sub, mulVec_mulVec, hM.mul_self, sub_self]
  have h₃ : frameProjection B (x - M *ᵥ x) = 0 :=
    frameProjection_eq_zero_of_rows (funext fun i ↦ by
      rw [framingRows_apply, ← hfix i, hM.dotProduct_comm_mulVec, h₂, dotProduct_zero]
      rfl)
  have h₄ : x - M *ᵥ x = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    rw [sub_dotProduct, hx, dotProduct_frameProjection, ← hx, h₃, hM.dotProduct_comm_mulVec, h₂,
      dotProduct_zero, dotProduct_zero, sub_zero]
  rw [mulVec_sub, sub_eq_zero] at h₁
  exact (sub_eq_zero.1 h₄).trans h₁.symm

end CobordismGeneral.Generation
