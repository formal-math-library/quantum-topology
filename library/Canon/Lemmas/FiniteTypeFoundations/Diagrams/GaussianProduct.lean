import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairing
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct

/-!
# Gaussian integration of a product along separate sets of colours

The product of two Gaussians along separate sets of colours is Gaussian along both, with the
block diagonal matrix, and its integral is the product of the integrals.

## Main results

* `FiniteTypeFoundations.IsGaussianAlong.mul`, `FiniteTypeFoundations.gaussianIntegralAlong_mul`.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {C C₁ C₂ S T : Type} [Fintype S] [Fintype T]

/-- The exponential of the struts of a block diagonal matrix. -/
theorem expStruts_fromBlocks_zero (c : ℚ) (L : Matrix S S ℚ) (M : Matrix T T ℚ) :
    JacobiSeries.expStruts ℚ (c • fromBlocks L 0 0 M) =
      JacobiSeries.recolour ℚ Sum.inl (JacobiSeries.expStruts ℚ (c • L)) *
        JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (c • M)) := by
  rw [JacobiSeries.expStruts, JacobiSeries.expStruts, JacobiSeries.expStruts,
    JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.recolour_exp_ofHomogeneous]
  refine JacobiSeries.exp_ofHomogeneous_add _ _ _ ?_
  simp [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, DiagramSpace.recolour_strut, fromBlocks]

variable (u₁ : C₁ → C) (u₂ : C₂ → C) {L : Matrix S S ℚ} {M : Matrix T T ℚ}
  {G₁ : JacobiSeries ℚ (C₁ ⊕ S)} {G₂ : JacobiSeries ℚ (C₂ ⊕ T)}

/-- The remainder of a product. -/
theorem gaussianRemainder_mul :
    gaussianRemainder (fromBlocks L 0 0 M) (JacobiSeries.recolour ℚ (Sum.map u₁ Sum.inl) G₁ *
        JacobiSeries.recolour ℚ (Sum.map u₂ Sum.inr) G₂) =
      JacobiSeries.recolour ℚ (Sum.map u₁ Sum.inl) (gaussianRemainder L G₁) *
        JacobiSeries.recolour ℚ (Sum.map u₂ Sum.inr) (gaussianRemainder M G₂) := by
  rw [gaussianRemainder, expStruts_fromBlocks_zero, map_mul,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply, gaussianRemainder,
    gaussianRemainder, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply, mul_mul_mul_comm]
  rfl

variable (h₁ : IsGaussianAlong L G₁) (h₂ : IsGaussianAlong M G₂)
include h₁ h₂

/-- **A product of Gaussians** along separate sets of colours is Gaussian along both. -/
theorem IsGaussianAlong.mul :
    IsGaussianAlong (fromBlocks L 0 0 M) (JacobiSeries.recolour ℚ (Sum.map u₁ Sum.inl) G₁ *
      JacobiSeries.recolour ℚ (Sum.map u₂ Sum.inr) G₂) := by
  refine ⟨h₁.1.fromBlocks (by rw [transpose_zero]) h₂.1, ?_⟩
  rw [gaussianRemainder_mul]
  refine JacobiSeries.mul_mem_substantial (JacobiSeries.recolour_mem_substantial _ ?_ h₁.2)
    (JacobiSeries.recolour_mem_substantial _ ?_ h₂.2) <;>
  · rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢

/-- **The integral of a product** along separate sets of colours is the product of the integrals. -/
theorem gaussianIntegralAlong_mul [DecidableEq S] [DecidableEq T] (hL : L.det ≠ 0)
    (hM : M.det ≠ 0) :
    gaussianIntegralAlong (fromBlocks L 0 0 M)
        (JacobiSeries.recolour ℚ (Sum.map u₁ Sum.inl) G₁ *
          JacobiSeries.recolour ℚ (Sum.map u₂ Sum.inr) G₂) =
      JacobiSeries.recolour ℚ u₁ (gaussianIntegralAlong L G₁) *
        JacobiSeries.recolour ℚ u₂ (gaussianIntegralAlong M G₂) := by
  have hinv : (fromBlocks L 0 0 M)⁻¹ = fromBlocks L⁻¹ 0 0 M⁻¹ := by
    refine inv_eq_right_inv ?_
    simp [fromBlocks_multiply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]
  have hexp : JacobiSeries.recolour ℚ (Sum.inr : S ⊕ T → Empty ⊕ (S ⊕ T))
      (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • (fromBlocks L 0 0 M)⁻¹)) =
      JacobiSeries.recolour ℚ (Sum.map id Sum.inl)
          (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L⁻¹))) *
        JacobiSeries.recolour ℚ (Sum.map id Sum.inr)
          (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • M⁻¹))) := by
    rw [hinv, expStruts_fromBlocks_zero, map_mul]
    simp only [JacobiSeries.recolour_recolour_apply]
    rfl
  rw [gaussianIntegralAlong, gaussianRemainder_mul, hexp,
    JacobiSeries.pairing_mul u₁ u₂ id id Sum.inl_injective Sum.inr_injective
      (fun a b => Sum.inl_ne_inr) h₁.2 h₂.2, map_mul, gaussianIntegralAlong, gaussianIntegralAlong]
  simp only [JacobiSeries.recolour_recolour_apply]
  congr 2 <;>
    exact congrArg (JacobiSeries.recolour ℚ)
      (funext (Sum.rec (fun _ => rfl) fun x => x.elim))

end FiniteTypeFoundations

end
