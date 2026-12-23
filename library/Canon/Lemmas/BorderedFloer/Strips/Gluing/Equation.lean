/-
What a zero of the glued equation solves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Basic

/-!
# The zeros of the glued equation

Two classes on the levels that agree where both weights are positive glue to zero exactly when
each vanishes where its weight is positive.  So a zero of the glued equation solves the equation
of each level on the part that the level contributes.

## Main results

* `BorderedFloer.Strips.Gluing.glue_eq_zero_iff`.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {A : Type*} [CommRing A] [Algebra ℝ A] {W X₁ X₂ : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] {ρ : A →ₐ[ℝ] W →L[ℝ] W} {U₁ U₂ : Ideal A} {φ χ₁ χ₂ : A}
  (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂)

/-- The first component of two classes that glue to zero vanishes where its weight is not zero. -/
theorem mul_eq_zero_of_glue_eq_zero (h : IsSplit U₁ U₂ φ χ₁ χ₂) {z : X₁ × X₂}
    (hz : ρ (φ * (1 - φ)) (e₁.out z.1) = ρ (φ * (1 - φ)) (e₂.out z.2))
    (h0 : glue φ χ₁ χ₂ e₁ e₂ z = 0) : e₁.mul φ z.1 = 0 := by
  have h₁ : e₁.mul φ (e₁.mul φ z.1 + e₁.inn (ρ (χ₁ * (1 - φ)) (e₂.out z.2))) = 0 := by
    rw [show e₁.mul φ z.1 + e₁.inn (ρ (χ₁ * (1 - φ)) (e₂.out z.2)) = 0 from congrArg Prod.fst h0,
      map_zero]
  rw [map_add, e₁.mul_mul h.compl_mem h.compl_mem, e₁.mul_inn h.compl_mem h.left_cross_mem.1,
    show φ * (χ₁ * (1 - φ)) = φ * (1 - φ) by linear_combination (1 - φ) * h.left_mul, ← hz,
    End.mul_apply, sub_add, ← map_sub, ← cut_sub] at h₁
  rw [End.mul_apply]
  convert h₁ using 4
  ring_nf

/-- **Zeros.**  For classes that agree where both weights are positive, gluing to zero means
vanishing where the weights are positive. -/
theorem glue_eq_zero_iff (h : IsSplit U₁ U₂ φ χ₁ χ₂) {z : X₁ × X₂}
    (hz : ρ (φ * (1 - φ)) (e₁.out z.1) = ρ (φ * (1 - φ)) (e₂.out z.2)) :
    glue φ χ₁ χ₂ e₁ e₂ z = 0 ↔ e₁.mul φ z.1 = 0 ∧ e₂.mul (1 - φ) z.2 = 0 := by
  have hφ : 1 - (1 - φ) ∈ U₂ := by simpa using h.mem
  refine ⟨fun h0 => ⟨mul_eq_zero_of_glue_eq_zero e₁ e₂ h hz h0, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · refine mul_eq_zero_of_glue_eq_zero e₂ e₁ h.symm (z := z.swap) ?_ ?_
    · rw [show (1 - φ) * (1 - (1 - φ)) = φ * (1 - φ) by ring]
      exact hz.symm
    · rw [glue_swap e₁ e₂ z, h0]
      rfl
  · have k₁ : ρ (χ₁ * (1 - φ)) (e₂.out z.2) = 0 := by
      rw [← e₂.cut_out_mul hφ h.left_mem, h₂, map_zero, map_zero]
    have k₂ : ρ (χ₂ * φ) (e₁.out z.1) = 0 := by
      rw [← e₁.cut_out_mul h.compl_mem h.right_mem, h₁, map_zero, map_zero]
    rw [glue_apply, h₁, h₂, k₁, k₂, map_zero, map_zero, add_zero, zero_add]
    rfl

end BorderedFloer.Strips.Gluing
