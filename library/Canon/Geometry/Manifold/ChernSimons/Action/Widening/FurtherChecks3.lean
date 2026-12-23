import Canon.Geometry.Manifold.ChernSimons.Action
import Mathlib.Algebra.Lie.BaseChange

noncomputable section

namespace ChernSimons

attribute [local instance] LieRing.ofAssociativeRing

open TensorProduct Complex

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {n : ℕ}

/-- A real-linear map `φ` from `ℂ ⊗_ℝ 𝔤` (the complexified Lie algebra `𝔤_ℂ`) to the
complex-linear endomorphisms of `ℂ^n` that preserves brackets is a finite-dimensional
representation of `𝔤_ℂ` taken as a real Lie algebra; it is given by exactly one colour `c`:
`φ(z ⊗ X) = z · hol(X) + conj(z) · antihol(X)` for all `z : ℂ` and `X : 𝔤`. The parts are
`hol(X) = (φ(1 ⊗ X) − i φ(i ⊗ X)) / 2` and `antihol(X) = (φ(1 ⊗ X) + i φ(i ⊗ X)) / 2`.
See more: gukov-a-polynomial, Eq. (1.3).
Catalogue: qt-def-expectation-value-of-a-colored-link-in-chern-simons-theory. -/
theorem BiColour.existsUnique_of_realRep
    (φ : ℂ ⊗[ℝ] 𝔤 →ₗ[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) :
    ∃! c : BiColour 𝔤 n, ∀ z X,
      φ (z ⊗ₜ X) = z • c.hol X + (starRingEnd ℂ) z • c.antihol X := by
  have hb : ∀ (a b : ℂ) (X Y : 𝔤),
      φ ((a * b) ⊗ₜ ⁅X, Y⁆) =
        (φ (a ⊗ₜ X)).comp (φ (b ⊗ₜ Y)) - (φ (b ⊗ₜ Y)).comp (φ (a ⊗ₜ X)) := by
    intro a b X Y
    rw [← LieAlgebra.ExtendScalars.bracket_tmul, hφ, Ring.lie_def]
    rfl
  have h11 : ∀ X Y : 𝔤, φ ((1 : ℂ) ⊗ₜ ⁅X, Y⁆) =
      (φ (1 ⊗ₜ X)).comp (φ (1 ⊗ₜ Y)) - (φ (1 ⊗ₜ Y)).comp (φ (1 ⊗ₜ X)) := by
    intro X Y
    simpa using hb 1 1 X Y
  have h1I : ∀ X Y : 𝔤, φ (I ⊗ₜ ⁅X, Y⁆) =
      (φ (1 ⊗ₜ X)).comp (φ (I ⊗ₜ Y)) - (φ (I ⊗ₜ Y)).comp (φ (1 ⊗ₜ X)) := by
    intro X Y
    simpa using hb 1 I X Y
  have hI1 : ∀ X Y : 𝔤, φ (I ⊗ₜ ⁅X, Y⁆) =
      (φ (I ⊗ₜ X)).comp (φ (1 ⊗ₜ Y)) - (φ (1 ⊗ₜ Y)).comp (φ (I ⊗ₜ X)) := by
    intro X Y
    simpa using hb I 1 X Y
  have hII : ∀ X Y : 𝔤, -φ ((1 : ℂ) ⊗ₜ ⁅X, Y⁆) =
      (φ (I ⊗ₜ X)).comp (φ (I ⊗ₜ Y)) - (φ (I ⊗ₜ Y)).comp (φ (I ⊗ₜ X)) := by
    intro X Y
    rw [← hb I I X Y, I_mul_I, neg_tmul, map_neg]
  let ρ₁ : 𝔤 →ₗ⁅ℝ⁆ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    { toFun := fun X ↦ (2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) - I • φ (I ⊗ₜ X))
      map_add' := fun X Y ↦ by
        simp only [tmul_add, map_add]
        module
      map_smul' := fun r X ↦ by
        simp only [tmul_smul, map_smul, RingHom.id_apply]
        module
      map_lie' := fun {X Y} ↦ by
        show (2⁻¹ : ℂ) • (φ (1 ⊗ₜ ⁅X, Y⁆) - I • φ (I ⊗ₜ ⁅X, Y⁆)) =
          ⁅(2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) - I • φ (I ⊗ₜ X)),
            (2⁻¹ : ℂ) • (φ (1 ⊗ₜ Y) - I • φ (I ⊗ₜ Y))⁆
        rw [Ring.lie_def]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, mul_sub, sub_mul, smul_sub]
        linear_combination (norm := skip) (4⁻¹ : ℂ) • h11 X Y - (I / 4) • h1I X Y
          - (I / 4) • hI1 X Y - (4⁻¹ : ℂ) • hII X Y
        match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf }
  let ρ₂ : 𝔤 →ₗ⁅ℝ⁆ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    { toFun := fun X ↦ (2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) + I • φ (I ⊗ₜ X))
      map_add' := fun X Y ↦ by
        simp only [tmul_add, map_add]
        module
      map_smul' := fun r X ↦ by
        simp only [tmul_smul, map_smul, RingHom.id_apply]
        module
      map_lie' := fun {X Y} ↦ by
        show (2⁻¹ : ℂ) • (φ (1 ⊗ₜ ⁅X, Y⁆) + I • φ (I ⊗ₜ ⁅X, Y⁆)) =
          ⁅(2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) + I • φ (I ⊗ₜ X)),
            (2⁻¹ : ℂ) • (φ (1 ⊗ₜ Y) + I • φ (I ⊗ₜ Y))⁆
        rw [Ring.lie_def]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, mul_add, add_mul, smul_add]
        linear_combination (norm := skip) (4⁻¹ : ℂ) • h11 X Y + (I / 4) • h1I X Y
          + (I / 4) • hI1 X Y - (4⁻¹ : ℂ) • hII X Y
        match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf }
  have hcomm : ∀ X Y : 𝔤, Commute (ρ₁ X) (ρ₂ Y) := by
    intro X Y
    show ((2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) - I • φ (I ⊗ₜ X))) *
        ((2⁻¹ : ℂ) • (φ (1 ⊗ₜ Y) + I • φ (I ⊗ₜ Y))) =
      ((2⁻¹ : ℂ) • (φ (1 ⊗ₜ Y) + I • φ (I ⊗ₜ Y))) *
        ((2⁻¹ : ℂ) • (φ (1 ⊗ₜ X) - I • φ (I ⊗ₜ X)))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add, smul_sub]
    linear_combination (norm := skip) -(4⁻¹ : ℂ) • h11 X Y - (I / 4) • h1I X Y
      + (I / 4) • hI1 X Y - (4⁻¹ : ℂ) • hII X Y
    match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf
  refine ⟨⟨ρ₁, ρ₂, hcomm⟩, fun z X ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨x, y⟩ := z
    have hz : (⟨x, y⟩ : ℂ) ⊗ₜ[ℝ] X = x • ((1 : ℂ) ⊗ₜ X) + y • (I ⊗ₜ X) := by
      rw [smul_tmul', smul_tmul', ← add_tmul]
      congr 1
      apply Complex.ext <;> simp
    rw [hz, map_add, map_smul, map_smul]
    simp only [ρ₁, ρ₂, LieHom.coe_mk]
    rw [Complex.mk_eq_add_mul_I, map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]
    match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> simp
  · obtain ⟨hol', antihol', comm'⟩ := c
    have h1 : ∀ X, φ (1 ⊗ₜ X) = hol' X + antihol' X := by
      intro X
      simpa using hc 1 X
    have hI : ∀ X, φ (I ⊗ₜ X) = I • hol' X + -I • antihol' X := by
      intro X
      simpa using hc I X
    have hh : hol' = ρ₁ := by
      ext X : 1
      simp only [ρ₁, LieHom.coe_mk, h1, hI]
      match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf
    have ha : antihol' = ρ₂ := by
      ext X : 1
      simp only [ρ₂, LieHom.coe_mk, h1, hI]
      match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf
    subst hh ha
    rfl

end ChernSimons
