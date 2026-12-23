import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.EichlerIntegral
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeFormula

/-!
# The Hecke operators on the lattice of periods

Write `Tₙ f = ∑ f ∣[2] αᵢ` and `αᵢ γ = δᵢ αⱼ` with `δᵢ ∈ Γ₀(N)`, for `γ ∈ Γ₀(N)`. Then the period
of `Tₙ f` at `γ` is the sum of the periods of `f` at the `δᵢ`. So the transpose of `Tₙ` maps the
lattice of periods into itself.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.comp_gamma0Hecke_mem_jacobianPeriodLattice`
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ComplementaryLemmas.HeckeMatrices
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N : ℕ}

/-- The Eichler integral of `f ∣[2] α` is a primitive at each point. -/
theorem hasDerivAt_eichlerIntegral_smul (f : CuspForm (Gamma0 N) 2) {α : GL (Fin 2) ℝ}
    (hα : 0 < α.val.det) (u : ℍ) :
    HasDerivAt (fun v ↦ f.eichlerIntegral (α • ofComplex v))
      (2 * Real.pi * I * (⇑f ∣[(2 : ℤ)] α) u) u := by
  have hu := HasDerivAt.comp (u : ℂ) (h₂ := fun w => f.eichlerIntegral (ofComplex w))
    (h := fun v => ((α • ofComplex v : ℍ) : ℂ))
    (by rw [ofComplex_apply]; exact hasDerivAt_eichlerIntegral f (α • u))
    (hasStrictDerivAt_smul hα u).hasDerivAt
  simp only [Function.comp_def, ofComplex_apply] at hu
  refine hu.congr_deriv ?_
  have hdet : α.det.val = α.val.det := Matrix.GeneralLinearGroup.val_det_apply α
  have hσ : σ α (f (α • u)) = f (α • u) := by simp [σ, hdet, hα]
  rw [ModularForm.slash_apply, hσ, hdet, abs_of_pos hα, show (2 : ℤ) - 1 = 1 by norm_num,
    zpow_one, zpow_neg]
  norm_cast
  ring

/-- A relation between the integral matrices `(a b; 0 d)` holds for the real ones. -/
theorem heckeMatrix_mul_eq {n : ℕ} {x y : (_ : ℕ × ℕ) × ℕ} (hx : x ∈ heckeIndex N n)
    (hy : y ∈ heckeIndex N n) {γ δ : SL(2, ℤ)}
    (h : upper x * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * upper y) :
    ModularForm.heckeMatrix x.1.1 x.1.2 x.2 * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ δ * ModularForm.heckeMatrix y.1.1 y.1.2 y.2 := by
  obtain ⟨⟨h1, hn⟩, -⟩ := mem_heckeIndex.1 hx
  obtain ⟨⟨h2, -⟩, -⟩ := mem_heckeIndex.1 hy
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_heckeMatrix (h1.trans_ne hn),
    val_heckeMatrix (h2.trans_ne hn)]
  have h' := congrArg (Int.castRingHom ℝ).mapMatrix h
  rw [map_mul, map_mul] at h'
  exact h'

/-- The transpose of `Tₙ` maps the lattice of periods into itself. -/
theorem comp_gamma0Hecke_mem_jacobianPeriodLattice [NeZero N] (n : ℕ)
    {φ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)} (hφ : φ ∈ ModularCurve.jacobianPeriodLattice N) :
    φ ∘ₗ CuspForm.gamma0Hecke N n ∈ ModularCurve.jacobianPeriodLattice N := by
  obtain ⟨γ, rfl⟩ := mem_jacobianPeriodLattice_iff.1 hφ
  obtain ⟨σ, hσ, h⟩ := exists_upper_mul_eq N n γ.2
  have h' : ∀ x ∈ heckeIndex N n, ∃ δ : Gamma0 N,
      ModularForm.heckeMatrix x.1.1 x.1.2 x.2 *
        Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
          Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) *
            ModularForm.heckeMatrix (σ x).1.1 (σ x).1.2 (σ x).2 := by
    intro x hx
    obtain ⟨δ, hδ, h⟩ := h x hx
    exact ⟨⟨δ, hδ⟩, heckeMatrix_mul_eq hx (hσ.mapsTo hx) h⟩
  choose! δ hδ using h'
  suffices heq : periodFunctional γ ∘ₗ CuspForm.gamma0Hecke N n =
      ∑ x ∈ heckeIndex N n, periodFunctional (δ x) by
    rw [heq]
    exact sum_mem fun x _ ↦ mem_jacobianPeriodLattice_iff.2 ⟨δ x, rfl⟩
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, periodFunctional_apply, LinearMap.sum_apply]
  have hpos : ∀ x ∈ heckeIndex N n,
      0 < (ModularForm.heckeMatrix x.1.1 x.1.2 x.2).val.det := by
    intro x hx
    obtain ⟨⟨h1, hn⟩, -⟩ := mem_heckeIndex.1 hx
    rw [val_heckeMatrix (h1.trans_ne hn), ← RingHom.map_det, Matrix.det_fin_two_of, mul_zero,
      sub_zero, eq_intCast]
    exact_mod_cast Nat.pos_of_ne_zero (h1.trans_ne hn)
  have key := sub_eq_eichlerIntegral_sub (CuspForm.gamma0Hecke N n f)
    (F := fun v ↦ ∑ x ∈ heckeIndex N n,
      f.eichlerIntegral (ModularForm.heckeMatrix x.1.1 x.1.2 x.2 • ofComplex v)) (fun u ↦ by
      refine (HasDerivAt.fun_sum fun x hx ↦
        hasDerivAt_eichlerIntegral_smul f (hpos x hx) u).congr_deriv ?_
      rw [coe_gamma0Hecke_eq_sum, Finset.sum_apply, Finset.mul_sum])
    ((γ : SL(2, ℤ)) • UpperHalfPlane.I) UpperHalfPlane.I
  rw [CuspForm.eichlerPeriod, ← key]
  simp only [ofComplex_apply]
  have hperm : ∑ x ∈ heckeIndex N n, f.eichlerIntegral
      (ModularForm.heckeMatrix (σ x).1.1 (σ x).1.2 (σ x).2 • UpperHalfPlane.I) =
        ∑ x ∈ heckeIndex N n, f.eichlerIntegral
          (ModularForm.heckeMatrix x.1.1 x.1.2 x.2 • UpperHalfPlane.I) :=
    Finset.sum_nbij σ hσ.mapsTo hσ.injOn hσ.surjOn fun _ _ ↦ rfl
  rw [← hperm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have he := congrArg (· • UpperHalfPlane.I) (hδ x hx)
  simp only [mul_smul] at he
  rw [periodFunctional_apply, ← eichlerIntegral_smul_sub_self f (δ x)
    (ModularForm.heckeMatrix (σ x).1.1 (σ x).1.2 (σ x).2 • UpperHalfPlane.I)]
  exact congrArg (fun z ↦ f.eichlerIntegral z - _) he

end ComplementaryLemmas.WeightTwoPeriods
