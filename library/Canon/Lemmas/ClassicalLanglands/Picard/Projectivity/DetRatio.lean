import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.ProjectiveDet
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Support

/-!
# Ratios of determinants of maps between two finite projective modules

For `Φ, Ψ : P → Q` with `Φ` bijective the determinant of `Φ⁻¹ ∘ Ψ` is the ratio of `det Ψ` to
`det Φ` as sections of `det P⁻¹ ⊗ det Q`. It commutes with change of base. Where a map is bijective
on a fibre it is so after inverting an element that does not vanish there.

## Main results

* `ClassicalLanglands.Picard.detRatio`, `detRatio_mul`, `isUnit_detRatio_iff`, `detRatio_congr`.
* `ClassicalLanglands.Picard.exists_notMem_bijective_baseChange`.
-/

open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P] [AddCommGroup Q] [Module R Q]

/-- The ratio `det Ψ / det Φ` for a bijective `Φ`. -/
noncomputable def detRatio (Φ : P →ₗ[R] Q) (hΦ : Function.Bijective Φ) (Ψ : P →ₗ[R] Q) : R :=
  projectiveDet ((LinearEquiv.ofBijective Φ hΦ).symm.toLinearMap ∘ₗ Ψ)

@[simp]
theorem detRatio_self (Φ : P →ₗ[R] Q) (hΦ : Function.Bijective Φ) : detRatio Φ hΦ Φ = 1 := by
  rw [detRatio, show (LinearEquiv.ofBijective Φ hΦ).symm.toLinearMap ∘ₗ Φ = 1 from
    LinearMap.ext (LinearEquiv.ofBijective Φ hΦ).symm_apply_apply, projectiveDet_one]

/-- Ratios multiply. -/
theorem detRatio_mul {Φ Ψ : P →ₗ[R] Q} (hΦ : Function.Bijective Φ) (hΨ : Function.Bijective Ψ)
    (Θ : P →ₗ[R] Q) : detRatio Φ hΦ Ψ * detRatio Ψ hΨ Θ = detRatio Φ hΦ Θ := by
  rw [detRatio, detRatio, detRatio, ← projectiveDet_comp]
  refine congrArg projectiveDet (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg (LinearEquiv.ofBijective Φ hΦ).symm
    ((LinearEquiv.ofBijective Ψ hΨ).apply_symm_apply (Θ x))

/-- A ratio is a unit exactly when its numerator is bijective. -/
theorem isUnit_detRatio_iff {Φ : P →ₗ[R] Q} (hΦ : Function.Bijective Φ) (Ψ : P →ₗ[R] Q) :
    IsUnit (detRatio Φ hΦ Ψ) ↔ Function.Bijective Ψ := by
  rw [detRatio, isUnit_projectiveDet_iff, LinearMap.coe_comp]
  exact (LinearEquiv.ofBijective Φ hΦ).symm.bijective.of_comp_iff' _

/-- Isomorphisms of both modules do not change ratios. -/
theorem detRatio_congr {P' Q' : Type*} [AddCommGroup P'] [Module R P'] [Module.Finite R P']
    [Module.Projective R P'] [AddCommGroup Q'] [Module R Q'] (p : P ≃ₗ[R] P') (q : Q ≃ₗ[R] Q')
    {Φ Ψ : P →ₗ[R] Q} (hΦ : Function.Bijective Φ) {Φ' Ψ' : P' →ₗ[R] Q'}
    (hΦ' : Function.Bijective Φ') (h : ∀ x, Φ' (p x) = q (Φ x))
    (h' : ∀ x, Ψ' (p x) = q (Ψ x)) : detRatio Φ' hΦ' Ψ' = detRatio Φ hΦ Ψ := by
  rw [detRatio, detRatio, ← projectiveDet_conj p]
  refine congrArg projectiveDet (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := p.surjective y
  apply (LinearEquiv.ofBijective Φ' hΦ').injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply, h, h']
  exact congrArg q ((LinearEquiv.ofBijective Φ hΦ).apply_symm_apply (Ψ x)).symm

variable (S : Type*) [CommRing S] [Algebra R S]

omit [Module.Finite R P] [Module.Projective R P] in
/-- A bijective map stays bijective after change of base. -/
theorem bijective_baseChange {Φ : P →ₗ[R] Q} (hΦ : Function.Bijective Φ) :
    Function.Bijective (Φ.baseChange S) :=
  (LinearEquiv.baseChange R S _ _ (LinearEquiv.ofBijective Φ hΦ)).bijective

/-- Ratios commute with change of base. -/
theorem detRatio_baseChange {Φ : P →ₗ[R] Q} (hΦ : Function.Bijective Φ) (Ψ : P →ₗ[R] Q) :
    detRatio (Φ.baseChange S) (bijective_baseChange S hΦ) (Ψ.baseChange S) =
      algebraMap R S (detRatio Φ hΦ Ψ) := by
  rw [detRatio, detRatio, ← projectiveDet_baseChange, LinearMap.baseChange_comp]
  refine congrArg projectiveDet (LinearMap.ext fun x ↦ ?_)
  apply (LinearEquiv.ofBijective _ (bijective_baseChange S hΦ)).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.ofBijective_apply]
  rw [← LinearMap.comp_apply (Φ.baseChange S), ← LinearMap.baseChange_comp,
    show Φ ∘ₗ (LinearEquiv.ofBijective Φ hΦ).symm.toLinearMap = LinearMap.id from
      LinearMap.ext (LinearEquiv.ofBijective Φ hΦ).apply_symm_apply,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- A map bijective on the fibre at a prime is bijective after inverting an element outside it. -/
theorem exists_notMem_bijective_baseChange [Module.Finite R Q] [Module.Projective R Q]
    (p : PrimeSpectrum R) {Φ : P →ₗ[R] Q}
    (h : Function.Bijective (Φ.baseChange p.asIdeal.ResidueField)) :
    ∃ f : R, f ∉ p.asIdeal ∧ ∀ (S : Type _) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S f) → Function.Bijective (Φ.baseChange S) := by
  set K := p.asIdeal.ResidueField
  have hK : ∀ r : R, r ∉ p.asIdeal → IsUnit (algebraMap R K r) := fun r hr ↦
    IsUnit.mk0 _ fun h0 ↦ hr (Ideal.algebraMap_residueField_eq_zero.1 h0)
  have hcoker : p ∉ Module.support R (Q ⧸ LinearMap.range Φ) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _) z
    obtain ⟨x, rfl⟩ := h.2 y
    rw [show (LinearMap.range Φ).mkQ.lTensor K (Φ.baseChange K x) =
        ((LinearMap.range Φ).mkQ ∘ₗ Φ).lTensor K x by
      rw [LinearMap.lTensor_comp]; rfl, LinearMap.range_mkQ_comp, LinearMap.lTensor_zero]
    rfl
  obtain ⟨s, hs, hsp⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 hcoker)
  -- an inverse up to `s`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Q →ₗ[R] P, Φ ∘ₗ Ψ = s • LinearMap.id := by
    have hle : ∀ y, (s • (LinearMap.id : Q →ₗ[R] Q)) y ∈ LinearMap.range Φ := fun y ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.1 hs _
    obtain ⟨Ψ, hΨ⟩ := Module.projective_lifting_property Φ.rangeRestrict
      (LinearMap.codRestrict _ _ hle) Φ.surjective_rangeRestrict
    exact ⟨Ψ, LinearMap.ext fun y ↦ congrArg Subtype.val (LinearMap.congr_fun hΨ y)⟩
  have hu : IsUnit (algebraMap R K (projectiveDet (Ψ ∘ₗ Φ))) := by
    rw [← projectiveDet_baseChange, isUnit_projectiveDet_iff, LinearMap.baseChange_comp,
      LinearMap.coe_comp]
    refine Function.Bijective.comp ?_ h
    rw [← h.of_comp_iff', ← LinearMap.coe_comp, ← LinearMap.baseChange_comp, hΨ,
      LinearMap.baseChange_smul, LinearMap.baseChange_id]
    convert ((hK s hsp).smul_bijective (β := K ⊗[R] Q) : Function.Bijective _) using 1
    funext z
    simp [algebraMap_smul]
  refine ⟨s * projectiveDet (Ψ ∘ₗ Φ), fun hmem ↦ ?_, fun T _ _ hf ↦ ?_⟩
  · rcases p.isPrime.mem_or_mem hmem with h0 | h0
    · exact hsp h0
    · exact hu.ne_zero (Ideal.algebraMap_residueField_eq_zero.2 h0)
  rw [map_mul, IsUnit.mul_iff] at hf
  have h₁ : Function.Bijective ((Ψ.baseChange T) ∘ (Φ.baseChange T)) := by
    rw [← LinearMap.coe_comp, ← LinearMap.baseChange_comp, ← isUnit_projectiveDet_iff,
      projectiveDet_baseChange]
    exact hf.2
  have h₂ : Function.Bijective ((Φ.baseChange T) ∘ (Ψ.baseChange T)) := by
    rw [← LinearMap.coe_comp, ← LinearMap.baseChange_comp, hΨ, LinearMap.baseChange_smul,
      LinearMap.baseChange_id]
    convert (hf.1.smul_bijective (β := T ⊗[R] Q) : Function.Bijective _) using 1
    funext z
    simp [algebraMap_smul]
  exact ⟨Function.Injective.of_comp h₁.1, Function.Surjective.of_comp h₂.2⟩

end ClassicalLanglands.Picard
