/-
Commutative Frobenius algebras of the toric code for tests of bimodules over a pair.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.TensorCat.ToricRepFluxAlgebra
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Frobenius algebras of the toric code

The functions on two points exchanged by a sign character form a Δ-separable Frobenius algebra of
`TensorCat.ToricRep`: the coproduct is the diagonal section and the counit the sum of the values.
For the character of the charge this is `𝟙 ⊕ e`, for that of the flux `𝟙 ⊕ m`.
-/

namespace TensorCat.ToricRep

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

noncomputable section

/-- The toric code is idempotent complete. -/
instance isIdempotentComplete : IsIdempotentComplete ToricRep :=
  inferInstanceAs (IsIdempotentComplete (Rep.{0} ℂ (ℤˣ × ℤˣ)))

/-- The sum of the two values, as a morphism of representations. -/
def permCounitRep (φ : ℤˣ × ℤˣ →* ℤˣ) :
    (Rep.of (permRep φ) : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := permRep φ)
    (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    ⟨LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ, fun g => by
      refine LinearMap.ext fun u => ?_
      simp only [LinearMap.comp_apply, permRep_apply, Representation.trivial_apply]
      split_ifs
      · rfl
      · simp [add_comm]⟩

/-- The diagonal section followed by the sum of the first value is the identity. -/
theorem permSectionRep_counit_left (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSectionRep φ ≫ permCounitRep φ ▷ Rep.of (permRep φ) =
      (λ_ (Rep.of (permRep φ))).inv := by
  rw [← cancel_mono (λ_ (Rep.of (permRep φ))).hom, Iso.inv_hom_id, Category.assoc]
  ext : 2
  refine LinearMap.ext fun u => ?_
  simp
  rw [permSectionRep_apply, diagLin_apply]
  simp [permCounitRep]

/-- The diagonal section followed by the sum of the second value is the identity. -/
theorem permSectionRep_counit_right (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSectionRep φ ≫ Rep.of (permRep φ) ◁ permCounitRep φ =
      (ρ_ (Rep.of (permRep φ))).inv := by
  rw [← cancel_mono (ρ_ (Rep.of (permRep φ))).hom, Iso.inv_hom_id, Category.assoc]
  ext : 2
  refine LinearMap.ext fun u => ?_
  simp
  rw [permSectionRep_apply, diagLin_apply]
  simp [permCounitRep]

/-- The diagonal section is coassociative. -/
theorem permSectionRep_assoc (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSectionRep φ ≫ Rep.of (permRep φ) ◁ permSectionRep φ =
      permSectionRep φ ≫ permSectionRep φ ▷ Rep.of (permRep φ) ≫
        (α_ (Rep.of (permRep φ)) (Rep.of (permRep φ)) (Rep.of (permRep φ))).hom := by
  ext : 2
  refine LinearMap.ext fun u => ?_
  simp
  rw [permSectionRep_apply, diagLin_apply]
  simp
  rw [permSectionRep_apply, permSectionRep_apply, diagLin_apply, diagLin_apply]
  simp

/-- The functions on two points as a Frobenius algebra. -/
@[instance_reducible]
def permFrobenius (φ : ℤˣ × ℤˣ →* ℤˣ) : FrobeniusObj (permAlg φ) where
  toMonObj := inferInstance
  counit := permCounitRep φ
  comul := permSection φ
  counit_comul := permSectionRep_counit_left φ
  comul_counit := permSectionRep_counit_right φ
  comul_assoc := permSectionRep_assoc φ
  mul_comul := (permSection_whiskerRight φ).symm
  mul_comul' := (whiskerLeft_permSection φ).symm

/-- The algebra `𝟙 ⊕ m`: the functions on two points exchanged by the flux operator. -/
abbrev fluxAlg : ToricRep :=
  permAlg (MonoidHom.snd ℤˣ ℤˣ)

/-- The algebra `𝟙 ⊕ m` is commutative. -/
instance isCommMonObj_fluxAlg : IsCommMonObj fluxAlg :=
  isCommMonObj_permAlg_of_charge _ rfl

/-- `𝟙 ⊕ e` is Δ-separable. -/
theorem comul_mul_chargeAlg : letI := permFrobenius (MonoidHom.fst ℤˣ ℤˣ);
    ComonObj.comul (X := chargeAlg) ≫ μ[chargeAlg] = 𝟙 chargeAlg :=
  permSection_comp_mul _

/-- `𝟙 ⊕ m` is Δ-separable. -/
theorem comul_mul_fluxAlg : letI := permFrobenius (MonoidHom.snd ℤˣ ℤˣ);
    ComonObj.comul (X := fluxAlg) ≫ μ[fluxAlg] = 𝟙 fluxAlg :=
  permSection_comp_mul _

/-- On two vectors `(1, -1)` the double braiding of `𝟙 ⊕ e` and `𝟙 ⊕ m` is `-1`. -/
theorem double_braiding_charge_flux_ne :
    (β_ chargeAlg fluxAlg).hom ≫ (β_ fluxAlg chargeAlg).hom ≠ 𝟙 (chargeAlg ⊗ fluxAlg) := by
  rw [braiding_hom_of_flux_eq_id fluxAlg flux_chargeAlg, braiding_hom_eq, Category.assoc,
    swap_hom_comp_swap_hom, Category.comp_id]
  intro h
  have h1 := congrArg (fun f : (Rep.of (permRep (MonoidHom.fst ℤˣ ℤˣ)) ⊗
      Rep.of (permRep (MonoidHom.snd ℤˣ ℤˣ)) : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶
      Rep.of (permRep (MonoidHom.fst ℤˣ ℤˣ)) ⊗ Rep.of (permRep (MonoidHom.snd ℤˣ ℤˣ)) =>
    f.hom (((1 : ℂ), (-1 : ℂ)) ⊗ₜ[ℂ] ((1 : ℂ), (-1 : ℂ)))) h
  have h2 : (2⁻¹ : ℂ) • ((((1 : ℂ), (-1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (-1 : ℂ)) +
      permRep (MonoidHom.fst ℤˣ ℤˣ) (-1, 1) ((1 : ℂ), (-1 : ℂ)) ⊗ₜ[ℂ]
        (((1 : ℂ), (-1 : ℂ)) : ℂ × ℂ) +
      (((1 : ℂ), (-1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ]
        permRep (MonoidHom.snd ℤˣ ℤˣ) (1, -1) ((1 : ℂ), (-1 : ℂ)) -
      permRep (MonoidHom.fst ℤˣ ℤˣ) (-1, 1) ((1 : ℂ), (-1 : ℂ)) ⊗ₜ[ℂ]
        permRep (MonoidHom.snd ℤˣ ℤˣ) (1, -1) ((1 : ℂ), (-1 : ℂ))) =
      (((1 : ℂ), (-1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (-1 : ℂ)) := h1
  have h3 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
    TensorProduct.map (LinearMap.fst ℂ ℂ ℂ) (LinearMap.fst ℂ ℂ ℂ)) h2
  rw [permRep_apply, permRep_apply, if_neg (by decide), if_neg (by decide)] at h3
  simp at h3
  norm_num at h3

end

end TensorCat.ToricRep
