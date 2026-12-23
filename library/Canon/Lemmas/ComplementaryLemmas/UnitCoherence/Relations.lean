/-
The relations between the degrees of the structure 2-cells of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Conjugates
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Relations between the degrees

The unit axioms, the axiom of the `(2, 2)`-shuffle polytope and the compatibility of the syllepsis
with the hexagonator `R` express the degrees of `λ`, `ρ`, `S` and of the syllepsis by those of the
pentagonator and of `R`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  [UnitorMark U] [AssocMark U]

theorem degLambda_eq {ν : TwoUnitors U} {π : Pentagonator S} (h : ν.UnitPrism₂ π) :
    degLambda U ν = (degπ U π)⁻¹ := by
  have e := congrArg (deg U.unit) (h U.unit U.unit U.unit)
  simp at e
  norm_cast at e
  rw [← mul_assoc, mul_eq_right] at e
  exact eq_inv_of_mul_eq_one_left e

theorem degRho_eq {ν : TwoUnitors U} {π : Pentagonator S} (h : ν.UnitPrism₃ π) :
    degRho U ν = (degπ U π)⁻¹ := by
  have e := congrArg (deg U.unit) (h U.unit U.unit U.unit)
  simp at e
  norm_cast at e
  rw [mul_comm, mul_right_cancel_iff] at e
  rw [e, inv_inv]

variable {β : Braiding S} [BraidMark U β]

theorem degS_eq {H : Hexagonators β} {π : Pentagonator S} (h : H.ShuffleTwoTwo π) :
    degS U H = degR U H * (degπ U π)⁻¹ * (degπ U π)⁻¹ := by
  have e := congrArg (deg U.unit) (h U.unit U.unit U.unit U.unit)
  simp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, deg_bicategoricalComp,
    deg_whiskerLeft, deg_whiskerRight, deg_id, one_mul, mul_one, deg_hexR_inv, deg_leftMate,
    deg_rightMate, deg_hexS_hom, deg_whiskerTensorRight_hom, Iso.symm_hom, Iso.symm_inv,
    deg_assocCounitIso_inv, deg_assocCounitIso_hom, deg_assocUnitIso_hom, deg_assocUnitIso_inv,
    deg_tensorRightIso3_hom, deg_tensorLeftIso3_hom, deg_whiskerTensorLeft_hom,
    deg_whiskerTensorLeft_inv, deg_whiskerTensorRight_inv, deg_pentagonator_hom, Iso.trans_hom,
    Iso.trans_inv, deg_comp, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, deg_tensorHomIso_hom, deg_tensorHomIso_inv, Iso.refl_hom, Iso.refl_inv,
    deg_tensorIdIso_hom, deg_tensorIdIso_inv, deg_assocNat_hom, deg_assocNat_inv,
    deg_assocInvNat_hom, deg_assocInvNat_inv, deg_conjApp_inv, deg_tensorInterchange_hom] at e
  norm_cast at e
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [ofMul_mul, ofMul_inv] at e ⊢
  grind

theorem degσ_eq {H : Hexagonators β} {σ : Syllepsis β} (h : σ.CompatR H) :
    degσ U σ = (degR U H)⁻¹ * (degS U H)⁻¹ := by
  have e := congrArg (deg U.unit) (h U.unit U.unit U.unit)
  have hs : deg U.unit (H.hexSConj U.unit U.unit U.unit).inv = ((degS U H)⁻¹ : (Scalar U.unit)ˣ) :=
    deg_inv_of_hom (deg_hexSConj_hom U.unit U.unit U.unit H)
  simp [Syllepsis.compatRSide, hs] at e
  norm_cast at e
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [ofMul_mul, ofMul_inv] at e ⊢
  grind

end ComplementaryLemmas.UnitCoherence
