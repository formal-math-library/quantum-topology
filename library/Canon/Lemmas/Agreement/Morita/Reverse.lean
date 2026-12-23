/-
Graded vector spaces with the opposite tensor product: duals and centres.
-/
import Canon.Lemmas.Agreement.Morita.ModuleModel
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.MoritaCentre.Converse
import Canon.Lemmas.TensorCat.MoritaCentre.InverseEquivalence
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.CarryNotSelfDual
import Canon.Lemmas.TensorCat.WittRelation.CenterMop
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The carry category and its opposite

For `ω' (x, y, z) = ω (z, y, x)⁻¹` the category `Vec_G^ω'` is `Vec_G^ω` with the opposite tensor
product, so the Drinfeld centres of the two are tensor equivalent. For the carry cocycle of the
group with three elements the braidings of the two centres differ.

* `RefAgreement.isTensorEquivalent_drinfeldCenter_of_reverse`: the centres are tensor equivalent.
* `RefAgreement.not_isMoritaEquivalent_carry_reverse`: the carry category is not Morita
  equivalent to its opposite.
* `RefAgreement.not_isBraidedEquivalent_drinfeldCenter_carry_reverse`: their centres are not
  braided equivalent.
* `RefAgreement.isZero_of_isTensorEquivalent_oppositeDualCat`: a module category whose dual is
  equivalent to a category with unit zero is zero.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology

namespace RefAgreement

universe w v₁ u₁ v₂ u₂ v₃ u₃ v

section Zero

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

/-- If the identity of the unit of `D` vanishes and `D` is the opposite dual of a module category,
every object of the module category is zero. -/
theorem isZero_of_isTensorEquivalent_oppositeDualCat (hD : 𝟙 (𝟙_ D) = 0)
    (h : IsTensorEquivalent k D (oppositeDualCat k C M)) (m : M) : IsZero m := by
  obtain ⟨F, hF, hT, -⟩ := h
  have := hT.1
  have h0 : 𝟙 (F.obj (𝟙_ D)) = 0 := by rw [← F.map_id, hD, F.map_zero]
  let e := Functor.Monoidal.εIso F
  have h1 : 𝟙 (𝟙_ (oppositeDualCat k C M)) = 0 := by
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h0]
    simp
  refine (IsZero.iff_id_eq_zero m).2 ?_
  exact congrArg
    (fun t => (ModuleEnd.natTrans ((oppositeDualCat.toModuleEnd k C M).map t)).app m) h1

end Zero

section Centre

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- For `ω' (x, y, z) = ω (z, y, x)⁻¹` the centres of `Vec_G^ω` and `Vec_G^ω'` are tensor
equivalent. -/
theorem isTensorEquivalent_drinfeldCenter_of_reverse {k : Type w} [Field k] {G : Type v}
    [CommGroup G] {ω ω' : mulCocycles₃ G kˣ} (h : ∀ x y z, ω'.1 x y z = (ω.1 z y x)⁻¹) :
    IsTensorEquivalent k (DrinfeldCenter (VecG k ω)) (DrinfeldCenter (VecG k ω')) := by
  have := unmopFunctor_additive (VecG k ω)
  have := unmopFunctor_linear (VecG k ω) k
  have : MonoidalPreadditive (VecG k ω)ᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k (VecG k ω)ᴹᵒᵖ := monoidalLinear_mop k
  let F := DrinfeldCenter.revToMop (VecG k ω)
  have : F.IsEquivalence :=
    inferInstanceAs (DrinfeldCenter.mopEquivalence (VecG k ω)).functor.IsEquivalence
  have : F.Additive := ⟨fun {X Y f g} => DrinfeldCenter.hom_ext
    ((unmopFunctor _).map_injective (by
      simp only [Functor.map_add]; exact (DrinfeldCenter.forget (VecG k ω)).map_add))⟩
  have : F.Linear k := ⟨fun {X Y} f r => DrinfeldCenter.hom_ext
    ((unmopFunctor _).map_injective (by
      simp only [Functor.map_smul]; exact (DrinfeldCenter.forget (VecG k ω)).map_smul r f))⟩
  let _ := VecG.reverseMonoidal (ω := ω) (ω' := ω') h
  let R : VecG k ω' ⥤ (VecG k ω)ᴹᵒᵖ := VecG.reverse ω ω'
  have : (mopFunctor (VecG k ω)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv (VecG k ω)).isEquivalence_functor
  have : R.IsEquivalence := by
    change (VecG.reverse ω ω').IsEquivalence
    unfold VecG.reverse
    infer_instance
  have : R.Additive := ⟨fun {X Y f g} => (unmopFunctor _).map_injective
    (by rw [(unmopFunctor _).map_add]; rfl)⟩
  have : R.Linear k := ⟨fun {X Y} f r => (unmopFunctor _).map_injective
    (by rw [(unmopFunctor _).map_smul]; rfl)⟩
  have hR : IsTensorEquivalent k (VecG k ω') (VecG k ω)ᴹᵒᵖ :=
    ⟨R, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  obtain ⟨G', _, hG, hGe⟩ := DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
    (DrinfeldCenter.isInherited k (VecG k ω')) (DrinfeldCenter.isInherited k (VecG k ω)ᴹᵒᵖ) hR
  have h1 : IsTensorEquivalent k (RevBraided (DrinfeldCenter (VecG k ω)))
      (DrinfeldCenter (VecG k ω)ᴹᵒᵖ) :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  have h2 : IsTensorEquivalent k (DrinfeldCenter (VecG k ω'))
      (DrinfeldCenter (VecG k ω)ᴹᵒᵖ) := ⟨G', inferInstance, hG, hGe⟩
  exact IsTensorEquivalent.trans (D := DrinfeldCenter (VecG k ω)ᴹᵒᵖ) h1 h2.symm

end Centre

section Carry

variable {ω' : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ}
  (h : ∀ x y z, ω'.1 x y z =
    ((mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle).1 z y x)⁻¹)

include h in
/-- The carry category is not Morita equivalent to the same category with the opposite tensor
product. -/
theorem not_isMoritaEquivalent_carry_reverse :
    ¬ IsMoritaEquivalent ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle))
      (VecG ℂ ω') := by
  intro hM
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  have := VecG.isFusion (k := ℂ) (ω := ω')
  obtain ⟨M, _, _, _, _, _, hf, hs, -, hd⟩ :=
    exists_of_isMoritaEquivalent_universe.{_, _, _, _, _, 1} hM
  have := isExactModuleCategory_of_isSemisimple ℂ
    (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M
  have hd' : IsTensorEquivalent ℂ (VecG ℂ ω') (ModuleEnd ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M)ᴹᵒᵖ := hd
  have hfus : IsFusion ℂ (ModuleEnd ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M)ᴹᵒᵖ :=
    hd'.isFusion
  have hT : ∀ y : Multiplicative (ZMod 3),
      Circle.toUnits (carryCocycleB y 1 1) * Circle.toUnits (carryCocycleB y (y * y) y) *
          Circle.toUnits (carryCocycleB y y y) * Circle.toUnits (carryCocycleB 1 1 y) =
        Circle.toUnits (if y = 1 then 1 else cubeRoot) := fun y => by
    rw [← map_mul, ← map_mul, ← map_mul, carryCocycle_cube]
  have hinj : Function.Injective Circle.toUnits := fun a b hab =>
    Circle.ext (congrArg (fun u : ℂˣ => (u : ℂ)) hab)
  refine VecG.not_isTensorEquivalent_of_cubeTwist (ω := ω')
    (ω' := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
    (Multiplicative.ofAdd 1) (by decide) (fun y e => ?_)
    (hd'.trans (VecG.isTensorEquivalent_mop_moduleEnd_of_cubeTwist (by decide) (fun g hg e => by
      change Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ = 1 at e
      rw [hT, if_neg hg] at e
      exact cubeRoot_ne_one (hinj (e.trans (map_one _).symm)))).symm)
  have hg := hT (Multiplicative.ofAdd 1)
  rw [if_neg (by decide)] at hg
  rw [h, h, h, h] at e
  change Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ =
    (Circle.toUnits _)⁻¹ * (Circle.toUnits _)⁻¹ * (Circle.toUnits _)⁻¹ * (Circle.toUnits _)⁻¹ at e
  rw [hT y] at e
  have e2 : Circle.toUnits (if y = 1 then 1 else cubeRoot) = Circle.toUnits cubeRoot⁻¹ := by
    rw [map_inv, e, ← hg]; simp only [mul_inv]; ac_rfl
  have e3 := hinj e2
  split_ifs at e3
  · exact cubeRoot_ne_one (inv_eq_one.1 e3.symm)
  · exact cubeRoot_ne_inv e3

include h in
/-- The Drinfeld centres of the carry category and of the same category with the opposite tensor
product are not braided equivalent. -/
theorem not_isBraidedEquivalent_drinfeldCenter_carry_reverse :
    ¬ IsBraidedEquivalent ℂ
      (DrinfeldCenter (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)))
      (DrinfeldCenter (VecG ℂ ω')) := by
  intro hB
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  have := VecG.isFusion (k := ℂ) (ω := ω')
  obtain ⟨P, _, hadd, hlin, hess⟩ := MoritaCentre.exists_inverse_braided hB
  exact not_isMoritaEquivalent_carry_reverse h (MoritaCentre.isMoritaEquivalent_of_essSurj P)

end Carry

end RefAgreement
