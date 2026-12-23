/-
The categories of tilting modules of the two parts of the library and their semisimple quotients.
-/
import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Bridge.Proofs.Hopf.FDRepTransport
import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Bridge.Proofs.QuantumGroup.TiltingModules
import Canon.Bridge.Proofs.TensorCat.FullSubcategory
import Canon.Bridge.Proofs.TensorCat.NegligibleQuotient
import Canon.Lemmas.Tilting.Spherical
import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.QuantumGroup.TiltingCategory
import Canon.Tilting.Category

/-!
# Tilting modules and their semisimple quotients in the two parts of the library

A representation of the restricted quantum group at `ζ` is a module of the specialised Lusztig form
of the other part of the library on the same space, and this matches the tilting modules.  When the braiding
and the twist of the one category act on the spaces as those of the other, the two categories of
tilting modules are equivalent as ribbon categories, and so are their quotients by negligible
morphisms.

## Main definitions

* `QuantumGroup.RestrictedUq.otherFunctor`: the functor on all finite-dimensional representations.

## Main results

* `Tilting.isTilting_iff_otherFunctor`, `Tilting.exists_otherFunctor_obj_iso`: the functor
  carries the tilting modules to the tilting modules, and reaches all of them.
* `Tilting.exists_equivalence_quotient_negligible`: a quotient subcategory of the other part of the library on
  all tilting modules is equivalent to the quotient of this one.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace QuantumGroup.RestrictedUq

variable {I : Type} (C : CartanDatum I) {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- A representation of the restricted quantum group as a module of the specialised Lusztig form
of the other part of the library, on the same space. -/
abbrev otherFunctor : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ) ⥤
    Canon.FinDimModule k (Canon.LusztigSpecialisation C.toOther ζ) :=
  Hopf.FDRep.transport (otherBialgEquiv C k ζ) ⋙
    Hopf.FDRep.toModule k (Canon.LusztigSpecialisation C.toOther ζ)

/-- An element acts on the image as its preimage acts on the representation. -/
theorem otherFunctor_obj_action
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (u : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    ((otherFunctor C ζ).obj M).action (otherEquiv C k ζ u) = M.ρ u :=
  congrArg M.ρ ((otherBialgEquiv C k ζ).symm_apply_apply u)

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup Canon.LusztigSpecialisation

attribute [local instance] Canon.DualClosed.rightRigidCategory

section Objects

variable {I : Type} (C : CartanDatum I) {k : Type u} [Field k] [CharZero k] [Algebra ℚ k]
  (ζ : kˣ)

/-- A representation is a tilting module exactly when its image is one of the other part of the library. -/
theorem isTilting_iff_otherFunctor
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    isTilting C ζ M ↔ tiltingModules C.toOther ζ ((RestrictedUq.otherFunctor C ζ).obj M) := by
  have h : ((RestrictedUq.otherFunctor C ζ).obj M).action.comp
      (RestrictedUq.otherEquiv C k ζ).toAlgHom = M.ρ :=
    AlgHom.ext fun u => RestrictedUq.otherFunctor_obj_action C ζ M u
  rw [← isTilting_iff_tiltingModules C ζ ((RestrictedUq.otherFunctor C ζ).obj M), h]
  rfl

/-- Every tilting module of the other part of the library is the image of one of this library. -/
theorem exists_otherFunctor_obj_iso
    (Y : Canon.FinDimModule k (Canon.LusztigSpecialisation C.toOther ζ))
    (hY : tiltingModules C.toOther ζ Y) :
    ∃ M, isTilting C ζ M ∧ Nonempty ((RestrictedUq.otherFunctor C ζ).obj M ≅ Y) :=
  ⟨_, (isTilting_iff_tiltingModules C ζ Y).2 hY,
    ⟨Canon.FinDimModule.isoMk (LinearEquiv.toFGModuleCatIso (LinearEquiv.refl k Y.toFGModuleCat))
      fun u => LinearMap.ext fun v => (congrArg (fun w => Y.action w v)
        ((RestrictedUq.otherEquiv C k ζ).apply_symm_apply u))⟩⟩

end Objects

variable {I : Type} [Fintype I] {C : CartanDatum I} {ζ : ℂˣ} [Fact C.IsFiniteType]
  [(isTilting C ζ).IsMonoidal] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [BraidedCategory (isTilting C ζ).FullSubcategory]
  [(tiltingModules C.toOther ζ).IsMonoidal]
  [Canon.IsClosedUnderRightDuals (tiltingModules C.toOther ζ)]
  [BraidedCategory (tiltingModules C.toOther ζ).FullSubcategory]
  [Canon.RibbonCategory (tiltingModules C.toOther ζ).FullSubcategory]
  {θ : 𝟭 (isTilting C ζ).FullSubcategory ≅ 𝟭 (isTilting C ζ).FullSubcategory}

/-- If the braidings and twists of the two categories act on the spaces alike, then a category
that is the other part of the library's quotient of all tilting modules by negligible morphisms is, as a
braided linear category with twist, the quotient of this library. -/
theorem exists_equivalence_quotient_negligible (hθ : TensorCat.IsRibbon θ)
    (htr : ∀ {X : (isTilting C ζ).FullSubcategory} (f : X ⟶ X),
      TensorCat.ribbonTrace θ f = PivotalCategoryB.leftTrace f)
    (hβ : ∀ X Y : (isTilting C ζ).FullSubcategory,
      (β_ ((TensorCat.restrictSubcategory (RestrictedUq.otherFunctor C ζ)
          (isTilting_iff_otherFunctor C ζ)).obj X)
        ((TensorCat.restrictSubcategory (RestrictedUq.otherFunctor C ζ)
          (isTilting_iff_otherFunctor C ζ)).obj Y)).hom.hom.hom.hom.hom = (β_ X Y).hom.hom.1)
    (hΘ : ∀ X : (isTilting C ζ).FullSubcategory,
      (Canon.RibbonCategory.twist
        ((TensorCat.restrictSubcategory (RestrictedUq.otherFunctor C ζ)
          (isTilting_iff_otherFunctor C ζ)).obj X)).hom.hom.hom.hom.hom = (θ.hom.app X).hom.1)
    {P : ObjectProperty (tiltingModules C.toOther ζ).FullSubcategory} (hP : ∀ X, P X)
    {U : Type u} [Category.{v} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
    [BraidedCategory U] [RightRigidCategory U] [Canon.RibbonCategory U]
    (hU : Canon.IsQuotientSubcategory ℂ P U) :
    ∃ (F : U ⥤ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
      (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
      ∀ X, F.map (Canon.RibbonCategory.twist X).hom =
        (TensorIdeal.Quotient.natIsoId
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory) θ).hom.app (F.obj X) := by
  have := isSpherical_isTilting C ζ
  let F₀ := RestrictedUq.otherFunctor C ζ
  have hT := isTilting_iff_otherFunctor C ζ
  let Φ := TensorCat.restrictSubcategory F₀ hT
  let _ : Φ.Braided := TensorCat.restrictSubcategoryBraided F₀ hT fun X Y =>
    Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun t =>
      (LinearMap.congr_fun (hβ X Y) t).symm))
  have : Φ.IsEquivalence := TensorCat.isEquivalence_restrictSubcategory F₀ hT
    (exists_otherFunctor_obj_iso C ζ)
  have : Φ.Additive := TensorCat.additive_restrictSubcategory F₀ hT
  have : Φ.Linear ℂ := TensorCat.linear_restrictSubcategory F₀ hT
  exact TensorCat.exists_equivalence_of_isQuotientSubcategory hθ htr Φ (fun X =>
    ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext (hΘ X).symm))) hP hU

end Tilting

end
