import Canon.LanglandsStatement.HeckeActionOperad
import Canon.Lemmas.Checks.HeckeAction.Idle
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# The labels of the module

The labels are sets over the tuples that only depend on the module: neither colours nor scalars play
a part in them.

## Main definitions

* `LanglandsStatement.ConstantAction.labels`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- The labels of the module. -/
def labels : HeckeActionOperad.{u} ⥤ Type u where
  obj X := ULift (Fin X.size)
  map f := ↾fun i => ⟨f.label i.down⟩

/-- Over a base as over itself all functors are equivalences. -/
theorem segal_id {C : Type u} [Category.{0} C] {ι : Type} {P : C} {Y : ι → C}
    (f : ∀ i, P ⟶ Y i) :
    ∃ F : ∀ i, (fibre (𝟙 (nerve C)) (nerveEquiv.symm P) : SSet.{u}) ⟶
        fibre (𝟙 (nerve C)) (nerveEquiv.symm (Y i)),
      (∀ i, IsAssociatedFunctor (𝟙 (nerve C)) (nerve.edgeMk (f i)) (F i)) ∧
        IsEquivalence (Pi.lift F) := by
  have hid := isCoCartesianFibration_id (nerve C)
  have := hid.1
  have := quasicategory_fibre (𝟙 (nerve C)) (nerveEquiv.symm P)
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hid
    (nerve.edgeMk (f i))
  exact ⟨F, hF, isEquivalence_of_forall_eq _
    ⟨nerveEquiv.symm P, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ (hom_fibre_ext_of_mono _)
      fun a b => Pi.hom_ext _ _ fun i => hom_fibre_ext_of_mono _ _ _⟩

/-- Factors with one point may be added to an isomorphism. -/
theorem isEquivalence_lift_lift {X Y Z T : SSet.{u}} [Quasicategory X] (a : X ⟶ Y) (b : X ⟶ Z)
    (c : X ⟶ T) [IsIso c] (hY : ∀ {K : SSet.{u}} (f g : K ⟶ Y), f = g)
    (hZ : ∀ {K : SSet.{u}} (f g : K ⟶ Z), f = g) : IsEquivalence (lift a (lift b c)) :=
  @isEquivalence_of_isIso _ _ _ ⟨snd _ _ ≫ snd _ _ ≫ inv c, by simp,
    CartesianMonoidalCategory.hom_ext _ _ (hY _ _) (CartesianMonoidalCategory.hom_ext _ _ (hZ _ _)
      (by simp))⟩ _

/-- A map that is bijective on elements is an isomorphism of fibres. -/
theorem isIso_fibreElementsMap {C : Type u} [Category.{0} C] (F : C ⥤ Type u) {b b' : C}
    (f : b ⟶ b') (h : Function.Bijective (F.map f)) : IsIso (fibreElementsMap F f) := by
  let e := Equiv.ofBijective _ h
  refine ⟨fibreElementsFunMap F e.symm, ?_, ?_⟩
  · exact (fibreElementsFunMap_comp F (F.map f) e.symm).trans
      ((congrArg (fibreElementsFunMap F) e.symm_comp_self).trans (fibreElementsFunMap_id F b))
  · exact (fibreElementsFunMap_comp F e.symm (F.map f)).trans
      ((congrArg (fibreElementsFunMap F) e.self_comp_symm).trans (fibreElementsFunMap_id F b'))

/-- A family over the operations with one point over every colour: the map to the fibre product of
the bases is an isofibration. -/
theorem isIsofibration_lift_id {A : SSet.{u}} {q : A ⟶ nerve HeckeActionOperad.{u}}
    (hq : IsCoCartesianFibration q) :
    InfinityCat.IsIsofibration (pullback.lift (q ≫ nerveMap algebraPart) q (Category.comp_id _) :
      A ⟶ pullback (𝟙 (nerve FactorisationOperad.{u})) (nerveMap algebraPart)) := by
  have := ((isCoCartesianFibration_id (nerve FactorisationOperad.{u})).of_isPullback
    (IsPullback.of_hasPullback _ (nerveMap algebraPart.{u}))).1
  have : Quasicategory (pullback (𝟙 (nerve FactorisationOperad.{u})) (nerveMap algebraPart.{u})) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  exact (isIsofibration_of_isCoCartesianFibration hq).of_isPullback (t := 𝟙 _)
    (g := pullback.snd _ _)
    (IsPullback.of_horiz_isIso ⟨by rw [pullback.lift_snd, Category.id_comp]⟩)

end LanglandsStatement.ConstantAction

end
