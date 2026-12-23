import Canon.DerivedGeometry.PointsFamily
import Canon.Lemmas.DerivedGeometry.EmptyDMod

/-!
# Tuples of sheaves on a prestack without points

On a prestack without points there is one tuple of quasi-coherent sheaves of each length, in every
degree: the structure map to pointed finite sets is an isomorphism.

## Main definitions and results

* `DerivedGeometry.Prestack.tensorOfEmpty`, `DerivedGeometry.Prestack.isIso_qcohProj_of_isEmpty`
* `DerivedGeometry.pointCategory`: the category with one object and its identity.
* `DerivedGeometry.emptyValues`: its functor to the prestack without points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A prestack without points has no dg points. -/
theorem isEmpty_dgPoints (hY : ∀ d, IsEmpty (Y.points.obj d)) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((dgPoints Y : SSet.{u + 1}).obj d) :=
  ⟨fun x => (hY d).false x.1.1⟩

/-- The unique map out of the dg points of a prestack without points. -/
def fromEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) {Z X : SSet.{u + 1}} :
    (dgPoints Y : SSet.{u + 1}) ⊗ Z ⟶ X where
  app d := ↾fun x => ((isEmpty_dgPoints hY d).false x.1).elim
  naturality d _ _ := ConcreteCategory.hom_ext _ _ fun x => ((isEmpty_dgPoints hY d).false x.1).elim

/-- Families over no points are coCartesian sections. -/
theorem range_tensorOfEmpty_le (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    Subcomplex.range (lift (MonoidalClosed.curry (fromEmpty hY))
      (𝟙 InfinityCat.NFin.{u + 1})) ≤ QCohTensor Y := by
  rintro d _ ⟨t, rfl⟩
  induction d using Opposite.rec with | op n =>
  exact ⟨SSet.yonedaEquiv.symm.injective (hom_ihom_dgPoints_ext hY _ _),
    fun v e => (isEmpty_dgPoints hY _).elim e⟩

/-- The families over no points, one over each chain of pointed finite sets. -/
def tensorOfEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    InfinityCat.NFin.{u + 1} ⟶ (QCohTensor Y : SSet.{u + 1}) :=
  Subcomplex.lift (lift (MonoidalClosed.curry (fromEmpty hY)) (𝟙 InfinityCat.NFin.{u + 1}))
    (range_tensorOfEmpty_le hY)

/-- The families over no points, among all families. -/
theorem tensorOfEmpty_ι (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    tensorOfEmpty hY ≫ (QCohTensor Y).ι =
      lift (MonoidalClosed.curry (fromEmpty hY)) (𝟙 InfinityCat.NFin.{u + 1}) :=
  Subcomplex.lift_ι _ _

/-- The structure map of the tuples of sheaves on a prestack without points is an isomorphism. -/
theorem isIso_qcohProj_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    IsIso (qcohProj Y) := by
  refine ⟨tensorOfEmpty hY, ?_, ?_⟩
  · refine (cancel_mono (QCohTensor Y).ι).1 ?_
    rw [Category.assoc, Category.id_comp, tensorOfEmpty_ι]
    exact CartesianMonoidalCategory.hom_ext _ _ (hom_ihom_dgPoints_ext hY _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id]; rfl)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (tensorOfEmpty_ι hY))).trans
      (lift_snd _ _)

end Prestack

/-- The category with one object and its identity, in the universes of families of prestacks. -/
structure pointCategory : Type (u + 1) where

instance instCategoryPointCategory : Category.{u} pointCategory.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- Maps of the category with one object are unique. -/
instance subsingleton_hom_pointCategory (a b : pointCategory.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The functor on `pointCategory` whose value is the prestack without points. -/
abbrev emptyValues (k : Type u) [CommRing k] : pointCategory.{u} ⥤ Prestack k :=
  (Functor.const _).obj (emptyLocus k)

end DerivedGeometry

end
