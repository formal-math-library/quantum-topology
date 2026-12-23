import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

universe v u

open CategoryTheory Opposite

namespace CategoryTheory.Functor.CorepresentableBy

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}

def compRightAdjoint (adj : F ⊣ G) {X : C ⥤ Type v} {A : C} (e : X.CorepresentableBy A) :
    (G ⋙ X).CorepresentableBy (F.obj A) where
  homEquiv := (adj.homEquiv A _).trans e.homEquiv
  homEquiv_comp g f := by
    simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_right, e.homEquiv_comp,
      Functor.comp_map]

end CategoryTheory.Functor.CorepresentableBy

namespace AlgebraicGeometry.FunctorOfPoints

abbrev spec (R : CommRingCat.{u}) : CommRingCat.{u} ⥤ Type u :=
  coyoneda.obj (op R)

noncomputable abbrev ringOfFunctions {C : Type u} [Category.{v} C] (S : C ⥤ Type v)
    [S.IsCorepresentable] : C :=
  S.coreprX

abbrev AffineFunctor (C : Type u) [Category.{v} C] : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory (fun F : C ⥤ Type v ↦ F.IsCorepresentable)

abbrev SchemeOver (R : CommRingCat.{u}) : Type (u + 1) :=
  Over (Spec R)

def SchemeOver.IsFiniteType {R : CommRingCat.{u}} (X : SchemeOver R) : Prop :=
  LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

variable (k k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']

noncomputable def baseChangeAdj :
    CommRingCat.tensorProd (CommRingCat.of k) (CommRingCat.of k') ⊣
      Under.map (CommRingCat.ofHom (algebraMap k k')) :=
  (Under.mapPushoutAdj _).ofNatIsoLeft
    (CommRingCat.tensorProdIsoPushout (CommRingCat.of k) (CommRingCat.of k')).symm

noncomputable def baseChange :
    (Under (CommRingCat.of k) ⥤ Type u) ⥤ (Under (CommRingCat.of k') ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (Under.map (CommRingCat.ofHom (algebraMap k k')))

noncomputable def AffineFunctor.baseChange :
    AffineFunctor (Under (CommRingCat.of k)) ⥤ AffineFunctor (Under (CommRingCat.of k')) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ FunctorOfPoints.baseChange k k') fun X ↦
    haveI : X.obj.IsCorepresentable := X.property
    (X.obj.corepresentableBy.compRightAdjoint (baseChangeAdj k k')).isCorepresentable

noncomputable def weilRestriction :
    (Under (CommRingCat.of k') ⥤ Type u) ⥤ (Under (CommRingCat.of k) ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (CommRingCat.tensorProd (CommRingCat.of k) (CommRingCat.of k'))

end AlgebraicGeometry.FunctorOfPoints
