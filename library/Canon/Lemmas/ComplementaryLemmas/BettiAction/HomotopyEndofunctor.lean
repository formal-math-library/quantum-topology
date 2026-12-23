import Canon.Lemmas.ComplementaryLemmas.BettiAction.TensorEndofunctor
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Linear endofunctors and the homotopy category of complexes

A linear endofunctor acts on the homotopy category of complexes. This respects composition, and
adjoint functors stay adjoint.

## Main definitions

* `ComplementaryLemmas.homotopyAdjunction`: adjoint functors on the homotopy categories.
* `ComplementaryLemmas.homotopyEndofunctor`: the monoidal functor from linear endofunctors.
* `ComplementaryLemmas.restrictEndofunctor`: endofunctors on the full subcategory of all objects.
-/

universe u v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

section Adjunction

variable {V : Type*} [Category* V] [Preadditive V] {W : Type*} [Category* W] [Preadditive W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Additive] [G.Additive] (adj : F ⊣ G) {ι : Type*}
  (c : ComplexShape ι)

open HomotopyCategory

/-- Adjoint additive functors are adjoint on the homotopy categories of complexes. -/
def homotopyAdjunction : F.mapHomotopyCategory c ⊣ G.mapHomotopyCategory c where
  unit :=
    { app := fun K => (quotient V c).map ((NatTrans.mapHomologicalComplex adj.unit c).app K.as)
      naturality := by
        rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
        exact congrArg (quotient V c).map
          ((NatTrans.mapHomologicalComplex adj.unit c).naturality f) }
  counit :=
    { app := fun K => (quotient W c).map ((NatTrans.mapHomologicalComplex adj.counit c).app K.as)
      naturality := by
        rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
        exact congrArg (quotient W c).map
          ((NatTrans.mapHomologicalComplex adj.counit c).naturality f) }
  left_triangle_components K := by
    have h : (F.mapHomologicalComplex c).map
        ((NatTrans.mapHomologicalComplex adj.unit c).app K.as) ≫
        (NatTrans.mapHomologicalComplex adj.counit c).app ((F.mapHomologicalComplex c).obj K.as) =
          𝟙 ((F.mapHomologicalComplex c).obj K.as) :=
      HomologicalComplex.hom_ext _ _ fun i => adj.left_triangle_components (K.as.X i)
    exact congrArg (quotient W c).map h
  right_triangle_components K := by
    have h : (NatTrans.mapHomologicalComplex adj.unit c).app
        ((G.mapHomologicalComplex c).obj K.as) ≫
        (G.mapHomologicalComplex c).map ((NatTrans.mapHomologicalComplex adj.counit c).app K.as) =
          𝟙 ((G.mapHomologicalComplex c).obj K.as) :=
      HomologicalComplex.hom_ext _ _ fun i => adj.right_triangle_components (K.as.X i)
    exact congrArg (quotient V c).map h

end Adjunction

section Endofunctors

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type w) [CommRing k] (V : Type u) [Category.{v} V] [Preadditive V] [Linear k V]
  {ι : Type*} (c : ComplexShape ι)

open HomotopyCategory

/-- A linear endofunctor acts on the homotopy category of complexes. -/
def homotopyEndofunctor :
    LinearEndofunctor k V ⥤ (HomotopyCategory V c ⥤ HomotopyCategory V c) where
  obj F := F.obj.mapHomotopyCategory c
  map f := NatTrans.mapHomotopyCategory f.hom c
  map_id F := NatTrans.mapHomotopyCategory_id c F.obj
  map_comp f g := NatTrans.mapHomotopyCategory_comp c f.hom g.hom

/-- The action on the homotopy category respects composition. -/
instance homotopyEndofunctorMonoidal : (homotopyEndofunctor k V c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun K => Iso.refl _) (by
        rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      μIso F G := NatIso.ofComponents (fun K => Iso.refl _) (by
        rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_left f X := by
        ext K
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right X f := by
        ext K
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by
        ext K
        refine (congrArg₂ (· ≫ ·) ((Z.obj.mapHomotopyCategory c).map_id _)
          (Category.id_comp _)).trans ((Category.id_comp _).trans ?_)
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm
      left_unitality X := by
        ext K
        refine Eq.symm ((congrArg₂ (· ≫ ·) ((X.obj.mapHomotopyCategory c).map_id _)
          (Category.id_comp _)).trans ((Category.id_comp _).trans rfl))
      right_unitality X := by
        ext K
        exact Eq.symm ((Category.id_comp _).trans ((Category.id_comp _).trans rfl)) }

end Endofunctors

section Restriction

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C) (hP : ∀ X, P X)

/-- An endofunctor, on the full subcategory of all objects. -/
def restrictEndofunctor : (C ⥤ C) ⥤ (P.FullSubcategory ⥤ P.FullSubcategory) where
  obj F := P.lift (P.ι ⋙ F) fun _ => hP _
  map f := { app := fun X => ObjectProperty.homMk (f.app X.obj)
             naturality := fun X Y g => by
               ext
               exact f.naturality g.hom }

/-- Restriction to the full subcategory of all objects respects composition. -/
instance restrictEndofunctorMonoidal : (restrictEndofunctor P hP).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun K => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso F G := NatIso.ofComponents (fun K => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_left f X := by
        ext K
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right X f := by
        ext K
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by
        ext K
        refine (congrArg₂ (· ≫ ·) (Z.map_id _)
          (Category.id_comp _)).trans ((Category.id_comp _).trans ?_)
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm
      left_unitality X := by
        ext K
        exact Eq.symm ((congrArg₂ (· ≫ ·) (X.map_id _)
          (Category.id_comp _)).trans ((Category.id_comp _).trans rfl))
      right_unitality X := by
        ext K
        exact Eq.symm ((Category.id_comp _).trans ((Category.id_comp _).trans rfl)) }

end Restriction

end ComplementaryLemmas
