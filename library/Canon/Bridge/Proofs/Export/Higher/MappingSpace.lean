import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Enriched.FunctorCategory

/-!
# Mapping spaces of diagrams of simplicial sets in the two parts of the library

The enriched hom of two diagrams of simplicial sets, the end of the simplicial homs at the
indices, has as its `l`-simplices the natural families of maps `A j ⊗ Δ[l] ⟶ X j`, so it is the
mapping space of the older part of the library.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace Export.MappingSpace

variable {J : Type} [SmallCategory J] (A X : J ⥤ SSet.{u})

/-- The component at an index of a simplex of a simplicial hom, as a map out of a product with a
standard simplex. -/
def component {B Y : SSet.{u}} {l : SimplexCategoryᵒᵖ} (y : (Functor.functorHom B Y).obj l) :
    B ⊗ SSet.stdSimplex.obj l.unop ⟶ Y where
  app m := ↾fun p ↦ y.app m (SSet.stdSimplex.objEquiv p.2).op p.1
  naturality m m' b := by
    ext ⟨a, s⟩
    exact ConcreteCategory.congr_hom (y.naturality b (SSet.stdSimplex.objEquiv s).op) a

variable [Enriched.FunctorCategory.HasEnrichedHom SSet.{u} A X]

/-- A simplex of the enriched hom as a natural family of maps out of products. -/
noncomputable def toMapSpace :
    Enriched.FunctorCategory.enrichedHom SSet.{u} A X ⟶ Canon.mapSpace A X where
  app l := ↾fun y ↦
    { app := fun j ↦ component ((Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X j).app l y)
      naturality := fun i j f ↦ by
        apply SSet.hom_ext
        intro m
        ext ⟨a, s⟩
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (Enriched.FunctorCategory.enrichedHom_condition' SSet.{u} A X f) l) y
        exact (ConcreteCategory.congr_hom (Functor.HomObj.congr_app h m
          (SSet.stdSimplex.objEquiv s).op) a).symm }
  naturality l l' b := by
    ext y
    refine NatTrans.ext (funext fun j ↦ ?_)
    apply SSet.hom_ext
    intro m
    ext ⟨a, s⟩
    exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app
      (NatTrans.naturality_apply (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X j) b y) m
      (SSet.stdSimplex.objEquiv s).op) a

/-- The component at an index of a natural family of maps out of products. -/
noncomputable def mapSpaceπ (j : J) :
    Canon.mapSpace A X ⟶ Functor.functorHom (A.obj j) (X.obj j) where
  app l := ↾fun φ ↦
    { app := fun m f ↦ ↾fun a ↦ (φ.app j).app m (a, SSet.stdSimplex.objEquiv.symm f.unop)
      naturality := fun {m m'} b f ↦ by
        ext a
        exact NatTrans.naturality_apply (φ.app j) b
          ((a, SSet.stdSimplex.objEquiv.symm f.unop) : (A.obj j).obj m × _) }
  naturality l l' b := by
    ext φ
    rfl

/-- A natural family of maps out of products as a simplex of the enriched hom. -/
noncomputable def ofMapSpace :
    Canon.mapSpace A X ⟶ Enriched.FunctorCategory.enrichedHom SSet.{u} A X :=
  end_.lift (mapSpaceπ A X) fun i j f ↦ by
    apply SSet.hom_ext
    intro l
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun φ ↦ Functor.functorHom_ext fun m g ↦ ?_
    ext a
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) m)
      ((a, SSet.stdSimplex.objEquiv.symm g.unop) : (A.obj i).obj m × _)).symm

/-- The components of the simplex of the enriched hom given by a natural family. -/
theorem ofMapSpace_π (j : J) :
    ofMapSpace A X ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X j = mapSpaceπ A X j :=
  end_.lift_π _ _ j

/-- The enriched hom of two diagrams is the mapping space of the older part of the library. -/
noncomputable def mapSpaceIso :
    Enriched.FunctorCategory.enrichedHom SSet.{u} A X ≅ Canon.mapSpace A X where
  hom := toMapSpace A X
  inv := ofMapSpace A X
  hom_inv_id := by
    refine end_.hom_ext (fun j ↦ ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (toMapSpace A X ≫ ·)
      (ofMapSpace_π A X j)).trans (Eq.trans ?_ (Category.id_comp _).symm))
    apply SSet.hom_ext
    intro l
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun y ↦ Functor.functorHom_ext fun m g ↦ ?_
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro l
    ext φ
    refine NatTrans.ext (funext fun j ↦ ?_)
    apply SSet.hom_ext
    intro m
    ext ⟨a, s⟩
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ofMapSpace_π A X j) l) φ
    exact (ConcreteCategory.congr_hom (Functor.HomObj.congr_app h m
      (SSet.stdSimplex.objEquiv s).op) a).trans
      (congrArg (fun t ↦ (φ.app j).app m (a, t)) (SSet.stdSimplex.objEquiv.symm_apply_apply s))

end Export.MappingSpace
