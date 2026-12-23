import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# The simplicial category of diagrams of simplicial sets

Diagrams `I ⥤ SSet` form a simplicial category whose simplicial sets of maps are the mapping
spaces of `Canon.mapSpace`: their `l`-simplices are the natural families `X d ⊗ Δ[l] ⟶ Y d`.

## Main definitions

* `CobordismGeneral.Models.SpaceDiagram I`: the diagrams, as objects of the simplicial category.
* `CobordismGeneral.Models.evalSimplex`: a simplex of a mapping space acting on simplices of the
  values.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace CobordismGeneral.Models

/-- The diagrams of simplicial sets on `I`, as the objects of a simplicial category. -/
structure SpaceDiagram (I : Type) [SmallCategory I] : Type (u + 1) where
  /-- The diagram. -/
  diagram : I ⥤ SSet.{u}

variable {I : Type} [SmallCategory I]

namespace SpaceDiagram

instance : Category.{u} (SpaceDiagram.{u} I) where
  Hom X Y := X.diagram ⟶ Y.diagram
  id X := 𝟙 X.diagram
  comp f g := f ≫ g

/-- The composite of two simplices of mapping spaces: at every index the second is applied to the
values of the first, with the same parameter. -/
def compHom {X Y Z : I ⥤ SSet.{u}} {q : SimplexCategoryᵒᵖ} (φ : (Canon.mapSpace X Y).obj q)
    (ψ : (Canon.mapSpace Y Z).obj q) : (Canon.mapSpace X Z).obj q where
  app d := lift (φ.app d) (snd _ _) ≫ ψ.app d
  naturality d d' f := by
    have h : X.map f ▷ SSet.stdSimplex.obj q.unop ≫ φ.app d' = φ.app d ≫ Y.map f := φ.naturality f
    have h' : Y.map f ▷ SSet.stdSimplex.obj q.unop ≫ ψ.app d' = ψ.app d ≫ Z.map f := ψ.naturality f
    change X.map f ▷ SSet.stdSimplex.obj q.unop ≫ lift (φ.app d') (snd _ _) ≫ ψ.app d' = _
    rw [comp_lift_assoc, h, whiskerRight_snd, Category.assoc, ← h', lift_whiskerRight_assoc]

/-- Composition of simplices of mapping spaces. -/
def compMap (X Y Z : I ⥤ SSet.{u}) :
    Canon.mapSpace X Y ⊗ Canon.mapSpace Y Z ⟶ Canon.mapSpace X Z where
  app _ := ↾fun p ↦ compHom p.1 p.2
  naturality _ _ _ := rfl

/-- The constant simplices at the identity. -/
def idMap (X : I ⥤ SSet.{u}) : 𝟙_ SSet.{u} ⟶ Canon.mapSpace X X where
  app _ := ↾fun _ ↦ { app := fun _ ↦ fst _ _, naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Maps of diagrams are the vertices of the mapping space. -/
noncomputable def homEquivVertex (X Y : I ⥤ SSet.{u}) :
    (X ⟶ Y) ≃ (Canon.mapSpace X Y) _⦋0⦌ :=
  Equiv.ofBijective Canon.mapSpace.ofHom
    ⟨fun _ _ ↦ Canon.mapSpace.ofHom_injective, Canon.mapSpace.ofHom_surjective⟩

noncomputable instance : SimplicialCategory (SpaceDiagram.{u} I) where
  Hom X Y := Canon.mapSpace X.diagram Y.diagram
  id X := idMap X.diagram
  comp X Y Z := compMap X.diagram Y.diagram Z.diagram
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv {X Y} := (homEquivVertex X.diagram Y.diagram).trans
    (Canon.mapSpace X.diagram Y.diagram).unitHomEquiv.symm
  homEquiv_id X := by
    apply (SSet.unitHomEquiv _).injective
    rfl
  homEquiv_comp f g := by
    apply (SSet.unitHomEquiv _).injective
    refine NatTrans.ext (funext fun j ↦ ?_)
    rfl

end SpaceDiagram

variable {X Y Z : SpaceDiagram.{u} I} {q q' : SimplexCategoryᵒᵖ}

/-- A simplex of a mapping space applied to a simplex of a value, along the diagonal. -/
def evalSimplex (φ : (SimplicialCategory.sHom X Y).obj q) (d : I)
    (a : (X.diagram.obj d).obj q) : (Y.diagram.obj d).obj q :=
  (φ.app d).app q (a, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))

/-- Evaluation commutes with simplicial operators. -/
theorem evalSimplex_map (φ : (SimplicialCategory.sHom X Y).obj q) (d : I) (θ : q ⟶ q')
    (a : (X.diagram.obj d).obj q) :
    evalSimplex ((SimplicialCategory.sHom X Y).map θ φ) d ((X.diagram.obj d).map θ a) =
      (Y.diagram.obj d).map θ (evalSimplex φ d a) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (φ.app d) θ _)
  exact congrArg ((φ.app d).app q') (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)))

/-- Evaluation is natural in the index. -/
theorem evalSimplex_natural (φ : (SimplicialCategory.sHom X Y).obj q) {d d' : I} (f : d ⟶ d')
    (a : (X.diagram.obj d).obj q) :
    evalSimplex φ d' ((X.diagram.map f).app q a) = (Y.diagram.map f).app q (evalSimplex φ d a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) q)
    ((a, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)) :
      (X.diagram.obj d).obj q × (SSet.stdSimplex.obj q.unop : SSet.{u}).obj q)

/-- Evaluation of the constant simplex at the identity. -/
theorem evalSimplex_id (d : I) (a : (X.diagram.obj d).obj q) :
    evalSimplex ((eId SSet X).app q PUnit.unit) d a = a :=
  rfl

/-- Evaluation of a composite is the composite of the evaluations. -/
theorem evalSimplex_comp (φ : (SimplicialCategory.sHom X Y).obj q)
    (ψ : (SimplicialCategory.sHom Y Z).obj q) (d : I) (a : (X.diagram.obj d).obj q) :
    evalSimplex ((SimplicialCategory.sHomComp X Y Z).app q (φ, ψ)) d a =
      evalSimplex ψ d (evalSimplex φ d a) :=
  rfl

end CobordismGeneral.Models
