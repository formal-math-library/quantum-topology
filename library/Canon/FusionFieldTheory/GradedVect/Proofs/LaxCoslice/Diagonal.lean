import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Shape
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation

/-!
# From the squares to the triangles

A square of a bisimplicial space gives, by restriction to the triangle, a simplex of the total
simplicial space, strictly naturally in the simplex, in the labels and in the space.

## Main definitions

* `FusionFieldTheory.Codiagonal.squares C`: the simplicial spaces of squares.
* `FusionFieldTheory.Codiagonal.ofSquares C`: restriction of squares to triangles.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index part corepMap model levelMap levelMap_naturality)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The index of the square of an index. -/
def planeFunctor : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Index 2 where
  obj x := Index.mk x.1 (plane (x.2.unop 0))
  map u := planeIndex u

/-- The simplicial spaces of the squares of a functor to bisimplicial spaces, as one diagram. -/
abbrev squaresDiagram (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  planeFunctor ⋙ Functor.uncurry.obj C

/-- The simplicial spaces of squares. -/
def squares (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  Functor.curry.obj (squaresDiagram C)

/-- Restriction of squares to triangles, on the diagrams. -/
def ofSquaresDiagram (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    squaresDiagram C ⟶ diagram C where
  app x := levelMap C (planeFunctor.obj x) ≫
    Canon.mapSpace.precomp (part (triangle x.1 (x.2.unop 0))).ι (model C)
  naturality x y u := by
    have h : shapeMap u ≫ (part (triangle x.1 (x.2.unop 0))).ι =
        (part (triangle y.1 (y.2.unop 0))).ι ≫ corepMap (planeFunctor.map u) := rfl
    change (Functor.uncurry.obj C).map (planeFunctor.map u) ≫
        levelMap C (planeFunctor.obj y) ≫ Canon.mapSpace.precomp _ (model C) =
      (levelMap C (planeFunctor.obj x) ≫ Canon.mapSpace.precomp _ (model C)) ≫
        Canon.mapSpace.precomp (shapeMap u) (model C)
    rw [← Category.assoc ((Functor.uncurry.obj C).map _), ← levelMap_naturality, Category.assoc,
      Category.assoc]
    refine congrArg (levelMap C (planeFunctor.obj x) ≫ ·) ?_
    exact ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      ((congrArg (Canon.mapSpace.precomp · (model C)) h.symm).trans
        (Canon.mapSpace.precomp_comp _ _ _)))

/-- Restriction of squares to triangles. -/
def ofSquares (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) : squares C ⟶ obj C :=
  Functor.curry.map (ofSquaresDiagram C)

end FusionFieldTheory.Codiagonal
