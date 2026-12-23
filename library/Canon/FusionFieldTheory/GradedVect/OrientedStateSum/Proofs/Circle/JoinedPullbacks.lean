/-
Cells over rows, pulled back along maps of curves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.UniversalBoundary

/-!
# Pulled back cells over rows

Cells with first column at the unit and rows at the outer faces pull back along maps of diagrams
of curves to such cells.

## Main results

* `FusionFieldTheory.CircleValue.whiskerLeft_comp_head`: the first column of pulled back cells.
* `FusionFieldTheory.CircleValue.whiskerLeft_comp_tail`: the rows of pulled back cells.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X Y : Local.Diagram 1}

/-- Cells with rows at the outer faces pull back to cells with the pulled back rows. -/
theorem whiskerLeft_comp_tail (ψ : X ⟶ Y)
    {W : joinIndex ⋙ Y ⟶ onLevels shiftLevels ⋙ model C} {φ : forgetLast ⋙ Y ⟶ model C}
    (ht : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight Y ≫ φ) :
    (Functor.whiskerLeft joinIndex ψ ≫ W) ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight X ≫ Functor.whiskerLeft forgetLast ψ ≫ φ := by
  rw [Category.assoc, ht, ← Category.assoc, Functor.whiskerLeft_comp_whiskerRight, Category.assoc]

/-- Cells at the first column pull back to cells there. -/
theorem whiskerLeft_comp_head (ψ : X ⟶ Y)
    {W : joinIndex ⋙ Y ⟶ onLevels shiftLevels ⋙ model C}
    (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) :
    (Functor.whiskerLeft joinIndex ψ ≫ W) ≫ headRestrict (model C) =
      pointFrom _ ≫ unitVertices C p := by
  rw [Category.assoc, hh, ← Category.assoc]
  exact congrArg (· ≫ _) (pointFrom_unique _)

end FusionFieldTheory.CircleValue

end
