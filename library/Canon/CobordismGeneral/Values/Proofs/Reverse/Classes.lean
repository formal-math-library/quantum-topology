import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals

/-!
# Unit corners of a diagram read backwards are counits

A map out of the corner of a pair into a diagram with the second direction read backwards has a
universal cap exactly when its square carries, in the diagram itself, the counit of an adjunction
between the two short edges on its top.

## Main results

* `CobordismGeneral.Values.isUnitCorner_revIndex_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {Z : Local.Diagram 2}

variable (Z) in
/-- The cells of a diagram with the second direction read backwards. -/
def diagramCellsRevIso :
    diagramCells (revIndex (1 : Fin 2) ⋙ Z) ≅ revSecond.obj (diagramCells Z) :=
  cellsRevSecondIso (1 : Fin 2) ((Functor.curry.obj Z).obj (1 : ℕ)) rfl

/-- The rows of the cells read backwards are Segal spaces. -/
theorem isSegalSpace_revSecond_cells_row
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((revSecond.obj (diagramCells Z)).obj a) :=
  isSegalSpace_revSpace (isSegalSpace_cells_row hZ (1 : ℕ) a)

/-- The columns of the cells read backwards are Segal spaces. -/
theorem isSegalSpace_revSecond_cells_column
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (revSecond.obj (diagramCells Z) ⋙ (evaluation _ _).obj b) :=
  isSegalSpace_cells_column hZ (1 : ℕ) b

/-- **A corner read backwards has a universal cap exactly when it carries a counit.** -/
theorem isUnitCorner_revIndex_iff (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj (revIndex (1 : Fin 2) ⋙ Z)))
    (y : (mapSpace (Local.part Local.pairCorner).toDiagram (revIndex (1 : Fin 2) ⋙ Z)) _⦋0⦌) :
    IsUnitCorner y hZ' ↔
      IsCounitSquare (Y := diagramCells Z) (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ)) (cornerBox (Z := revIndex (1 : Fin 2) ⋙ Z) y)
        (cornerTop (Z := revIndex (1 : Fin 2) ⋙ Z) y) := by
  refine Iff.trans ?_ (isUnitSquare_revSecond_iff (isSegalSpace_revSecond_cells_row hZ)
    (isSegalSpace_revSecond_cells_column hZ))
  exact ⟨fun h ↦ h.map (diagramCellsRevIso Z).hom _ _,
    fun h ↦ h.map (diagramCellsRevIso Z).inv (isSegalSpace_cells_row hZ' (1 : ℕ))
      (isSegalSpace_cells_column hZ' (1 : ℕ))⟩

end CobordismGeneral.Values

end
