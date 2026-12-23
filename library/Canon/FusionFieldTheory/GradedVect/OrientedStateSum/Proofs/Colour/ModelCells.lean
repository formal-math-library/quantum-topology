/-
Squares of total spaces read in the model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LineUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSlabSquare

/-!
# Units read in the model

A square of a total space read at the index of squares in the model is its image under the
comparison with the model, so the unit of a square is carried there.

## Main results

* `FusionFieldTheory.Colour.modelSquare_totalCellAt`: the square in the model.
* `FusionFieldTheory.Colour.isUnitSquare_modelSquare`: **the unit in the model.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.CosliceTwo (familyObj)

noncomputable section

namespace FusionFieldTheory.Colour

variable {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}}

/-- A square read in the model is the image of its cell. -/
theorem modelSquare_imageAt (k : K ⟶ (L.obj ((1 : ℕ) : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))) (t : K _⦋0⦌) :
    (k ≫ modelSquare L).app (op ⦋0⦌) t =
      imageAt (Bridge.cellsMap 1 ((Extension.toModel L).app ((1 : ℕ) : SegalGamma)))
        (((k ≫ (L.obj ((1 : ℕ) : SegalGamma)).map (pairCell 1 1).op).app (op ⦋0⦌) t :
          (((L.obj ((1 : ℕ) : SegalGamma)).obj (op (DualPart.cellIndex 1 1)))) _⦋0⦌)) :=
  rfl

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))

/-- In a total space the cell of a square is the square. -/
theorem familyObj_map_pairCell :
    ((familyObj T).obj ((1 : ℕ) : SegalGamma)).map (pairCell 1 1).op = 𝟙 _ := by
  have e : CosliceTwo.entries.map (X := (((1 : ℕ) : SegalGamma), op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)))
      (Y := (((1 : ℕ) : SegalGamma), op (DualPart.cellIndex 1 1)))
      ((𝟙 _, (pairCell 1 1).op)) = 𝟙 _ := rfl
  exact (congrArg (Functor.uncurry.obj (T ⋙ CosliceTwo.diagramFunctor)).map e).trans
    ((Functor.uncurry.obj (T ⋙ CosliceTwo.diagramFunctor)).map_id _)

/-- **A square of a total space read in the model is the image of the square.** -/
theorem modelSquare_totalCellAt (k : K ⟶ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))) (t : K _⦋0⦌) :
    (k ≫ modelSquare (familyObj T)).app (op ⦋0⦌) t =
      imageAt (Bridge.cellsMap 1 ((Extension.toModel (familyObj T)).app ((1 : ℕ) : SegalGamma)))
        (totalCellAt (T := T) (r := 1) k t) := by
  have h := modelSquare_imageAt (L := familyObj T) k t
  have e : k ≫ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).map (pairCell 1 1).op = k :=
    (congrArg (k ≫ ·) (familyObj_map_pairCell T)).trans (Category.comp_id k)
  rw [e] at h
  exact h

/-- **A unit of a total space is one in the model.** -/
theorem isUnitSquare_modelSquare
    {hr : ∀ a, IsSegalSpace ((((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1 ⋙
      (evaluation _ _).obj b)}
    (hr' : ∀ a, IsSegalSpace ((diagramCells (model (familyObj T))).obj a))
    (hc' : ∀ b, IsSegalSpace (diagramCells (model (familyObj T)) ⋙ (evaluation _ _).obj b))
    {k : K ⟶ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))}
    {z : levelPoint (((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1) 2} (t : K _⦋0⦌)
    (h : IsUnitSquare hr hc (totalCellAt (T := T) (r := 1) k t) z) :
    IsUnitSquare hr' hc' ((k ≫ modelSquare (familyObj T)).app (op ⦋0⦌) t)
      (mapPoint (Bridge.cellsMap 1
        ((Extension.toModel (familyObj T)).app ((1 : ℕ) : SegalGamma))) z) := by
  rw [modelSquare_totalCellAt]
  exact h.map _ hr' hc'

end FusionFieldTheory.Colour
