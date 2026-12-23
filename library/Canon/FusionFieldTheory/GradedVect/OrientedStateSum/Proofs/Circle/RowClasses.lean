/-
The component of the square under a value on a row.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SquareComponents
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation

/-!
# The squares under values on rows

The value on a row is the inverse of an invertible bracket followed by the pinned square of the
row, so the square under it is in the component of the value of the shifted cells at the row with
its second cut doubled.  For a cut and a cup closing a circle this is the square of the circle.

## Main results

* `FusionFieldTheory.Handles.cellClass_eq_of_isRowValue`: **the square under a value on a row.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM (m : SegalGamma)}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {u : levelPoint (pinned (labelCells M m)) 0}
  {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}

/-- **The square under a value on a row** is in the component of the value of the shifted cells on
the row with its second cut doubled. -/
theorem cellClass_eq_of_isRowValue {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue W u κ V) :
    cellClass V = SSet.π₀.mk ((boxValue W m 0 1).app (op ⦋0⦌)
      (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ)) := by
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hb, rfl⟩ := hV
  let h := isMarked_label hM (m : SegalGamma)
  let hc := CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hM (m : SegalGamma)
  let c₀ : h.isPinned.Cell (edgeOf _ ω 0 1) Fa.edge := eqToHom (congrArg HoPoint.mk h₀₁)
  let c₁ : h.isPinned.Cell (edgeOf _ ω 1 2) R.edge := eqToHom (congrArg HoPoint.mk h₁₂)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) c₀ c₁
  refine (squareClass_comp_left hc (hW := h.isPinned) _ _).trans ?_
  refine (squareClass_of_arrow_eq _ k ?_).trans (congrArg SSet.π₀.mk hb.square.image)
  exact HoPoint.arrow_edgeHom k hs ht

end FusionFieldTheory.Handles
