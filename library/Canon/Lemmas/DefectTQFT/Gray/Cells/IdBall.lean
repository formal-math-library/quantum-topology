import Canon.Lemmas.DefectTQFT.Gray.Cells.Cell
import Canon.Lemmas.DefectTQFT.Gray.Presented
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Identity

/-!
# The identity ball is a cell

The ball of an identity is in normal form in the product picture, so it is the cell over its
diagram with nothing turned.

## Main results

* `DefectTQFT.turnFace_refl`, `DefectTQFT.DualPresentation.isProductCell_idBall`.
* `DefectTQFT.DualPresentation.isCell_idBall`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

/-- Turning by the identity turns nothing. -/
theorem turnFace_refl (c : Bool) (q : Fin 3 → ℝ) :
    turnFace c (Homeomorph.refl (ℝ × ℝ)) q = q := by
  unfold turnFace
  by_cases h : q 2 = if c then 1 else 0
  · rw [if_pos h]
    funext i
    fin_cases i <;> rfl
  · rw [if_neg h]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} (P : DualPresentation A) {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The ball of an identity is the product turned nowhere. -/
theorem DualPresentation.isProductCell_idBall (X : FoldedSequence f g) :
    P.IsProductCell (P.dualGrayBordisms.idBall X) X (Homeomorph.refl _) (Homeomorph.refl _) := by
  obtain ⟨η, hη, hη₄, hX⟩ := X.exists_margin FoldedLabel.glyph
  have hn := isNormal_of_idBall (δ := η / 2) FoldedLabel.isLineOrTurn_glyph (P.idBall_isBall X)
    (hX η le_rfl) hη₄ (half_pos hη) (by linarith) fun _ => 0
  have hp := hn.pictured
  rw [piercedCube_empty] at hp
  refine ⟨IsDiagramMap.refl fun _ _ => rfl, IsDiagramMap.refl fun _ _ => rfl, ?_⟩
  simp only [turnFace_refl]
  exact hp

/-- The ball of an identity is a cell. -/
theorem DualPresentation.isCell_idBall (X : FoldedSequence f g) :
    P.IsCell (P.dualGrayBordisms.idBall X) :=
  ⟨_, P.isProductCell_idBall X⟩

end DefectTQFT

end
