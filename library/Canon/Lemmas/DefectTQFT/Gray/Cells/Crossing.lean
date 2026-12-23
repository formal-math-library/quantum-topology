import Canon.Lemmas.DefectTQFT.Gray.Cells.Movie
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Normal
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# A crossing is a cell

The crossing is pictured by a movie of two lanes with the two orders of its factors on the
boundary, so it is the product on the first order with the top turned.

## Main results

* `DefectTQFT.DualPresentation.isCell_crossing`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}

/-- A crossing is a cell. -/
theorem DualPresentation.isCell_crossing (P : DualPresentation A) {a b c : A.data.D3}
    {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c} (X : FoldedSequence f f')
    (Y : FoldedSequence g g') : P.IsCell (P.dualGrayBordisms.crossing X Y) := by
  obtain ⟨δ₀, h0, -, hδ⟩ := exists_isNormal_crossing FoldedLabel.isLineOrTurn_glyph X Y
  obtain ⟨h, E, hM, hnormal, hbd, -, -, hlev⟩ := hδ δ₀ h0 le_rfl
  have htame : ∀ {p q : SurfaceWord A.data a c} (Z : FoldedSequence p q),
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 := fun Z =>
    (StepSequence.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph Z).isTame
  refine isCell_of_movie (P := crossCells FoldedLabel.glyph X Y) hM (fun l _ x v w hx => ?_)
    (fun l _ x v v' w hx => ?_)
    (fun x y z z' hy => hlev x y z z' (hy.imp (·.le) (·.ge))) hbd (htame _) (htame _)
      (hnormal P.toPresentation fun _ => 0).pictured
  · unfold crossCells
    split_ifs <;> simp only [diagramCell, Matrix.cons_val_zero, StepSequence.drawing] <;>
      rcases hx with hx | hx
    · rw [(Y.drawingAt_outside _ _ x).2 hx]; rfl
    · rw [(Y.drawingAt_outside _ _ x).1 hx]; rfl
    · rw [(X.drawingAt_outside _ _ x).2 hx]; rfl
    · rw [(X.drawingAt_outside _ _ x).1 hx]; rfl
  · unfold crossCells
    split_ifs
    exacts [diagramCell_ends _ Y x v v' w hx, diagramCell_ends _ X x v v' w hx]

end DefectTQFT

end
