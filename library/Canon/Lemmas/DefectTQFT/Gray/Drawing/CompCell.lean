import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.DefectTQFT.Gray.Grid.TimeSplit
import Canon.Lemmas.DefectTQFT.Gray.Blend

/-!
# Drawings of sequences are straight near the ends of their time

* `DefectTQFT.StepSequence.isQuarterStraight`: in the first and in the last quarter of its time a
  sequence is drawn as straight surfaces.
-/

noncomputable section

namespace DefectTQFT.StepSequence

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- A sequence is straight in the first and in the last quarter of its time. -/
theorem isQuarterStraight (X : StepSequence G f g) (x : ℝ) :
    IsQuarterStraight X.gens.length fun τ => X.drawingAt glyph τ x :=
  ⟨fun t ht => (X.drawingAt_of_le_quarter glyph ht x).trans
      (X.drawingAt_of_le_quarter glyph (by norm_num) x).symm,
    fun t ht => (X.drawingAt_of_quarter_le glyph ht x).trans
      (X.drawingAt_of_quarter_le glyph (by linarith) x).symm⟩

end DefectTQFT.StepSequence

end
