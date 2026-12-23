/-
The line label and its dual as strands onto one sheet.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.DualStrand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Object
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.VertexSlides

/-!
# The strands of a pipe

The line label with one of its sheets is crossed by a line onto the other sheet through the
weighted vertices.  The crossing of the dual is the transpose of the crossing back, so its
slides are the transposes of the slides of the line label crossing back.

## Main results

* `FieldTheoryResults.Orbifold.isCrossing_line`, `FieldTheoryResults.Orbifold.isCrossingBar_line`.
* `FieldTheoryResults.Orbifold.isCrossing_dualLine`, `FieldTheoryResults.Orbifold.isCrossingBar_dualLine`.
* `FieldTheoryResults.Orbifold.dualLine_slide_fst`, `dualLine_slide_snd`, `dualLine_slide_third`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weighted vertex onto a sheet is a crossing of the line label with the other sheet. -/
theorem isCrossing_line (j : Fin 2) :
    D.IsCrossing (D.sheetBimodule j) j.rev (vertexAt D j) := by
  refine ⟨contraction_vertexAt D j, ?_, vertexAt_left D j, ?_, ?_⟩
  · simpa [sheetBimodule] using vertexAt_contraction D j.rev
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · change actSecondRight (D.actAt 1) D.T ≫ D.vertexBar =
        D.vertexBar ▷ D.A ≫ actSecondRight (D.actAt 0) D.T
      have e : actSecondRight (D.actAt 1) D.T ≫ D.alphaBar =
          D.alphaBar ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := D.alphaBar_right_second
      simp only [vertexBar, comp_whiskerRight, Category.assoc]
      rw [actSecondRight_natural_fst, ← reassoc_of% e,
        ← reassoc_of% actSecondRight_natural_fst (D.actAt 1) (D.sheetWeight 0).hom]
    · exact (D.vertex_right_second).symm
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · change actSecondRight (D.actAt 0) D.T ≫ D.vertexBar =
        D.vertexBar ▷ D.A ≫ actFirstRight false (D.actAt 0) D.T
      have e : actSecondRight (D.actAt 0) D.T ≫ D.alphaBar =
          D.alphaBar ▷ D.A ≫ actFirstRight false (D.actAt 0) D.T := D.alphaBar_right_first
      simp only [vertexBar, comp_whiskerRight, Category.assoc]
      rw [actFirstRight_natural_fst false (D.actAt_sheetWeight 1 0) D.T, ← reassoc_of% e,
        ← reassoc_of% actSecondRight_natural_fst (D.actAt 0) (D.sheetWeight 0).hom]
    · exact (D.vertex_right_third).symm

/-- The line label crossed and crossed back is its contraction below. -/
theorem line_comp_bar (j : Fin 2) : vertexAt D j ≫ vertexAt D j.rev =
    contraction (D.sheetBimodule j).actRight D.bimodule.actLeft :=
  vertexAt_comp D j

/-- The line label crossed back and crossed is its contraction above. -/
theorem line_bar_comp (j : Fin 2) : vertexAt D j.rev ≫ vertexAt D j =
    contraction (D.actAt j.rev) (D.sheetBimodule j).actLeft := by
  simpa [sheetBimodule] using vertexAt_comp D j.rev

/-- The weighted vertex back is a crossing back of the line label. -/
theorem isCrossingBar_line (j : Fin 2) :
    D.IsCrossingBar (D.sheetBimodule j) j.rev (vertexAt D j.rev) := by
  refine IsCrossingBar.of_inverse (isCrossing_line D j) (contraction_vertexAt D j.rev) ?_
    (line_comp_bar D j) (line_bar_comp D j)
  exact vertexAt_contraction D j

/-- The line label slides past the vertex of the sheet it is crossed onto. -/
theorem line_slide (j : Fin 2) :
    dblCross (vertexAt D j) (vertexAt D j) ≫ vertexAt D j.rev ▷ D.T =
      D.T ◁ vertexAt D j.rev ≫
        dblCross (vertexAt D j) (crossLeftwards (decide (j.rev = 0)) D.T D.T).hom := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa [crossLeftwards, vertexAt] using vertex_slide_third D
  · refine slide_of_slideBar (isCrossing_line D 1) ?_
    simpa [crossLeftwards, vertexAt] using vertex_slide_fst D

/-- The dual of the line label is crossed by the transpose of the vertex back. -/
theorem isCrossing_dualLine (j : Fin 2) :
    D.IsCrossing (dualBimodule D (D.sheetBimodule j)) j.rev
      (transpose D.T (D.Tᘁ : C) (vertexAt D j.rev)) :=
  isCrossing_transpose (isCrossingBar_line D j)

/-- The dual of the line label crossed and crossed back. -/
theorem dualLine_comp_bar (j : Fin 2) :
    transpose D.T (D.Tᘁ : C) (vertexAt D j.rev) ≫
        dualStrandBar D (D.sheetBimodule j) (vertexAt D j) =
      contraction (dualBimodule D (D.sheetBimodule j)).actRight D.bimodule.actLeft :=
  transpose_comp_dualStrandBar (isCrossing_line D j) (isCrossingBar_line D j) (line_comp_bar D j)
    (line_bar_comp D j) (line_slide D j) (slideBar_of_slide (isCrossing_line D j) (line_slide D j))

/-- The dual of the line label crossed back and crossed. -/
theorem dualLine_bar_comp (j : Fin 2) :
    dualStrandBar D (D.sheetBimodule j) (vertexAt D j) ≫
        transpose D.T (D.Tᘁ : C) (vertexAt D j.rev) =
      contraction (D.actAt j.rev) (dualBimodule D (D.sheetBimodule j)).actLeft :=
  dualStrandBar_comp_transpose (isCrossing_line D j) (isCrossingBar_line D j) (line_comp_bar D j)
    (line_bar_comp D j) (line_slide D j) (slideBar_of_slide (isCrossing_line D j) (line_slide D j))

/-- The dual of the line label is crossed back linearly. -/
theorem isCrossingBar_dualLine (j : Fin 2) :
    D.IsCrossingBar (dualBimodule D (D.sheetBimodule j)) j.rev
      (dualStrandBar D (D.sheetBimodule j) (vertexAt D j)) :=
  isCrossingBar_dualStrandBar (isCrossing_line D j) (isCrossingBar_line D j) (line_comp_bar D j)
    (line_bar_comp D j) (line_slide D j) (slideBar_of_slide (isCrossing_line D j) (line_slide D j))

/-- The dual of the line label slides onto the first sheet. -/
theorem dualLine_slide_fst :
    dblCross (transpose D.T (D.Tᘁ : C) D.vertexBar) (β_ D.T (D.Tᘁ : C)).inv ≫
        D.vertex ▷ (D.Tᘁ : C) =
      (D.Tᘁ : C) ◁ D.vertex ≫
        dblCross (transpose D.T (D.Tᘁ : C) D.vertexBar) (transpose D.T (D.Tᘁ : C) D.vertexBar) := by
  have e := congrArg (transpose D.T (D.Tᘁ : C)) (vertex_slideBar_fst D)
  rw [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair, transpose_crossPair,
    transpose_braiding] at e
  exact e.symm

/-- The dual of the line label slides between the sheets. -/
theorem dualLine_slide_snd :
    dblCross (transpose D.T (D.Tᘁ : C) D.vertex) (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        (β_ D.T D.T).inv ▷ (D.Tᘁ : C) =
      (D.Tᘁ : C) ◁ D.vertex ≫
        dblCross (transpose D.T (D.Tᘁ : C) D.vertexBar) (transpose D.T (D.Tᘁ : C) D.vertex) := by
  have e := congrArg (transpose D.T (D.Tᘁ : C)) (vertex_slideBar_snd D)
  rw [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair, transpose_crossPair] at e
  exact e.symm

/-- The dual of the line label slides onto the second sheet. -/
theorem dualLine_slide_third :
    dblCross (transpose D.T (D.Tᘁ : C) D.vertex) (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        D.vertex ▷ (D.Tᘁ : C) =
      (D.Tᘁ : C) ◁ D.vertex ≫
        dblCross (transpose D.T (D.Tᘁ : C) D.vertex) (β_ (D.Tᘁ : C) D.T).hom := by
  have e := congrArg (transpose D.T (D.Tᘁ : C)) (vertex_slideBar_third D)
  rw [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair, transpose_crossPair,
    transpose_braiding_inv] at e
  exact e.symm

end FieldTheoryResults.Orbifold

end
