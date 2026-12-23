/-
The strands of a row past which a loop is widened.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.LineStrand
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates

/-!
# The strands beside a region

The strands of a row are lines, dual lines and objects that a line passes.  For each of them the
bent crossings undo each other with a weight, so a loop is widened past it.

## Main results

* `FieldTheoryResults.Orbifold.line_bend`, `dualLine_bend_fst`, `dualLine_bend_snd`: lines.
* `FieldTheoryResults.Orbifold.over_bend`, `under_bend`: objects that pass.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] linePairing

/-- A loop is widened past a line. -/
theorem line_bend (j : Fin 2) :
    D.bendCrossing (vertexAt D j) ≫
        reversedWeight D (D.sheetBimodule j) ▷ (D.Tᘁ : C) ≫
          D.bendCrossingBar (vertexAt D j.rev) =
      contraction (dualActLeft D.bimodule.actLeft) (D.sheetBimodule j).actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D (D.sheetBimodule j) :=
  bend_bendBar (isCrossing_line D j) (isCrossingBar_line D j) (line_comp_bar D j)
    (line_bar_comp D j) (line_slide D j) (slideBar_of_slide (isCrossing_line D j) (line_slide D j))

/-- A loop over the first sheet is widened past a dual line. -/
theorem dualLine_bend_fst :
    D.bendCrossing (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        reversedWeight D (dualBimodule D (D.sheetBimodule 1)) ▷ (D.Tᘁ : C) ≫
          D.bendCrossingBar (dualStrandBar D (D.sheetBimodule 1) D.vertex) =
      contraction (dualActLeft D.bimodule.actLeft)
          (dualBimodule D (D.sheetBimodule 1)).actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D (dualBimodule D (D.sheetBimodule 1)) := by
  have s : dblCross (transpose D.T (D.Tᘁ : C) D.vertexBar)
        (crossLeftwards (decide ((0 : Fin 2) = 0)) D.T (D.Tᘁ : C)).hom ≫
        vertexAt D (0 : Fin 2).rev ▷ (D.Tᘁ : C) =
      (D.Tᘁ : C) ◁ vertexAt D (0 : Fin 2).rev ≫
        dblCross (transpose D.T (D.Tᘁ : C) D.vertexBar)
          (transpose D.T (D.Tᘁ : C) D.vertexBar) := by
    simpa [crossLeftwards, vertexAt] using dualLine_slide_fst D
  exact bend_bendBar (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
    (dualLine_comp_bar D 1) (dualLine_bar_comp D 1)
    (slide_of_slideBar (isCrossing_dualLine D 1) s) s

/-- A loop over the second sheet is widened past a dual line. -/
theorem dualLine_bend_snd :
    D.bendCrossing (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        reversedWeight D (dualBimodule D (D.sheetBimodule 0)) ▷ (D.Tᘁ : C) ≫
          D.bendCrossingBar (dualStrandBar D (D.sheetBimodule 0) D.vertexBar) =
      contraction (dualActLeft D.bimodule.actLeft)
          (dualBimodule D (D.sheetBimodule 0)).actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D (dualBimodule D (D.sheetBimodule 0)) := by
  have s : dblCross (transpose D.T (D.Tᘁ : C) D.vertex) (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        vertexAt D 1 ▷ (D.Tᘁ : C) =
      (D.Tᘁ : C) ◁ vertexAt D 1 ≫ dblCross (transpose D.T (D.Tᘁ : C) D.vertex)
        (crossLeftwards (decide ((1 : Fin 2) = 0)) D.T (D.Tᘁ : C)).hom := by
    simpa [crossLeftwards, vertexAt] using dualLine_slide_third D
  exact bend_bendBar (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
    (dualLine_comp_bar D 0) (dualLine_bar_comp D 0) s
    (slideBar_of_slide (isCrossing_dualLine D 0) s)

/-- A loop is widened past an object in front of the line. -/
theorem over_bend {X : C} (g : X ⟶ X) :
    D.bendCrossing (β_ X D.T).hom ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (β_ X D.T).inv =
      (D.Tᘁ : C) ◁ g := by
  have e : D.bendCrossingBar (β_ X D.T).inv = (β_ X (D.Tᘁ : C)).hom := by
    rw [bendCrossingBar_eq_transposeBack,
      ← transpose_braiding (Q := X) (X := (D.Tᘁ : C)) (S := D.T), transposeBack_transpose]
  rw [bendCrossing_eq_transpose, transpose_braiding, e,
    BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]

/-- A loop is widened past an object behind the line. -/
theorem under_bend {X : C} (g : X ⟶ X) :
    D.bendCrossing (β_ D.T X).inv ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (β_ D.T X).hom =
      (D.Tᘁ : C) ◁ g := by
  have e : D.bendCrossingBar (β_ D.T X).hom = (β_ (D.Tᘁ : C) X).inv := by
    rw [bendCrossingBar_eq_transposeBack,
      ← transpose_braiding_inv (Q := X) (X := (D.Tᘁ : C)) (S := D.T), transposeBack_transpose]
  rw [bendCrossing_eq_transpose, transpose_braiding_inv, e,
    BraidedCategory.braiding_inv_naturality_left, Iso.hom_inv_id_assoc]

end FieldTheoryResults.Orbifold

end
