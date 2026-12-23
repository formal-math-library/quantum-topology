/-
The values of a sheet with a dent under a field theory.
-/
import Canon.Lemmas.CircleCore.Geometry.Dent.Parts
import Canon.Lemmas.CircleCore.Insertion.Dent
import Canon.Lemmas.CircleCore.States.PlanarFaces

/-!
# The values of a sheet with a dent

A field theory sends a sheet with a dent over the bounding circle, and all its parts, to cells.

## Main definitions

* `AdditionalLemmas.CircleCore.Dent.cells`
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore.Dent

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : PBordFrGamma 3 3 ⟶ R)

/-- **The values of the sheet with the dent and its parts.** -/
def cells : DentCells R where
  points := cellValue f arePlanar_points.cell
  row := cellValue f arePlanar_row.cell
  low := cellValue f arePlanar_low.cell
  total := cellValue f arePlanar_total.cell
  middle := cellValue f arePlanar_middle.cell
  edge := cellValue f arePlanar_edge.cell
  upper := cellValue f arePlanar_upper.cell
  arc := cellValue f arePlanar_arc.cell
  row_points := arePlanar_points.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := hasSides_circleHeight.eq_iff
      ((isMiddle_select (pick ![2]) (pick ![1])).abs_along hq.1) hq.2.1.le
    fin_cases j <;> simp [Fin.exists_fin_succ, h]
  low_row := arePlanar_low.face_congr arePlanar_row grid.select_eq_select
  total_low := arePlanar_low.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := dent_eq_iff (q := q) (hq.2.2.le.trans_eq (zero_add 1))
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  total_middle := arePlanar_total.face_congr arePlanar_middle grid.select_eq_select
  middle_row := arePlanar_row.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := dent_eq_iff (q := q) (hq.2.2.le.trans_eq (zero_add 1))
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  middle_edge := arePlanar_edge.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := hasSides_dent.eq_iff
      ((isMiddle_select (pick ![2]) (pick ![1])).abs_along hq.1) hq.2.1.le
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  middle_upper := arePlanar_middle.face_congr arePlanar_upper grid.select_eq_select
  edge_points := arePlanar_points.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := part_dent_eq_iff ((isMiddle_select (pick ![2]) (pick ![1])).abs_along hq.1)
      ⟨hq.2.1.le, hq.2.2.le.trans_eq (zero_add 1)⟩
    fin_cases j <;> simp [Fin.exists_fin_succ, h]
  edge_arc := arePlanar_edge.face_congr arePlanar_arc grid.select_eq_select
  upper_arc := arePlanar_arc.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := hasSides_dent.eq_iff ((isMiddle_select (pick ![1, 2]) (pick ![2])).abs_along hq.1)
      ((show (0 : ℝ) ≤ 16 by norm_num).trans hq.2.1.le)
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  arc_side := arePlanar_arc.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h : part (-1) dent q ≠ t := fun e => by
      have h₁ : 16 ≤ t := hq.2.1.le
      have h₂ := (abs_along_mem (j := 1) (Ioo_subset_Icc_self hq.1)).2.trans
        (by norm_num : (7 : ℝ) ≤ 8)
      obtain ⟨h₃, h₄⟩ := (hasSides_dent.part_eq_iff (by simp) (h₂.trans (by norm_num))
        (h₁.trans' (by norm_num))).1 e
      linarith [across_neg (h₁.trans_eq h₄.symm) h₂]
    fin_cases j <;> simp [Fin.exists_fin_succ, h]

end AdditionalLemmas.CircleCore.Dent

end
