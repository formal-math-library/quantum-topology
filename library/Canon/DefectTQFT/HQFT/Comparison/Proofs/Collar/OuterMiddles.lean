/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles

/-!
# The middles of the triangles on the outer end of the collar of a segment

On the outer end the middle of a triangle or of one of its sides is a named middle of the collar,
or, on a half of a slit, where the collar has no thickness, the one on the inner end.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.outer_halfSide`, `outer_halfMiddle`: over a half of a gap.
* `FieldTheoryResults.PinchCollar.Segment.outer_slitSide`, `outer_slitMiddle`: at a slit.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.PinchCollar.Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

theorem coe_outer (y : s.DoublePoint) :
    ((s.doublePattern w).outer y).1 =
      (y, (s.doublePattern w).weight false y + (s.doublePattern w).weight true y) :=
  rfl

/-- **The sides of a half of a gap on the outer end**, by the opposite corner. -/
theorem outer_halfSide (h : s.Half) :
    (s.doublePattern w).outer (s.doubleTri w (s.halfCell h)
        (stdSimplex.map (Fin.succAbove 0) stdSimplex.barycenter)) =
        s.edgePoint w (.inr (.inl (h, true))) ∧
      (s.doublePattern w).outer (s.doubleTri w (s.halfCell h)
        (stdSimplex.map (Fin.succAbove 2) stdSimplex.barycenter)) =
        s.edgePoint w (.inr (.inl (h, false))) ∧
      (s.doublePattern w).outer (s.doubleTri w (s.halfCell h)
        (stdSimplex.map (Fin.succAbove 1) stdSimplex.barycenter)) =
        s.edgePoint w (.inr (.inr (s.gapSideOf h, true))) := by
  obtain ⟨j, b, e⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;>
    simp only [coe_outer, edgePoint, edgeCentre, cell_halfCorner, edgeMiddle,
      stdSimplex.map_comp_apply, cond_true, cond_false]
  all_goals refine Prod.ext ?_ ?_
  · exact s.doubleTri_congr w _ (by decide)
  · simp [weight_doubleTri, cellCorner, halfCell, FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
      barycenter_coe]
  · exact s.doubleTri_congr w _ (by decide)
  · simp [weight_doubleTri, cellCorner, halfCell, FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
      barycenter_coe, Fin.succAbove]
  · exact s.doubleTri_gapHalf w _ (by decide)
  · simp [weight_doubleTri, cellCorner, halfCell, FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
      barycenter_coe, Fin.succAbove]

/-- **The middle of a half of a gap on the outer end.** -/
theorem outer_halfMiddle (h : s.Half) :
    (s.doublePattern w).outer (s.doubleTri w (s.halfCell h) stdSimplex.barycenter) =
      s.facePoint w (.inr (.inl h)) := by
  obtain ⟨j, b, e⟩ := h
  refine Subtype.ext ?_
  conv_lhs => rw [← stdSimplex.map_id_apply (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))]
  simp only [coe_outer, facePoint, faceCentre, cell_halfCorner, faceMiddle,
    stdSimplex.map_comp_apply, cond_true]
  refine Prod.ext (s.doubleTri_congr w _ (by decide)) ?_
  simp [weight_doubleTri, cellCorner, halfCell, FieldTheoryResults.Orbifold.map_coord,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove]

/-- **The half of a slit on the outer end** is the one on the inner end. -/
theorem outer_slitSide (j : Fin s.size) (b e : Bool) :
    (s.doublePattern w).outer (s.doubleTri w ((j, .inl b), e)
        (stdSimplex.map (bif b then 2 else 0 : Fin 3).succAbove stdSimplex.barycenter)) =
      s.innerSide w ((j, .inl b), e) (bif b then 2 else 0) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  cases b <;> simp [coe_outer, coe_innerSide, weight_doubleTri, cellCorner,
    FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two, Fin.succAbove]

/-- **The middle of a triangle at a slit on the outer end.** -/
theorem outer_slitMiddle (j : Fin s.size) (b e : Bool) :
    (s.doublePattern w).outer (s.doubleTri w ((j, .inl b), e) stdSimplex.barycenter) =
      s.facePoint w (.inl ((j, .inl b), e)) := by
  refine Subtype.ext ?_
  conv_lhs => rw [← stdSimplex.map_id_apply (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))]
  cases b <;> simp only [coe_outer, facePoint, faceCentre, cell_slitCorner, faceMiddle,
    stdSimplex.map_comp_apply, cond_true, cond_false]
  all_goals refine Prod.ext (s.doubleTri_congr w _ (by decide)) ?_
  all_goals simp [weight_doubleTri, cellCorner, FieldTheoryResults.Orbifold.map_coord,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove]

end FieldTheoryResults.PinchCollar.Segment

end
