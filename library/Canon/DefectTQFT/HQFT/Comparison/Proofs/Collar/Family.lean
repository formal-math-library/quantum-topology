/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Meets
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutBook

/-!
# The collars of the segments of a layout

Every coupon of a layout has its segment, the segments are apart, and the sum of their depths is
the depth of one squeeze.  In the book cut along the rectangles of the coupons every point outside
the book squeezed by this depth is on the collar of a segment.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.segment`: the segment of a coupon.
* `FieldTheoryResults.CutExterior.Layout.segmentDepth`: the depth of the squeeze about all segments.

## Main results

* `FieldTheoryResults.CutExterior.Layout.mem_rects_iff`: the rectangles by the sizes of the segments.
* `FieldTheoryResults.CutExterior.Layout.exists_collarMap_eq_of_notMem_range`: what is left is on a collar.
-/

open Set DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- The segment of a coupon. -/
def segment (c : Fin L.coupons) : PinchCollar.Segment n :=
  ⟨L.first c, L.size c, L.size_pos c, L.first_add_le c⟩

/-- A point of a closed segment is in no other segment. -/
theorem notMem_segmentOpen_of_ne {c c' : Fin L.coupons} (hne : c' ≠ c) {y : page n}
    (hy : (L.segment c).gauge ((L.segment c).coord y) ≤ 1) :
    y ∉ segmentOpen w (L.first c') (L.size c') := fun h =>
  (L.segment c').not_gauge_lt_of_apart (s' := L.segment c) (L.apart c' c hne) hy
    (((L.segment c').mem_segmentOpen_iff w y).1 h)

/-- **In a closed segment the rectangles are the rectangle of its coupon.** -/
theorem mem_rects_iff (c : Fin L.coupons) (y : page n)
    (hy : (L.segment c).gauge ((L.segment c).coord y) ≤ 1) :
    y ∈ L.rects ↔ (L.segment c).rect ((L.segment c).coord y) < 1 := by
  have h₁ : (1 : ℝ) ≤ L.size c := Nat.one_le_cast.2 (L.size_pos c)
  rw [PinchCollar.Segment.rect_coord_lt_one_iff]
  have key : (L.segment c).rect ((y : ℂ) - (L.segment c).centre) < 1 ↔ (y : ℂ) ∈ L.openRect c := by
    simp only [PinchCollar.Segment.rect, PinchCollar.Segment.centre, segment, max_lt_iff,
      div_lt_one (show (0 : ℝ) < (L.size c : ℝ) / 2 - 1 / 8 by linarith),
      div_lt_one (show (0 : ℝ) < 1 / 8 by norm_num), abs_lt, openRect, Complex.mem_reProdIm,
      mem_Ioo, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    constructor <;> rintro ⟨⟨a, b⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
  rw [key]
  refine ⟨fun ⟨c', hc⟩ => ?_, fun h => ⟨c, h⟩⟩
  rcases eq_or_ne c' c with rfl | hne
  · exact hc
  · exact absurd (mem_segmentOpen_of_rect w (L.first_add_le c') (Ioo_subset_Icc_self hc.1)
      (abs_le.2 ⟨(mem_Ioo.1 hc.2).1.le, (mem_Ioo.1 hc.2).2.le⟩))
      (L.notMem_segmentOpen_of_ne hne hy)

/-- **The depth of the squeeze about all segments.** -/
def segmentDepth : C(page n, ℝ) :=
  ∑ c, (L.segment c).depth

/-- In a closed segment it is the depth of that segment. -/
theorem segmentDepth_eq (c : Fin L.coupons) (p : page n)
    (hp : (L.segment c).gauge ((L.segment c).coord p) ≤ 1) :
    L.segmentDepth p = (L.segment c).depth p := by
  rw [segmentDepth, ContinuousMap.sum_apply]
  exact Finset.sum_eq_single c (fun c' _ hne => ((L.segment c').depth_eq_zero_iff w p).2
    (L.notMem_segmentOpen_of_ne hne hp)) fun h => absurd (Finset.mem_univ c) h

/-- **The depth vanishes exactly off the segments.** -/
theorem segmentDepth_eq_zero_iff (p : page n) : L.segmentDepth p = 0 ↔ p ∉ L.segments := by
  rw [segmentDepth, ContinuousMap.sum_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun c _ => ((L.segment c).depth_mem p).1]
  simp only [Finset.mem_univ, true_implies, segments, mem_iUnion, not_exists]
  exact forall_congr' fun c => (L.segment c).depth_eq_zero_iff w p

/-- A point of the segments is in a closed segment. -/
theorem exists_gauge_le_of_segmentDepth_ne {p : page n} (hp : L.segmentDepth p ≠ 0) :
    ∃ c, (L.segment c).gauge ((L.segment c).coord p) ≤ 1 := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 (not_not.1 (mt (L.segmentDepth_eq_zero_iff p).2 hp))
  exact ⟨c, (((L.segment c).mem_segmentOpen_iff w p).1 hc).le⟩

/-- **The depth is at most a quarter.** -/
theorem segmentDepth_mem (p : page n) : 0 ≤ L.segmentDepth p ∧ L.segmentDepth p ≤ 1 / 4 := by
  by_cases h : L.segmentDepth p = 0
  · rw [h]
    norm_num
  · obtain ⟨c, hc⟩ := L.exists_gauge_le_of_segmentDepth_ne h
    rw [L.segmentDepth_eq c p hc]
    exact (L.segment c).depth_mem p

/-- **Outside the squeezed book is on the collars.** -/
theorem exists_collarMap_eq_of_notMem_range (x : CutBook w L.rects)
    (hx : x ∉ range ((cutQuot w L.rects).comp (timeLift w L.segmentDepth))) :
    ∃ c p, (L.segment c).collarMap w (fun y hy => (L.mem_rects_iff c y hy).1) p = x := by
  obtain ⟨⟨q, t⟩, rfl⟩ := cutQuot_surjective w L.rects x
  set d := L.segmentDepth
  have hout : (t : ℝ) < d q ∨ 1 - d (pageMonodromy w q) < t := by
    by_contra! h
    obtain ⟨a, b⟩ := h
    have hpos : 0 < 1 - d q - d (pageMonodromy w q) := by
      linarith [(L.segmentDepth_mem q).2, (L.segmentDepth_mem (pageMonodromy w q)).2]
    refine hx ⟨(q, ⟨((t : ℝ) - d q) / (1 - d q - d (pageMonodromy w q)),
      div_nonneg (by linarith) hpos.le, div_le_one_of_le₀ (by linarith) hpos.le⟩),
      congrArg (cutQuot w L.rects) (Prod.ext rfl (Subtype.ext ?_))⟩
    rw [timeLift_snd w L.segmentDepth_mem]
    show d q + (1 - d q - d (pageMonodromy w q)) * (((t : ℝ) - d q) / _) = t
    rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
  rcases hout with h | h
  · obtain ⟨c, hc⟩ := L.exists_gauge_le_of_segmentDepth_ne (p := q) (by linarith [t.2.1])
    rw [L.segmentDepth_eq c q hc] at h
    obtain ⟨z, σ, hz, hw⟩ := (L.segment c).exists_movedPoint_eq hc t.2.1 h.le
    exact ⟨c, (L.segment c).collarPoint w ((L.segment c).sheet true z, σ),
      ((L.segment c).collarMap_collarPoint (L.mem_rects_iff c) true z σ).trans
        (congrArg (cutQuot w L.rects) (Prod.ext hz (Subtype.ext
          (((L.segment c).stepTime_coe (z, σ)).trans hw))))⟩
  · obtain ⟨c, hc⟩ := L.exists_gauge_le_of_segmentDepth_ne (p := pageMonodromy w q)
      (by linarith [t.2.2])
    rw [L.segmentDepth_eq c _ hc] at h
    obtain ⟨z, σ, hz, hw⟩ := (L.segment c).exists_movedPoint_eq hc (m := 1 - t)
      (by linarith [t.2.2]) (by linarith)
    refine ⟨c, (L.segment c).collarPoint w ((L.segment c).sheet false z, σ),
      ((L.segment c).collarMap_collarPoint (L.mem_rects_iff c) false z σ).trans
        (congrArg (cutQuot w L.rects) (Prod.ext ?_ (Subtype.ext ?_)))⟩
    · show (pageMonodromyHomeo w).symm ((L.segment c).movedPoint (z, σ)) = q
      rw [hz]
      exact (pageMonodromyHomeo w).symm_apply_apply q
    · show 1 - ((L.segment c).stepTime (z, σ) : ℝ) = t
      rw [PinchCollar.Segment.stepTime_coe]
      linarith

end FieldTheoryResults.CutExterior.Layout

end
