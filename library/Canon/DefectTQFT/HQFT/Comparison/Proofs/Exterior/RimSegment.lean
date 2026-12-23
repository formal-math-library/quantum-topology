/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.TurnedPoints

/-!
# The rectangle of a coupon cut by the standard segment

The moved triangles of the standard segment cover the rectangle of a coupon less the holes and
meet there as they meet on the page.  The edge of the segment goes onto the edge of the rectangle,
and the side of a slit onto half of the circle about its slot, at the same offset for every slot.

## Main definitions

* `FieldTheoryResults.CutExterior.stdTri`: a triangle of the standard segment on the page.
* `FieldTheoryResults.CutExterior.slitCorner`, `slitOffset`: the corner opposite a side of a slit, and the
  offset of a point of that side from the slot.

## Main results

* `FieldTheoryResults.CutExterior.stdMoved_injective`: the triangles meet as on the page.
* `FieldTheoryResults.CutExterior.couponRamp_stdMoved_eq_zero_iff`: the edge.
* `FieldTheoryResults.CutExterior.exists_stdFace_eq`: the cover.
* `FieldTheoryResults.CutExterior.coe_stdFace_slit`, `exists_slitOffset_eq`: the circles about the slots.
-/

open Set Complex
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (weight slitDir straighten flatten chord)
open FieldTheoryResults.PinchCollar (Segment radialPush)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {r : ℕ} (hr : 0 < r)

/-- A triangle of the standard segment on the page, not moved. -/
abbrev stdTri (i : segmentTriangles r 0 r) : C(stdSimplex ℝ (Fin 3), page r) :=
  (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0 (i : Fin (4 * (r + 1)))

/-- **The moved triangles meet as on the page.** -/
theorem stdMoved_injective {i i' : segmentTriangles r 0 r} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (stdMoved hr i q : ℂ) = stdMoved hr i' q') :
    stdTri i q = stdTri i' q' := by
  set s := wholeSegment hr
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have e := congrArg s.coord (Subtype.ext h : stdMoved hr i q = stdMoved hr i' q')
  have e' := (s.coord_movedPoint _).symm.trans (e.trans (s.coord_movedPoint _))
  exact s.coord_injective (PinchCollar.radialPush_injective s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) h₀ h₁ ((s.gauge_le_one_iff_exists [] _).2 ⟨i, i.2, q, rfl⟩)
    ((s.gauge_le_one_iff_exists [] _).2 ⟨i', i'.2, q', rfl⟩) ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩ e' (by simp)).1

/-- In the rectangle of the coupon the straight place is the place. -/
theorem straighten_rect {v : ℂ} (hv : (wholeSegment hr).rect v ≤ 1) :
    straighten r ((wholeSegment hr).centre + v) = (wholeSegment hr).centre + v := by
  set s := wholeSegment hr
  have := s.one_le_size
  obtain ⟨a, a'⟩ := max_le_iff.1 hv
  rw [div_le_one (by linarith)] at a
  rw [div_le_one (by norm_num)] at a'
  exact Model.straighten_of_rect r (s.rectSize_le (by linarith) (by linarith))

/-- The rectangle of the coupon by the size about its middle. -/
theorem rect_sub_centre_le_one_iff (z : ℂ) :
    (wholeSegment hr).rect (z - (wholeSegment hr).centre) ≤ 1 ↔
      z.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |z.im| ≤ 1 / 8 := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  show max (|_| / ((r : ℝ) / 2 - 1 / 8)) (|_| / (1 / 8)) ≤ 1 ↔ _
  rw [max_le_iff, div_le_one (by linarith), div_le_one (by norm_num)]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, wholeSegment_centre, abs_le, mem_Icc]
  refine and_congr ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by
    linarith⟩⟩ Iff.rfl

/-- Its edge is where the ramp vanishes. -/
theorem couponRamp_eq_zero_iff {z : ℂ}
    (hz : (wholeSegment hr).rect (z - (wholeSegment hr).centre) ≤ 1) :
    couponRamp r z = 0 ↔ (wholeSegment hr).rect (z - (wholeSegment hr).centre) = 1 := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  set a : ℝ := z.re - ((r : ℝ) - 1) / 2
  have hrect : (wholeSegment hr).rect (z - (wholeSegment hr).centre) =
      max (|a| / ((r : ℝ) / 2 - 1 / 8)) (|z.im| / (1 / 8)) := by
    simp [Segment.rect, wholeSegment_centre hr, a, show (wholeSegment hr).size = r from rfl]
  have hmin : min (min (z.re + 3 / 8) ((r : ℝ) - 5 / 8 - z.re)) (min (1 / 8 - z.im) (1 / 8 + z.im))
      = min ((r : ℝ) / 2 - 1 / 8 - |a|) (1 / 8 - |z.im|) := by
    congr 1
    · rcases le_total 0 a with h | h
      · rw [abs_of_nonneg h, min_eq_right (by simp only [a] at h ⊢; linarith)]
        simp only [a]
        ring
      · rw [abs_of_nonpos h, min_eq_left (by simp only [a] at h ⊢; linarith)]
        simp only [a]
        ring
    · rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h, min_eq_left (by linarith)]
      · rw [abs_of_nonpos h, min_eq_right (by linarith)]
        ring
  rw [hrect, max_le_iff, div_le_one (by linarith), div_le_one (by norm_num)] at hz
  rw [hrect, couponRamp, hmin, le_antisymm_iff (a := max _ _) (b := (0 : ℝ))]
  simp only [le_max_left, and_true, max_le_iff, le_refl, true_and, min_le_iff,
    show ¬(1 : ℝ) ≤ 0 by norm_num, false_or]
  rw [mul_nonpos_iff_pos_imp_nonpos]
  constructor
  · rintro ⟨h, -⟩
    have h' := h (by norm_num)
    refine le_antisymm (max_le ((div_le_one (by linarith)).2 hz.1)
      ((div_le_one (by norm_num)).2 hz.2)) ?_
    rcases min_le_iff.1 h' with h'' | h''
    · exact le_max_of_le_left ((one_le_div (by linarith)).2 (by linarith))
    · exact le_max_of_le_right ((one_le_div (by norm_num)).2 (by linarith))
  · intro h
    refine ⟨fun _ => ?_, fun _ => by norm_num⟩
    rcases max_choice (|a| / ((r : ℝ) / 2 - 1 / 8)) (|z.im| / (1 / 8)) with e | e <;> rw [e] at h
    · rw [div_eq_one_iff_eq (by linarith)] at h
      exact min_le_of_left_le (by linarith)
    · rw [div_eq_one_iff_eq (by norm_num)] at h
      exact min_le_of_right_le (by linarith)

/-- **The edge of the segment goes onto the edge of the rectangle.** -/
theorem couponRamp_stdMoved_eq_zero_iff (i : segmentTriangles r 0 r)
    (q : stdSimplex ℝ (Fin 3)) : couponRamp r (stdMoved hr i q : ℂ) = 0 ↔
      (wholeSegment hr).gauge
        ((wholeSegment hr).coord (stdTri i q)) = 1 := by
  set s := wholeSegment hr
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hone := PinchCollar.size_radialPush_one s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) h₀ h₁ ((s.gauge_le_one_iff_exists [] _).2 ⟨i, i.2, q, rfl⟩)
  have e : (stdMoved hr i q : ℂ) - s.centre =
      radialPush s.core s.rect s.gauge 1 (s.coord (stdTri i q)) := by
    show straighten r (_ + _) - _ = _
    rw [straighten_rect hr hone.1, add_sub_cancel_left]
  rw [couponRamp_eq_zero_iff hr (e ▸ hone.1), e, hone.2]

/-- **The moved triangles cover the rectangle less the holes.** -/
theorem exists_stdFace_eq {z : ℂ} (hz : z ∈ couponPage r) :
    ∃ i q, (stdFace hr i q : ℂ) = z := by
  set s := wholeSegment hr
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hle : s.rect (z - s.centre) ≤ 1 := (rect_sub_centre_le_one_iff hr z).2 ⟨hz.1, hz.2.1⟩
  have hg : s.gauge (z - s.centre) ≤ 1 := by
    rcases eq_or_ne (z - s.centre : ℂ) 0 with h | h
    · rw [h, s.isSize_gauge.map_zero]
      exact zero_le_one
    · exact (s.gauge_lt_rect h).le.trans hle
  obtain ⟨t, ht, v, hv, hpush, hw⟩ := PinchCollar.exists_radialPush_eq s.isSize_rect
    s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ hg le_rfl
    (sub_nonneg.2 ((PinchCollar.radialLevel_le_one_iff s.isSize_rect s.isSize_gauge
      (fun _ => s.gauge_lt_rect) h₀ h₁ _).1.2 hg))
  obtain rfl : t = 1 := by
    rcases mul_eq_zero.1 hw with h | h
    · linarith
    · by_contra hne
      have hlev : PinchCollar.radialLevel s.core s.rect s.gauge v = 1 := by linarith
      have huv := ((PinchCollar.radialLevel_le_one_iff s.isSize_rect s.isSize_gauge
        (fun _ => s.gauge_lt_rect) h₀ h₁ v).2).1 hlev
      have hv0 : v ≠ 0 := fun e => by rw [e, s.isSize_gauge.map_zero] at huv; exact zero_ne_one huv
      have hrv : 1 < s.rect v := huv ▸ s.gauge_lt_rect hv0
      have hsize := PinchCollar.size_radialPush s.isSize_rect s.isSize_gauge
        (fun _ => s.gauge_lt_rect) h₀ h₁ (h₁.trans hrv).le ht
      rw [hpush, hlev] at hsize
      nlinarith [mul_pos (sub_pos.2 (lt_of_le_of_ne ht.2 hne)) (sub_pos.2 hrv)]
  have hy : straighten r ((s.centre : ℂ) + v) ∈ page r := by
    refine ⟨(Model.norm_straighten_add_nine_le_iff r _).1.2 (s.hexSize_le_one.1 hv),
      fun k => not_lt.1 fun hk => ?_⟩
    have hfix : straighten r (straighten r ((s.centre : ℂ) + v)) =
        straighten r ((s.centre : ℂ) + v) :=
      Model.straighten_of_near (c := slots r) isCentres_slots (k := k) (by
        show ‖_ - ((k : ℕ) : ℂ)‖ ≤ _
        linarith)
    rw [Model.straighten_injective r hfix] at hk
    have hcore := s.rect_le_core (k := k) (z := (s.centre : ℂ) + v) (Nat.zero_le _)
      (by simp [s, wholeSegment]) (hk.le.trans (by norm_num))
    rw [add_sub_cancel_left] at hcore
    rw [PinchCollar.radialPush_of_le h₀ hcore] at hpush
    rw [hpush, add_sub_cancel] at hk
    exact hk.not_ge (hz.2.2 k)
  have hcoord : s.coord ⟨_, hy⟩ = v := by
    rw [Segment.coord, Model.flatten_straighten, add_sub_cancel_left]
  obtain ⟨i, hi, q, hq⟩ := (s.gauge_le_one_iff_exists [] ⟨_, hy⟩).1 (hcoord.symm ▸ hv)
  refine ⟨⟨i, hi⟩, q, ?_⟩
  show straighten r (_ + radialPush _ _ _ 1 (s.coord (stdTri ⟨i, hi⟩ q))) = z
  rw [hq, hcoord, hpush, straighten_rect hr hle, add_sub_cancel]

/-- The corner opposite a side of a slit in its triangle: `false` below, `true` above. -/
def slitCorner (b : Bool) : Fin 3 :=
  bif b then 2 else 0

/-- The offset from the slot of a point of a side of a slit, from the weights of its two ends. -/
def slitOffset (b : Bool) (u : stdSimplex ℝ (Fin 2)) : ℂ :=
  slitDir * ⟨(u 1 - u 0) / 20, bif b then chord ((u 1 - u 0) / 20) else -chord ((u 1 - u 0) / 20)⟩

/-- It is on the circle. -/
theorem norm_slitOffset (b : Bool) (u : stdSimplex ℝ (Fin 2)) : ‖slitOffset b u‖ = 1 / 20 := by
  have hu : u 0 + u 1 = 1 := (Fin.sum_univ_two _).symm.trans u.2.2
  have hx : |(u 1 - u 0) / 20| ≤ 1 / 20 :=
    abs_le.2 ⟨by linarith [stdSimplex.zero_le u 1], by linarith [stdSimplex.zero_le u 0]⟩
  rw [slitOffset, norm_mul, Model.norm_slitDir, one_mul, Complex.norm_def, Complex.normSq_apply]
  have := Model.sq_chord hx
  rw [Real.sqrt_eq_iff_eq_sq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)]
  cases b <;> simp only [cond_true, cond_false] <;> nlinarith

/-- Every point of the circle is an offset. -/
theorem exists_slitOffset_eq {o : ℂ} (ho : ‖o‖ = 1 / 20) : ∃ b u, slitOffset b u = o := by
  set w := o / slitDir
  have hw : ‖w‖ = 1 / 20 := by rw [norm_div, ho, Model.norm_slitDir, div_one]
  have hre : |w.re| ≤ 1 / 20 := (Complex.abs_re_le_norm w).trans_eq hw
  obtain ⟨a, a'⟩ := abs_le.1 hre
  set u : stdSimplex ℝ (Fin 2) := ⟨![(1 - 20 * w.re) / 2, (1 + 20 * w.re) / 2],
    fun l => by fin_cases l <;> simp <;> linarith, by simp [Fin.sum_univ_two]; ring⟩
  have hx : (u 1 - u 0) / 20 = w.re := by
    show ((1 + 20 * w.re) / 2 - (1 - 20 * w.re) / 2) / 20 = w.re
    ring
  have hc : chord w.re = |w.im| := by
    have hsq : w.re * w.re + w.im * w.im = (1 / 20) ^ 2 := by
      rw [← hw, Complex.sq_norm, Complex.normSq_apply]
    rw [← Real.sqrt_sq_eq_abs, chord]
    congr 1
    linarith
  refine ⟨decide (0 ≤ w.im), u, ?_⟩
  rw [slitOffset, hx, hc]
  have : (bif decide (0 ≤ w.im) then |w.im| else -|w.im|) = w.im := by
    rcases le_or_gt 0 w.im with h | h
    · simp [h, abs_of_nonneg h]
    · simp [not_le.2 h, abs_of_neg h]
  rw [this, Complex.eta, mul_div_cancel₀ _ Model.slitDir_ne_zero]

/-- **A side of a slit goes onto half of the circle about its slot.** -/
theorem coe_stdFace_slit (k : Fin r) (b : Bool) (i : segmentTriangles r 0 r)
    (hi : (i : Fin (4 * (r + 1))) = number r (.inl (k, b))) (u : stdSimplex ℝ (Fin 2)) :
    (stdFace hr i (stdSimplex.map (slitCorner b).succAbove u) : ℂ) =
      (k : ℕ) + slitOffset b u := by
  set s := wholeSegment hr
  set q := stdSimplex.map (slitCorner b).succAbove u with hq
  have hx : (stdTri i q : ℂ) = (k : ℕ) + slitOffset b u := by
    rw [stdTri, hi, (turnedLayering_of_notGap _ fun g c e => by
      have := (number r).injective e
      cases c <;> simp at this).1]
    show ((bookSchedule _).tri 0 _ _ : ℂ) = _
    have hu : u 0 + u 1 = 1 := (Fin.sum_univ_two _).symm.trans u.2.2
    have ea := stdSimplex.map_succAbove_apply (slitCorner b) u
    have e0 := stdSimplex.map_succAbove_apply_self (slitCorner b) u
    have hw := congrFun (weight_anticlockwise (n := r) (number r (.inl (k, b))) q)
    have hwL : weight (rowCorners r) (number r (.inl (k, b))) q (.leftEnd k) = u 0 ∧
        weight (rowCorners r) (number r (.inl (k, b))) q (.rightEnd k) = u 1 := by
      have e₀ := ea 0
      have e₁ := ea 1
      cases b <;> simp only [slitCorner, cond_true, cond_false] at e₀ e₁ e0 <;>
        simp [Model.weight, (rowCorners_slot k).1, (rowCorners_slot k).2, Fin.sum_univ_three,
          Fin.succAbove] at e₀ e₁ e0 ⊢ <;>
        exact ⟨e₀, e₁⟩
    rw [tri_zero_eq, Model.stage_apply, Model.stagePoint,
      (((bookSchedule _).isStage_start (Nat.zero_le _)).lift_of_slit (k := k) (by
        show weight _ _ _ _ + weight _ _ _ _ = 1
        simp only [List.take_zero]
        show weight (fun j => anticlockwise (rowTable r j)) _ _ _ +
          weight (fun j => anticlockwise (rowTable r j)) _ _ _ = 1
        rw [hw, hw, hwL.1, hwL.2, hu])).1,
      (bookSchedule _).depth_zero, turnInv_of_nonpos _ le_rfl]
    show Model.centres _ 0 k + slitDir * ⟨(weight (fun j => anticlockwise (rowTable r j)) _ _ _ -
      weight (fun j => anticlockwise (rowTable r j)) _ _ _) / 20,
      Model.opened (Model.side (fun j => anticlockwise (rowTable r j)) _ k) _⟩ = _
    rw [hw, hw, hwL.1, hwL.2]
    have hside : Model.side (fun j => anticlockwise (rowTable r j)) (number r (.inl (k, b))) k =
        b := by
      cases b <;> simp [Model.side, anticlockwise_rowTable, rowStage, row, Fin.exists_fin_succ]
    rw [hside, show Model.centres _ 0 k = ((k : ℕ) : ℂ) from Braid.strand_zero _ k, slitOffset]
    congr 3
    cases b <;> simp [Model.opened, Model.rise_zero, hw, hwL.1, hwL.2]
  have hn : ‖(stdTri i q : ℂ) - (k : ℕ)‖ ≤ 1 / 10 := by
    rw [hx, add_sub_cancel_left, norm_slitOffset]
    norm_num
  show straighten r (_ + radialPush _ _ _ 1 (s.coord (stdTri i q))) = _
  rw [s.coord_of_near hn, PinchCollar.radialPush_of_le s.core_mem.1
    (s.rect_le_core (Nat.zero_le _) (by simp [s, wholeSegment]) hn), add_sub_cancel, hx]
  exact Model.straighten_of_near (c := slots r) isCentres_slots (k := k) (by
    show ‖_ - ((k : ℕ) : ℂ)‖ ≤ _
    rw [← hx]
    exact hn)

end FieldTheoryResults.CutExterior

end
