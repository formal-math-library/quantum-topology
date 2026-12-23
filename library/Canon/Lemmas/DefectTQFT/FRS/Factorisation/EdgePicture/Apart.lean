/-
The curves of the edge and of its turned picture stay apart along segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Curves
import Mathlib.Analysis.Convex.Segment

/-!
# The edge and its turned picture: the curves

For two points of the six ribbons the difference in the picture of the edge and that in the turned
picture span a segment which misses the origin, and so do the two velocities at a point.  Hence
the curves stay regular and disjoint along the affine family between the two pictures.

## Main results

* `DefectTQFT.FRS.edgeTurn_apart`: two points of the ribbons stay apart.
* `DefectTQFT.FRS.edgeTurn_regular`: the ribbons stay regular.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-! ### Segments which miss the origin -/

/-- A segment in an open half plane misses the origin. -/
theorem zero_notMem_segment_of_pos {p q : ℝ × ℝ} (a b : ℝ) (hp : 0 < a * p.1 + b * p.2)
    (hq : 0 < a * q.1 + b * q.2) : (0 : ℝ × ℝ) ∉ segment ℝ p q := by
  rintro ⟨c, d, hc, hd, hcd, h⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  have e : c * (a * p.1 + b * p.2) + d * (a * q.1 + b * q.2) = 0 := by
    linear_combination a * h₁ + b * h₂
  rcases hc.eq_or_lt with e₀ | e₀
  · rw [← e₀, show d = 1 by linarith] at e
    linarith
  · linarith [mul_pos e₀ hp, mul_nonneg hd hq.le]

/-- A segment between vectors whose first coordinates agree in sign misses the origin, if their
second coordinates agree in sign where both the first vanish. -/
theorem zero_notMem_segment_of_mul_nonneg {p q : ℝ × ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 0 ≤ p.1 * q.1) (tie : p.1 = 0 → q.1 = 0 → 0 < p.2 * q.2) :
    (0 : ℝ × ℝ) ∉ segment ℝ p q := by
  rintro ⟨c, d, hc, hd, hcd, e⟩
  rcases hc.eq_or_lt with e₀ | hc
  · exact hq (by simpa [← e₀, show d = 1 by linarith] using e)
  rcases hd.eq_or_lt with e₀ | hd
  · exact hp (by simpa [← e₀, show c = 1 by linarith] using e)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  have e₁ : c * p.1 ^ 2 + d * (p.1 * q.1) = 0 := by linear_combination p.1 * h₁
  have hp₁ : p.1 = 0 := by
    by_contra hne
    nlinarith [mul_pos hc (show (0 : ℝ) < p.1 ^ 2 by positivity), mul_nonneg hd.le h]
  have hq₁ : q.1 = 0 := by
    rw [hp₁] at h₁
    simpa [hd.ne'] using h₁
  have e₂ : c * (p.2 * q.2) + d * q.2 ^ 2 = 0 := by linear_combination q.2 * h₂
  nlinarith [mul_pos hc (tie hp₁ hq₁), mul_nonneg hd.le (sq_nonneg q.2)]

/-- The negative segment misses the origin with the segment. -/
theorem zero_notMem_segment_sub {p p' q q' : ℝ × ℝ}
    (h : (0 : ℝ × ℝ) ∉ segment ℝ (p' - p) (q' - q)) :
    (0 : ℝ × ℝ) ∉ segment ℝ (p - p') (q - q') := by
  rintro ⟨c, d, hc, hd, hcd, e⟩
  exact h ⟨c, d, hc, hd, hcd, by rw [← neg_sub p p', ← neg_sub q q', smul_neg, smul_neg,
    ← neg_add, e, neg_zero]⟩

/-! ### Facts on the two pictures -/

variable {s t : ℝ}

/-- The point of a ribbon in the picture of the edge. -/
def edgeCurvePoint (r : Fin 6) (s : ℝ) : ℝ × ℝ :=
  (edgeAcross r s, edgeHeight r s)

/-- The point of a ribbon in the turned picture. -/
def turnedPoint (r : Fin 6) (s : ℝ) : ℝ × ℝ :=
  (turnedAcross r s, turnedHeight r s)

theorem edgeCurvePoint_ne {r r' : Fin 6} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : r = r' → s ≠ t) : edgeCurvePoint r' t - edgeCurvePoint r s ≠ 0 := fun e => by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (sub_eq_zero.1 e)
  obtain ⟨rfl, e'⟩ := edge_injective r' r ht hs e₁ e₂
  exact h rfl e'.symm

theorem turnedPoint_ne {r r' : Fin 6} (h : straightPoint r s ≠ straightPoint r' t) :
    turnedPoint r' t - turnedPoint r s ≠ 0 := fun e => by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (sub_eq_zero.1 e)
  exact h (eq_of_turn_eq e₁ e₂).symm

theorem turnedPoint_right {r : Fin 6} (hr : r = 0 ∨ r = 1 ∨ r = 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    turnedPoint r s = straightPoint r s :=
  turn_right hr (by linarith [hs.2])

theorem seven_lt_straightDepth (h : s < 1 / 3) : 7 < straightDepth s := by
  have := straightDepth_lt h
  norm_num [straightDepth] at this ⊢
  linarith

theorem straightDepth_le_seven (h : 1 / 3 ≤ s) : straightDepth s ≤ 7 := by
  have := straightDepth_le h
  norm_num [straightDepth] at this ⊢
  linarith

theorem four_sevenths_lt (h : straightDepth s ≤ 45 / 16) : 4 / 7 < s := by
  by_contra hs
  have := straightDepth_le (not_lt.1 hs)
  norm_num [straightDepth] at this h
  linarith

theorem three_sevenths_lt (h : straightDepth s < 13 / 4) : 3 / 7 < s := by
  by_contra hs
  have := straightDepth_le (not_lt.1 hs)
  norm_num [straightDepth] at this h
  linarith

theorem straightDepth_lt_of_four_sevenths (h : 4 / 7 < s) : straightDepth s < 13 / 4 := by
  have := straightDepth_lt h
  norm_num [straightDepth] at this ⊢
  linarith

theorem turnRise_straightDepth_lt (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (h : s < 1 / 3) :
    turnRise (straightDepth t) < turnRise (straightDepth s) := by
  have h1 := straightDepth_mem (s := t) ⟨by linarith, ht⟩
  have h7 := seven_lt_straightDepth h
  rcases le_or_gt 7 (straightDepth t) with h' | h'
  · exact turnRise_lt h' (straightDepth_lt hst)
  · linarith [turnRise_pos h7, turnRise_nonpos (v := straightDepth t) ⟨by linarith [h1.1], h'.le⟩]

theorem le_edgeHeight_three (hs : s ∈ Icc (0 : ℝ) 1) :
    80 / 7 ≤ edgeHeight 3 s ∧ (s ≤ 1 / 3 → 176 / 9 ≤ edgeHeight 3 s) ∧
      (3 / 7 ≤ s → edgeHeight 3 s ≤ 16 ∧ (3 / 7 < s → s < 1 → edgeHeight 3 s < 16)) := by
  simp only [edgeHeight, quadHeight]
  refine ⟨by nlinarith [sq_nonneg (7 * s - 5)], fun h => by nlinarith [hs.1], fun h => ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 7 * s - 3 by linarith) (sub_nonneg.2 hs.2)]
  · intro h h'
    nlinarith [mul_pos (show (0 : ℝ) < 7 * s - 3 by linarith) (sub_pos.2 h')]

theorem edgeAcross_three_eq (h : s ≤ 4 / 7) : edgeAcross 3 s = 10 := by
  simp only [edgeAcross, smoothStep_of_le (b := 5 / 7 + 1 / 7) (by norm_num)
    (show s ≤ 5 / 7 - 1 / 7 by linarith)]
  norm_num

theorem edgeAcross_three_mem (s : ℝ) : edgeAcross 3 s ∈ Icc (10 : ℝ) 15 := by
  simp only [edgeAcross]
  have a := smoothStep_nonneg (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s
  have a' := smoothStep_le_one (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s
  exact ⟨by linarith, by linarith⟩

theorem edgeAcross_five_le (h : s ≤ 9 / 10) :
    edgeAcross 5 s = 15 + 5 * smoothStep (1 / 7) (3 / 7) s := by
  simp only [edgeAcross, smoothStep_of_le (a := 9 / 10) (b := 24 / 25) (by norm_num) h]
  ring

theorem edgeAcross_five_mem (s : ℝ) : edgeAcross 5 s ∈ Icc (5 : ℝ) 20 := by
  simp only [edgeAcross]
  have a := smoothStep_nonneg (1 / 7) (3 / 7) s
  have a' := smoothStep_le_one (1 / 7) (3 / 7) s
  have b := smoothStep_nonneg (9 / 10) (24 / 25) s
  have b' := smoothStep_le_one (9 / 10) (24 / 25) s
  exact ⟨by linarith, by linarith⟩

theorem le_edgeAcross_five (h : s ≤ 9 / 10) : 15 ≤ edgeAcross 5 s := by
  rw [edgeAcross_five_le h]
  linarith [smoothStep_nonneg (1 / 7) (3 / 7) s]

theorem edgeAcross_four_eq (h : s ≤ 5 / 8) : edgeAcross 4 s = 13 := by
  simp only [edgeAcross, smoothStep_of_le (a := 5 / 8) (b := 7 / 8) (by norm_num) h]
  norm_num

theorem le_edgeAcross_four (s : ℝ) : 13 ≤ edgeAcross 4 s := by
  simp only [edgeAcross]
  linarith [smoothStep_nonneg (5 / 8) (7 / 8) s]

/-- The bottom line turns to the right of the centre, no further than the radius of the turn. -/
theorem turnedAcross_five_mem (hs : s ∈ Icc (0 : ℝ) 1) :
    turnedAcross 5 s ∈ Icc (10 : ℝ) (143 / 8) := by
  have h := straightDepth_mem (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [(turn_five s).1]
  exact ⟨by linarith [turnSide_nonneg (v := straightDepth (1 - s)) (by linarith [h.1])],
    by linarith [turnSide_le_outer (v := straightDepth (1 - s)) (by linarith [h.1])]⟩

theorem turnedAcross_three_mem (hs : s ∈ Icc (0 : ℝ) 1) :
    turnedAcross 3 s ∈ Icc (17 / 8 : ℝ) 10 := by
  have h := straightDepth_mem hs
  rw [(turn_three s).1]
  exact ⟨by linarith [turnSide_le_outer (v := straightDepth s) (by linarith [h.1])],
    by linarith [turnSide_nonneg (v := straightDepth s) (by linarith [h.1])]⟩

theorem turnedAcross_four_mem (hs : s ∈ Icc (0 : ℝ) 1) :
    turnedAcross 4 s ∈ Icc (27 / 4 : ℝ) (39 / 2) := by
  rw [turnedAcross_four (by linarith [hs.1])]
  have h := turnRise_le (v := 1 + 17 / 2 * s) (by linarith [hs.1])
  have h' := turnRise_ge (v := 1 + 17 / 2 * s) (by linarith [hs.1])
  exact ⟨by linarith, by linarith [hs.2]⟩

/-! ### Two points of one ribbon -/

theorem apart_three (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 3 t - edgeCurvePoint 3 s)
      (turnedPoint 3 t - turnedPoint 3 s) := by
  rcases lt_or_ge s (1 / 3) with h | h
  · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_ <;>
      simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add]
    · simp only [edgeHeight, quadHeight]
      nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < 10 - 7 * (s + t) by linarith)]
    · rw [(turn_three s).2, (turn_three t).2]
      linarith [turnRise_straightDepth_lt hs hst ht h]
  have h1 := straightDepth_mem (s := t) ⟨by linarith, ht⟩
  have hd := straightDepth_lt hst
  have h7 := straightDepth_le_seven h
  refine zero_notMem_segment_of_mul_nonneg
    (edgeCurvePoint_ne ⟨hs, by linarith⟩ ⟨by linarith, ht⟩ fun _ => hst.ne)
    (turnedPoint_ne fun e => hd.ne' (by simpa [straightPoint] using e)) ?_ fun ep eq => ?_
  · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 ?_)
    · simp only [edgeCurvePoint, edgeAcross]
      linarith [monotone_smoothStep (a := 5 / 7 - 1 / 7) (b := 5 / 7 + 1 / 7)
        (by norm_num) hst.le]
    · simp only [turnedPoint]
      rw [(turn_three s).1, (turn_three t).1]
      linarith [turnSide_mono (by linarith [h1.1]) hd.le h7]
  simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, edgeAcross] at ep eq ⊢
  rw [(turn_three s).1, (turn_three t).1] at eq
  have hi : straightDepth s ≤ 45 / 16 := by
    by_contra hne
    linarith [turnSide_lt (v := straightDepth t) (by linarith [h1.1]) hd ⟨not_le.1 hne, h7⟩]
  have h47 := four_sevenths_lt hi
  have h57 : 5 / 7 ≤ s := by
    by_contra hne
    linarith [smoothStep_lt (a := 5 / 7 - 1 / 7) (b := 5 / 7 + 1 / 7) (c := min t (5 / 7))
      (s := s) (t := t) (by norm_num)
      ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
      (lt_min hst (not_le.1 hne)) (min_le_left _ _)]
  refine mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)
  · simp only [edgeHeight, quadHeight]
    nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < 7 * (s + t) - 10 by linarith)]
  · rw [(turn_three s).2, (turn_three t).2, (turn_inner ⟨by linarith [h1.1], hi⟩).2,
      (turn_inner ⟨by linarith [h1.1], hd.le.trans hi⟩).2]
    linarith

theorem apart_five (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 5 t - edgeCurvePoint 5 s)
      (turnedPoint 5 t - turnedPoint 5 s) := by
  have hst' : 1 - t < 1 - s := by linarith
  rcases lt_or_ge (2 / 3) t with h | h
  · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_ <;>
      simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add]
    · simp only [edgeHeight, quadHeight]
      nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < 7 * (s + t) - 4 by linarith)]
    · rw [(turn_five s).2, (turn_five t).2]
      linarith [turnRise_straightDepth_lt (sub_nonneg.2 ht) hst' (by linarith) (by linarith)]
  have h1 := straightDepth_mem (s := 1 - s) ⟨by linarith, by linarith⟩
  have hd := straightDepth_lt hst'
  have h7 := straightDepth_le_seven (s := 1 - t) (by linarith)
  refine zero_notMem_segment_of_mul_nonneg
    (edgeCurvePoint_ne ⟨hs, by linarith⟩ ⟨by linarith, ht⟩ fun _ => hst.ne)
    (turnedPoint_ne fun e => hd.ne (by simpa [straightPoint] using e)) ?_ fun ep eq => ?_
  · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 ?_)
    · simp only [edgeCurvePoint]
      rw [edgeAcross_five_le (by linarith), edgeAcross_five_le (by linarith)]
      linarith [monotone_smoothStep (a := (1 / 7 : ℝ)) (b := 3 / 7) (by norm_num) hst.le]
    · simp only [turnedPoint]
      rw [(turn_five s).1, (turn_five t).1]
      linarith [turnSide_mono (by linarith [h1.1]) hd.le h7]
  simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub] at ep eq ⊢
  rw [edgeAcross_five_le (by linarith), edgeAcross_five_le (by linarith)] at ep
  rw [(turn_five s).1, (turn_five t).1] at eq
  have hi : straightDepth (1 - t) ≤ 45 / 16 := by
    by_contra hne
    linarith [turnSide_lt (v := straightDepth (1 - s)) (by linarith [h1.1]) hd ⟨not_le.1 hne, h7⟩]
  have h37 := four_sevenths_lt hi
  have h27 : t ≤ 2 / 7 := by
    by_contra hne
    have hc : s < (max s (2 / 7) + t) / 2 := by
      linarith [le_max_left s (2 / 7), not_le.1 hne]
    have hc' : (max s (2 / 7) + t) / 2 ≤ t := by
      linarith [max_le hst.le (not_le.1 hne).le]
    linarith [smoothStep_lt (a := (1 / 7 : ℝ)) (b := 3 / 7) (c := (max s (2 / 7) + t) / 2)
      (s := s) (t := t) (by norm_num)
      ⟨by linarith [le_max_right s (2 / 7), not_le.1 hne], by linarith⟩ hc hc']
  refine mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)
  · simp only [edgeHeight, quadHeight]
    nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < 4 - 7 * (s + t) by linarith)]
  · rw [(turn_five s).2, (turn_five t).2, (turn_inner ⟨by linarith [h1.1], hd.le.trans hi⟩).2,
      (turn_inner ⟨by linarith [h1.1], hi⟩).2]
    linarith

theorem apart_four (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 4 t - edgeCurvePoint 4 s)
      (turnedPoint 4 t - turnedPoint 4 s) := by
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + 17 / 2 * s := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + 17 / 2 * t := ⟨_, rfl⟩
  have hvw : v < w := by linarith
  have h13 : edgeAcross 4 s ≤ edgeAcross 4 t := by
    simp only [edgeAcross]
    linarith [monotone_smoothStep (a := (5 / 8 : ℝ)) (b := 7 / 8) (by norm_num) hst.le]
  have hne :=
    edgeCurvePoint_ne (r := 4) (r' := 4) ⟨hs, by linarith⟩ ⟨by linarith, ht⟩ fun _ => hst.ne
  have hne' : turnedPoint 4 t - turnedPoint 4 s ≠ 0 :=
    turnedPoint_ne fun e => by simp [straightPoint] at e; linarith
  refine zero_notMem_segment_of_mul_nonneg hne hne' ?_ fun _ eq => ?_
  · simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub]
    rw [turnedAcross_four (by linarith), turnedAcross_four (by linarith), ← hv, ← hw]
    rcases le_or_gt t (5 / 8) with h | h
    · rw [edgeAcross_four_eq h, edgeAcross_four_eq (by linarith)]
      simp
    refine mul_nonneg (sub_nonneg.2 h13) ?_
    rcases le_or_gt w 7 with h7 | h7
    · rw [(turn_middle ⟨by linarith, h7⟩).2]
      linarith [turnRise_nonpos (v := v) ⟨by linarith, by linarith⟩]
    rcases le_or_gt 7 v with h' | h'
    · linarith [turnRise_lt h' hvw]
    · linarith [turnRise_nonpos (v := v) ⟨by linarith, h'.le⟩, turnRise_pos h7]
  simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub] at eq ⊢
  rw [turnedAcross_four (by linarith), turnedAcross_four (by linarith), ← hv, ← hw] at eq
  have h7 : w ≤ 7 := by
    by_contra h7
    rcases le_or_gt 7 v with h' | h'
    · linarith [turnRise_lt h' hvw]
    · linarith [turnRise_nonpos (v := v) ⟨by linarith, h'.le⟩, turnRise_pos (not_le.1 h7)]
  refine mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)
  · simp only [edgeHeight, quadHeight]
    linarith
  rcases le_or_gt w (45 / 16) with hw' | hw'
  · rw [(turn_inner ⟨by linarith, hw'⟩).2, (turn_inner ⟨by linarith, hvw.le.trans hw'⟩).2] at eq
    linarith
  rw [turnedHeight_four_middle (s := t) (by rw [← hw]; constructor <;> linarith), ← hw]
  rcases le_or_gt v (45 / 16) with hv' | hv'
  · rw [turnedHeight_four_inner (by rw [← hv]; exact ⟨by linarith, hv'⟩), ← hv]
    rw [(turn_inner ⟨by linarith, hv'⟩).2] at eq
    have hsq := turnSide_sq_add_turnRise_sq w
    have hpos := turnSide_pos (v := w) ⟨hw', by linarith⟩
    rw [show turnRise w = -v by linarith] at hsq
    rcases le_or_gt v (41 / 16) with hv'' | hv''
    · have := (edgeTurnDip_mem (10 + v)).2
      nlinarith
    · rw [edgeTurnDip_eq_zero (.inr (by linarith))]
      linarith
  · rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv]
    linarith [turnSide_lt (v := v) (by linarith) hvw ⟨hw', h7⟩]

theorem apart_two (hst : s < t) (hs : 0 ≤ s) (ht : t ≤ 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 2 t - edgeCurvePoint 2 s)
      (turnedPoint 2 t - turnedPoint 2 s) := by
  rw [turnedPoint_right (by simp) ⟨hs, by linarith⟩,
    turnedPoint_right (by simp) ⟨by linarith, ht⟩]
  refine zero_notMem_segment_of_mul_nonneg
    (edgeCurvePoint_ne ⟨hs, by linarith⟩ ⟨by linarith, ht⟩ fun _ => hst.ne) ?_ ?_ fun _ eq => ?_
  · exact fun e => by
      have := (Prod.ext_iff.1 e).1
      simp [straightPoint] at this
      linarith
  · simp only [edgeCurvePoint, straightPoint, Prod.fst_sub, edgeAcross]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith [monotone_smoothStep (a := (3 / 4 : ℝ)) (b := 11 / 12) (by norm_num) hst.le])
      (by linarith)
  · simp [straightPoint] at eq
    linarith

/-! ### Points of two ribbons -/

theorem apart_line {r r' : Fin 6} (hr : r = 0 ∨ r = 1) (hr' : 2 ≤ r') (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r' t - edgeCurvePoint r s)
      (turnedPoint r' t - turnedPoint r s) := by
  refine zero_notMem_segment_of_pos (-1) 0 ?_ ?_ <;>
    simp only [Prod.fst_sub, zero_mul, add_zero]
  · have e : (edgeCurvePoint r s).1 = 30 := by rcases hr with rfl | rfl <;> rfl
    rw [e]
    fin_cases r' <;> simp only [edgeCurvePoint, Fin.reduceFinMk] at hr' ⊢
    · exact absurd hr' (by decide)
    · exact absurd hr' (by decide)
    · linarith [(edge_right_bounds ht).2.1.2]
    · linarith [(edgeAcross_three_mem t).2]
    · linarith [(edge_left_bounds ht).2.1.2]
    · linarith [(edgeAcross_five_mem t).2]
  · have e : (turnedPoint r s).1 = 30 := by
      rw [turnedPoint_right (by tauto) hs]
      rcases hr with rfl | rfl <;> rfl
    rw [e]
    fin_cases r' <;> simp only [turnedPoint, Fin.reduceFinMk] at hr' ⊢
    · exact absurd hr' (by decide)
    · exact absurd hr' (by decide)
    · rw [show turnedAcross 2 t = 28 - 15 / 2 * t from
        congrArg Prod.fst (turnedPoint_right (r := 2) (by simp) ht)]
      linarith [ht.1]
    · linarith [(turnedAcross_three_mem ht).2]
    · linarith [(turnedAcross_four_mem ht).2]
    · linarith [(turnedAcross_five_mem ht).2]

theorem apart_two_left {r' : Fin 6} (hr' : 3 ≤ r') (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r' t - edgeCurvePoint 2 s)
      (turnedPoint r' t - turnedPoint 2 s) := by
  refine zero_notMem_segment_of_pos (-1) 0 ?_ ?_ <;>
    simp only [Prod.fst_sub, zero_mul, add_zero]
  · have h := (edge_right_bounds hs).2.1.1
    fin_cases r' <;> simp only [edgeCurvePoint, Fin.reduceFinMk] at hr' ⊢
    all_goals first
      | exact absurd hr' (by decide)
      | linarith [(edgeAcross_three_mem t).2]
      | linarith [(edge_left_bounds ht).2.1.2]
      | linarith [(edgeAcross_five_mem t).2]
  · rw [turnedPoint_right (r := 2) (by simp) hs]
    simp only [straightPoint]
    fin_cases r' <;> simp only [turnedPoint, Fin.reduceFinMk] at hr' ⊢
    all_goals first
      | exact absurd hr' (by decide)
      | linarith [(turnedAcross_three_mem ht).2, hs.2]
      | linarith [(turnedAcross_four_mem ht).2, hs.2]
      | linarith [(turnedAcross_five_mem ht).2, hs.2]

theorem apart_three_four (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 4 t - edgeCurvePoint 3 s)
      (turnedPoint 4 t - turnedPoint 3 s) := by
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + 17 / 2 * t := ⟨_, rfl⟩
  obtain ⟨hd1, -⟩ := straightDepth_mem hs
  obtain ⟨-, he, he'⟩ := le_edgeHeight_three hs
  have hE : edgeHeight 4 t = 18 + 16 * t := by simp [edgeHeight, quadHeight]
  have hx := turnedAcross_four (s := t) (by linarith [ht.1])
  rw [← hv] at hx
  rcases lt_or_ge s (1 / 3) with h | h
  · have h7 := seven_lt_straightDepth h
    have hsum := le_turnSide_add_turnRise h7
    have hA := turnSide_nonneg (v := straightDepth s) (by linarith)
    have h10 := edgeAcross_three_eq (s := s) (by linarith)
    rcases le_or_gt t (9 / 34) with hc | hc
    · refine zero_notMem_segment_of_pos 1 (-1) ?_ ?_ <;>
        simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub]
      · rw [h10, edgeAcross_four_eq (by linarith), hE]
        linarith [he h.le]
      · rw [(turn_three s).1, (turn_three s).2, hx]
        rcases le_or_gt v (45 / 16) with hi | hi
        · rw [turnedHeight_four_inner (by rw [← hv]; exact ⟨by linarith [ht.1], hi⟩), ← hv,
            (turn_inner ⟨by linarith [ht.1], hi⟩).2]
          linarith [(edgeTurnDip_mem (10 + v)).2]
        · rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv]
          linarith [turnSide_le (v := v) (by linarith), neg_le_turnRise (v := v) (by linarith)]
    rcases le_or_gt t (12 / 17) with hc' | hc'
    · refine zero_notMem_segment_of_pos 4 (-1) ?_ ?_ <;>
        simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub]
      · rw [h10, hE]
        linarith [he h.le, le_edgeAcross_four t]
      · obtain ⟨a, b⟩ := turn_middle (v := v) ⟨by linarith, by linarith⟩
        rw [(turn_three s).1, (turn_three s).2, hx, b,
          turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv, a]
        linarith
    · refine zero_notMem_segment_of_pos 1 0 ?_ ?_ <;>
        simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, zero_mul, add_zero, one_mul]
      · linarith [le_edgeAcross_four t]
      · rw [hx]
        linarith [turnRise_pos (v := v) (by linarith), (turnedAcross_three_mem hs).2]
  have h7 := straightDepth_le_seven h
  rcases le_or_gt (13 / 4) (straightDepth s) with hm | hm
  · have h47 : s ≤ 4 / 7 := not_lt.1 fun hlt => by
      linarith [straightDepth_lt_of_four_sevenths hlt]
    refine zero_notMem_segment_of_mul_nonneg (edgeCurvePoint_ne hs ht fun e => absurd e (by decide))
      (turnedPoint_ne fun e => by simp [straightPoint] at e; linarith [ht.1]) ?_ fun ep _ => ?_
    · simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub]
      rw [edgeAcross_three_eq h47, (turn_three s).1, (turn_middle ⟨hm, h7⟩).1]
      refine mul_nonneg (by linarith [le_edgeAcross_four t]) ?_
      linarith [(turnedAcross_four_mem ht).1]
    · simp only [edgeCurvePoint, Prod.fst_sub, edgeAcross_three_eq h47] at ep
      linarith [le_edgeAcross_four t]
  refine zero_notMem_segment_of_pos 0 1 ?_ ?_ <;>
    simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add, one_mul]
  · linarith [(he' (three_sevenths_lt hm).le).1, ht.1]
  · rw [(turn_three s).2]
    linarith [turnRise_neg (v := straightDepth s) ⟨by linarith, hm⟩, le_turnedHeight_four ht]

theorem apart_four_five (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 5 s - edgeCurvePoint 4 t)
      (turnedPoint 5 s - turnedPoint 4 t) := by
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + 17 / 2 * t := ⟨_, rfl⟩
  obtain ⟨hd1, -⟩ := straightDepth_mem (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hE : edgeHeight 4 t = 18 + 16 * t := by simp [edgeHeight, quadHeight]
  have hE' : edgeHeight 5 s = 18 + 24 * s - 42 * s ^ 2 := by
    simp only [edgeHeight, quadHeight]
    ring
  have hx := turnedAcross_four (s := t) (by linarith [ht.1])
  rw [← hv] at hx
  rcases lt_or_ge (2 / 3) s with h | h
  · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_ <;>
      simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add]
    · rw [hE, hE']
      nlinarith [ht.1]
    · rw [(turn_five s).2]
      linarith [turnRise_pos (seven_lt_straightDepth (s := 1 - s) (by linarith)),
        le_turnedHeight_four ht]
  have h7 := straightDepth_le_seven (s := 1 - s) (by linarith)
  have hy : edgeHeight 5 s ≤ 150 / 7 := by
    rw [hE']
    nlinarith [sq_nonneg (7 * s - 2)]
  rcases le_or_gt t (5 / 8) with hc | hc
  · refine zero_notMem_segment_of_mul_nonneg (edgeCurvePoint_ne ht hs fun e => absurd e (by decide))
      (turnedPoint_ne fun e => by simp [straightPoint] at e; linarith [ht.1]) ?_ fun ep _ => ?_
    · simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub]
      rw [edgeAcross_four_eq hc, hx]
      refine mul_nonneg (by linarith [le_edgeAcross_five (s := s) (by linarith)]) ?_
      linarith [(turnedAcross_five_mem hs).1,
        turnRise_nonpos (v := v) ⟨by linarith [ht.1], by linarith⟩]
    · simp only [edgeCurvePoint, Prod.fst_sub, edgeAcross_four_eq hc] at ep
      linarith [le_edgeAcross_five (s := s) (by linarith)]
  rcases le_or_gt t (12 / 17) with hc' | hc'
  · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_ <;>
      simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add]
    · rw [hE]
      linarith
    · rw [(turn_five s).2, turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv,
        (turn_middle ⟨by linarith, by linarith⟩).1]
      linarith [turnRise_ge (v := straightDepth (1 - s)) (by linarith)]
  refine zero_notMem_segment_of_pos (-1) (-1) ?_ ?_ <;>
    simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub]
  · rw [hE]
    linarith [le_edgeAcross_four t, (edgeAcross_five_mem s).2]
  · rw [(turn_five s).1, (turn_five s).2, hx]
    have h5 := turnSide_sub_turnRise_le (v := straightDepth (1 - s)) ⟨by linarith, h7⟩
    rcases le_or_gt v (63 / 8) with ho | ho
    · rw [turnedHeight_four_middle (by rw [← hv]; constructor <;> linarith), ← hv]
      linarith [le_turnSide_add_turnRise (v := v) (by linarith)]
    · rw [turnedHeight_four_outer (by rw [← hv]; linarith), ← hv, (turn_outer ho.le).2,
        edgeTurnHeight, edgeTurnDip_eq_zero (.inr (by linarith))]
      linarith [edgeTurnLift_nonneg (u := 10 + v) (by linarith [ht.2])]

theorem apart_three_five (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 5 t - edgeCurvePoint 3 s)
      (turnedPoint 5 t - turnedPoint 3 s) := by
  obtain ⟨hd1, -⟩ := straightDepth_mem hs
  obtain ⟨he₀, -, he'⟩ := le_edgeHeight_three hs
  have hE' : edgeHeight 5 t = 18 + 24 * t - 42 * t ^ 2 := by
    simp only [edgeHeight, quadHeight]
    ring
  rcases le_or_gt (9 / 10) t with h | h
  · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_ <;>
      simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub, zero_mul, zero_add]
    · rw [hE']
      nlinarith
    · rw [(turn_five t).2, (turn_three s).2]
      have h15 := straightDepth_le (show 1 - t ≤ 1 / 10 by linarith)
      have e : straightDepth (1 / 10) = 15022 / 1000 := by norm_num [straightDepth]
      rw [(turn_outer (v := straightDepth (1 - t)) (by linarith)).2]
      linarith [turnRise_ge (v := straightDepth s) (by linarith)]
  refine zero_notMem_segment_of_mul_nonneg (edgeCurvePoint_ne hs ht fun e => absurd e (by decide))
    (turnedPoint_ne fun e => by
      simp [straightPoint] at e
      linarith [(straightDepth_mem (s := 1 - t) ⟨by linarith, by linarith [ht.1]⟩).1]) ?_
    fun ep eq => ?_
  · exact mul_nonneg
      (sub_nonneg.2 ((edgeAcross_three_mem s).2.trans (le_edgeAcross_five h.le)))
      (sub_nonneg.2 ((turnedAcross_three_mem hs).2.trans (turnedAcross_five_mem ht).1))
  simp only [edgeCurvePoint, turnedPoint, Prod.fst_sub, Prod.snd_sub] at ep eq ⊢
  have h5 := edgeAcross_five_le h.le
  have a := smoothStep_nonneg (1 / 7) (3 / 7) t
  have b := (edgeAcross_three_mem s).2
  have h67 : 6 / 7 ≤ s := by
    by_contra hne
    have : smoothStep (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s < 1 := by
      rcases le_or_gt s (5 / 7 - 1 / 7) with h' | h'
      · rw [smoothStep_of_le (by norm_num) h']
        norm_num
      · exact (smoothStep_mem_Ioo ⟨h', by linarith [not_le.1 hne]⟩).2
    simp only [edgeAcross] at b ep h5
    linarith
  have h17 : t ≤ 1 / 7 := by
    by_contra hne
    have : 0 < smoothStep (1 / 7) (3 / 7) t := by
      rcases lt_or_ge t (3 / 7) with h' | h'
      · exact (smoothStep_mem_Ioo ⟨not_le.1 hne, h'⟩).1
      · rw [smoothStep_of_ge (by norm_num) h']
        norm_num
    linarith
  have e67 : straightDepth (6 / 7) ≤ 45 / 16 := by norm_num [straightDepth]
  have hd := straightDepth_le h67
  have hd' := straightDepth_le (show 6 / 7 ≤ 1 - t by linarith)
  have hd1' := (straightDepth_mem (s := 1 - t) ⟨by linarith, by linarith [ht.1]⟩).1
  refine mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)
  · rw [hE']
    nlinarith [(he' (by linarith)).1, mul_nonneg ht.1 (show (0 : ℝ) ≤ 24 - 42 * t by linarith)]
  · rw [(turn_three s).2, (turn_five t).2, (turn_inner ⟨by linarith, hd.trans e67⟩).2,
      (turn_inner ⟨by linarith, hd'.trans e67⟩).2]
    linarith

/-- **Two points of the ribbons stay apart** between the two pictures. -/
theorem edgeTurn_apart (r r' : Fin 6) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : r = r' → s ≠ t) :
    (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r' t - edgeCurvePoint r s)
      (turnedPoint r' t - turnedPoint r s) := by
  have line : ∀ {r : Fin 6} {s t : ℝ}, r = 0 ∨ r = 1 → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      s < t → (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r t - edgeCurvePoint r s)
        (turnedPoint r t - turnedPoint r s) := fun hr hs ht hst => by
    rw [turnedPoint_right (by tauto) hs, turnedPoint_right (by tauto) ht]
    rcases hr with rfl | rfl <;> refine zero_notMem_segment_of_pos 0 1 ?_ ?_ <;>
      simp only [edgeCurvePoint, straightPoint, edgeHeight, quadHeight, Prod.snd_sub] <;> linarith
  have self : ∀ {r : Fin 6} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r t - edgeCurvePoint r s)
        (turnedPoint r t - turnedPoint r s) := fun {r} {s t} hs ht hst => by
    fin_cases r
    · exact line (.inl rfl) hs ht hst
    · exact line (.inr rfl) hs ht hst
    · exact apart_two hst hs.1 ht.2
    · exact apart_three hs.1 hst ht.2
    · exact apart_four hs.1 hst ht.2
    · exact apart_five hs.1 hst ht.2
  have top : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint 1 t - edgeCurvePoint 0 s)
        (turnedPoint 1 t - turnedPoint 0 s) := fun hs ht => by
    rw [turnedPoint_right (by simp) hs, turnedPoint_right (by simp) ht]
    refine zero_notMem_segment_of_pos 0 1 ?_ ?_ <;>
      simp only [edgeCurvePoint, straightPoint, edgeHeight, quadHeight, Prod.snd_sub] <;>
      linarith [hs.2, ht.1]
  have low : ∀ {r r' : Fin 6} {s t : ℝ}, r < r' → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (0 : ℝ × ℝ) ∉ segment ℝ (edgeCurvePoint r' t - edgeCurvePoint r s)
        (turnedPoint r' t - turnedPoint r s) := fun {r r'} {s t} hlt hs ht => by
    rcases (show (r = 0 ∧ r' = 1) ∨ ((r = 0 ∨ r = 1) ∧ 2 ≤ r') ∨ (r = 2 ∧ 3 ≤ r') ∨
        (r = 3 ∧ r' = 4) ∨ (r = 3 ∧ r' = 5) ∨ (r = 4 ∧ r' = 5) by revert r r'; decide) with
      ⟨rfl, rfl⟩ | ⟨hr, hr'⟩ | ⟨rfl, hr'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [top hs ht, apart_line hr hr' hs ht, apart_two_left hr' hs ht, apart_three_four hs ht,
      apart_three_five hs ht, apart_four_five hs ht]
  rcases eq_or_ne r r' with rfl | hne
  · rcases (h rfl).lt_or_gt with hst | hst
    · exact self hs ht hst
    · exact zero_notMem_segment_sub (self ht hs hst)
  rcases hne.lt_or_gt with hlt | hlt
  · exact low hlt hs ht
  · exact zero_notMem_segment_sub (low hlt ht hs)

end DefectTQFT.FRS

end
