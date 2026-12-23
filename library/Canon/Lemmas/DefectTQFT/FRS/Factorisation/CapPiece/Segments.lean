/-
The segments of the loop of a cap between the slots of its sites.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoxSquare
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Chart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Rays

/-!
# The segments of the loop

Between the slots of neighbouring sites the loop is cut into four segments, each running from a
slot on a top base to one on a bottom base.  With the parts of the rays up to the slots they make
up the loop, and a disc sees of them only continuations of its own rays.

## Main definitions

* `DefectTQFT.FRS.CapPiece.segSlot`, `DefectTQFT.FRS.CapPiece.segTime`: the segments.

## Main results

* `DefectTQFT.FRS.CapPiece.loop_segTime`: a segment continues the rays at its ends.
* `DefectTQFT.FRS.CapPiece.exists_segTime_or_windowRay`: the loop is covered.
* `DefectTQFT.FRS.CapPiece.exists_segSlot_of_dist_le`: what a disc sees of a segment.
-/

open Set Real RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar)

variable (ring : Bool)

/-- The slots at the two ends of a segment. -/
def segSlot : Fin 4 × Bool → Σ i, Fin (size ring i) := fun σe =>
  ![if σe.2 then ⟨3, ⟨0, (by decide : 0 < 2)⟩⟩
      else ⟨0, ⟨if ring then 2 else 1, by cases ring <;> decide⟩⟩,
    if σe.2 then ⟨3, ⟨1, (by decide : 1 < 2)⟩⟩ else ⟨1, ⟨0, (by decide : 0 < 3)⟩⟩,
    if σe.2 then ⟨2, ⟨0, (by decide : 0 < 2)⟩⟩ else ⟨1, ⟨2, (by decide : 2 < 3)⟩⟩,
    if σe.2 then ⟨2, ⟨1, (by decide : 1 < 2)⟩⟩
      else ⟨0, ⟨0, by cases ring <;> decide⟩⟩] σe.1

theorem injective_segSlot : Function.Injective (segSlot ring) := by
  unfold Function.Injective segSlot
  cases ring <;> decide

/-- The segments end at all slots but those of the straight rays. -/
theorem range_segSlot : range (segSlot ring) = {s | ¬ IsExit ring s.1 s.2} := by
  ext s
  rcases s with ⟨i, j⟩
  simp only [mem_range, mem_ofPred_eq]
  unfold segSlot IsExit
  revert j
  revert i
  cases ring <;> decide

/-- No segment ends at a straight ray. -/
theorem not_isExit_segSlot (σ : Fin 4) (e : Bool) :
    ¬ IsExit ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2 :=
  (range_segSlot ring).le ⟨(σ, e), rfl⟩

/-- The sense of a segment on the loop. -/
def segDir : Fin 4 → ℝ :=
  ![1, -1, 1, -1]

/-- The angle of the slot at the left of the bottom, from the left end of the loop. -/
def leftAngle : ℝ :=
  if ring then arcsin (24 / 25) else -arcsin fieldTop

/-- The angle over which a segment runs. -/
def segLength : Fin 4 → ℝ :=
  ![arcsin (2 / 5) + arcsin (24 / 25), arcsin (24 / 25) - arcsin (3 / 5),
    arcsin (24 / 25) - arcsin (3 / 5), arcsin (2 / 5) + leftAngle ring]

/-- The time at which it begins. -/
def segStart : Fin 4 → ℝ :=
  ![-arcsin (24 / 25), arcsin (24 / 25), π - arcsin (24 / 25), -π + leftAngle ring]

/-- The time on the loop of a point of a segment. -/
def segTime (σ : Fin 4) (s : ℝ) : ℝ :=
  segStart ring σ + segDir σ * segLength ring σ * s

/-- Bounds on the angles of the slots. -/
theorem slot_angles : -(π / 2) < arcsin fieldTop ∧ arcsin fieldTop < 0 ∧
    0 < arcsin (2 / 5 : ℝ) ∧ arcsin (2 / 5 : ℝ) < π / 6 ∧ π / 6 < arcsin (3 / 5 : ℝ) ∧
    arcsin (3 / 5 : ℝ) < arcsin (24 / 25 : ℝ) ∧ arcsin (24 / 25 : ℝ) < π / 2 := by
  obtain ⟨h, h'⟩ := fieldTop_mem
  refine ⟨neg_pi_div_two_lt_arcsin.2 (by linarith), arcsin_lt_zero.2 (by linarith),
    arcsin_pos.2 (by norm_num), ?_, ?_, ?_, arcsin_lt_pi_div_two.2 (by norm_num)⟩
  · exact (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
      (by rw [sin_pi_div_six]; norm_num)
  · exact (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
      (by rw [sin_pi_div_six]; norm_num)
  · exact strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

theorem leftAngle_mem : leftAngle ring ∈ Ioo 0 (π / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  cases ring <;> simp only [leftAngle, mem_Ioo, if_true, Bool.false_eq_true, if_false] <;>
    constructor <;> linarith [pi_pos]

theorem segLength_pos (σ : Fin 4) : 0 < segLength ring σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  fin_cases σ <;> simp [segLength] <;> linarith [pi_pos]

/-- The arcs of the segments. -/
theorem segTime_mem (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    segTime ring σ s ∈ ![Icc (-arcsin (24 / 25)) (arcsin (2 / 5)),
      Icc (arcsin (3 / 5)) (arcsin (24 / 25)),
      Icc (π - arcsin (24 / 25)) (π - arcsin (3 / 5)),
      Icc (-π - arcsin (2 / 5)) (-π + leftAngle ring)] σ := by
  have h := segLength_pos ring σ
  obtain ⟨h0, h1⟩ := hs
  fin_cases σ <;> simp [segTime, segStart, segDir, segLength] at h ⊢ <;>
    constructor <;> nlinarith

/-- The segments lie in one turn. -/
theorem segTime_mem_turn (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    segTime ring σ s ∈ Ico (-π - arcsin (2 / 5)) (-π - arcsin (2 / 5) + 2 * π) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  have h := segTime_mem ring σ hs
  fin_cases σ <;> simp at h <;> constructor <;> simp <;> linarith [pi_pos]

/-- Two segments are disjoint, and each is without repetition. -/
theorem segTime_injective {σ σ' : Fin 4} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : loop (segTime ring σ s) = loop (segTime ring σ' s')) :
    σ = σ' ∧ s = s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  have e := injOn_loop _ (segTime_mem_turn ring σ hs) (segTime_mem_turn ring σ' hs') h
  have m := segTime_mem ring σ hs
  have m' := segTime_mem ring σ' hs'
  obtain rfl : σ = σ' := by
    rw [e] at m
    fin_cases σ <;> fin_cases σ' <;> first | rfl | (simp at m m'; linarith [pi_pos])
  exact ⟨rfl, mul_left_cancel₀
    (mul_ne_zero (by fin_cases σ <;> simp [segDir]) (segLength_pos ring σ).ne') (add_left_cancel e)⟩

/-- The angle at the slot is that at the end of the segment, and the senses fit. -/
theorem slotTime_segSlot (σ : Fin 4) (e : Bool) :
    (∃ k : ℤ, slotTime ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2 =
      segTime ring σ (level e) + k * (2 * π)) ∧
      -outward e * segDir σ = raySign (segSlot ring (σ, e)).2 := by
  refine ⟨⟨if σ = 3 ∧ e = true then 1 else 0, ?_⟩, ?_⟩ <;>
    fin_cases σ <;> cases e <;> cases ring <;>
    simp [segSlot, slotTime, segTime, segStart, segDir, segLength, leftAngle, level, raySign,
      outward, arcsin_neg]
  all_goals ring

/-- The loop sees angles up to whole turns, and so does its velocity. -/
theorem loop_add_int_mul (t : ℝ) (k : ℤ) :
    loop (t + k * (2 * π)) = loop t ∧ loopVel (t + k * (2 * π)) = loopVel t :=
  ⟨(loop_eq_loop_iff.2 ⟨k, rfl⟩).symm, by
    simp [loopVel, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]⟩

/-- **A segment continues the rays at its ends.** -/
theorem loop_segTime (σ : Fin 4) (e : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    loop (segTime ring σ s) = loop
        (vertexAngle (segSlot ring (σ, e)).1 + raySign (segSlot ring (σ, e)).2 *
      (slotWidth ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2 + segLength ring σ * |s -
          level e|)) := by
  obtain ⟨⟨k, hk⟩, hdir⟩ := slotTime_segSlot ring σ e
  rw [mul_add, slotWidth, ← mul_assoc, raySign_mul_self, one_mul, hk, ← hdir,
    ← (loop_add_int_mul (segTime ring σ s) k).1]
  congr 1
  have habs : |s - level e| = -outward e * (s - level e) := by
    cases e <;> simp [level, outward]
    · exact hs.1
    · rw [abs_of_nonpos (by linarith [hs.2])]
      ring
  rw [habs, segTime, segTime]
  have h2 : outward e * outward e = 1 := by cases e <;> simp [outward]
  linear_combination (-(segDir σ * segLength ring σ * (s - level e))) * h2

/-- An end of a segment and the segment span at most a third of a turn from the site. -/
theorem slotWidth_add_segLength (σ : Fin 4) (e : Bool) :
    slotWidth ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2 + segLength ring σ < 2 * π / 3
        := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  fin_cases σ <;> cases e <;> cases ring <;>
    simp [segSlot, slotWidth, slotTime, segLength, leftAngle, raySign, vertexAngle, arcsin_neg] <;>
    linarith

/-- **What a disc sees of a segment** is the continuation of its rays. -/
theorem exists_segSlot_of_dist_le {i : Fin 4} {σ : Fin 4} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : dist (toDisc (loop (segTime ring σ s))) (centre i) ≤ discRadius ring i) :
    ∃ e, (segSlot ring (σ, e)).1 = i ∧
      slotWidth ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2 + segLength ring σ * |s -
          level e| ≤
        discWidth ring i := by
  obtain ⟨e, rfl⟩ : ∃ e, (segSlot ring (σ, e)).1 = i := by
    by_contra hne
    push Not at hne
    have h0 := hne false
    have h1' := hne true
    rw [toDisc_loop] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
    obtain ⟨h8, h9⟩ := leftAngle_mem ring
    have m := segTime_mem ring σ hs
    have hw := discWidth_lt_pi_div_two ring i
    have hw' : ring = true ∨ i ≠ 0 → discWidth ring i < π / 6 := discWidth_lt_pi_div_six ring
    have hd := abs_le_or_le_of_dist_le (i := i) (d := segTime ring σ s - vertexAngle i)
      (by rwa [add_sub_cancel])
    fin_cases σ <;> fin_cases i <;> simp [segSlot] at h0 h1' <;>
      simp [vertexAngle, le_abs, abs_le] at m hd hw hw' <;>
      rcases hd with ⟨_, _⟩ | (_ | _) <;> linarith
  refine ⟨e, rfl, ?_⟩
  rw [loop_segTime ring σ e s hs, toDisc_loop] at h
  have h0 := (slotWidth_mem ring (segSlot ring (σ, e)).1 (segSlot ring (σ, e)).2).1
  have hL := slotWidth_add_segLength ring σ e
  have hb := discWidth_lt_pi_div_two ring (segSlot ring (σ, e)).1
  have hmul : 0 ≤ segLength ring σ * |s - level e| ∧ segLength ring σ * |s - level e| ≤ segLength
      ring σ := by
    refine ⟨mul_nonneg (segLength_pos ring σ).le (abs_nonneg _),
      mul_le_of_le_one_right (segLength_pos ring σ).le ?_⟩
    cases e <;> simp [level, abs_le] <;> constructor <;> linarith [hs.1, hs.2]
  have habs : ∀ d : ℝ, 0 ≤ d → |raySign (segSlot ring (σ, e)).2 * d| = d := fun d hd => by
    rw [abs_mul, abs_of_nonneg hd]
    unfold raySign
    split_ifs <;> simp
  rcases abs_le_or_le_of_dist_le h with hd | hd <;>
    rw [habs _ (by linarith [hmul.1])] at hd <;> linarith [hmul.2]

/-- A segment avoids the middle line and the sites. -/
theorem segTime_avoids (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loop (segTime ring σ s) 0 ≠ 0 ∧ ∀ i, loop (segTime ring σ s) ≠ place i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  have hv : ∀ i, segTime ring σ s ≠ vertexAngle i := fun i e => by
    have m := segTime_mem ring σ hs
    rw [e] at m
    fin_cases σ <;> fin_cases i <;> simp [vertexAngle] at m <;> linarith [pi_pos]
  have hne : ∀ i, loop (segTime ring σ s) ≠ loop (vertexAngle i) := fun i e =>
    hv i (injOn_loop _ (segTime_mem_turn ring σ hs)
      (by fin_cases i <;> simp [vertexAngle] <;> constructor <;> linarith [pi_pos]) e)
  refine ⟨fun e0 => ?_, fun i e => hne i (e.trans (loop_vertexAngle i).symm)⟩
  have hc : cos (segTime ring σ s) = 0 := by simpa using e0
  have hsq := sin_sq_add_cos_sq (segTime ring σ s)
  rw [hc] at hsq
  rcases sq_eq_one_iff.1 (show sin (segTime ring σ s) ^ 2 = 1 by linarith) with h | h
  · refine hne 1 ?_
    rw [(loop_eq_loop_arcsin _).1 hc.ge, h, arcsin_one]
    rfl
  · refine hne 0 ?_
    rw [(loop_eq_loop_arcsin _).1 hc.ge, h, arcsin_neg_one]
    rfl

/-- **The loop is covered** by the rays up to the slots and the segments. -/
theorem exists_segTime_or_windowRay {t : ℝ} (h : ∀ i, loop t ≠ place i) :
    (∃ (i : Fin 4) (j : Fin (size ring i)), ∃ ρ ∈ Ioo 0 (slotRadius ring i j),
      windowRay ring i j ρ = loop t) ∨
    ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, loop (segTime ring σ s) = loop t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨h8, h9⟩ := leftAngle_mem ring
  set lo : ℝ := -π - arcsin (2 / 5) with hlo
  set T := toIcoMod two_pi_pos lo t
  have hT : T ∈ Ico lo (lo + 2 * π) := toIcoMod_mem_Ico two_pi_pos lo t
  have hTt : loop T = loop t := loop_eq_loop_iff.2 ⟨toIcoDiv two_pi_pos lo t, by
    have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos lo t
    rw [zsmul_eq_mul] at this
    exact this.symm⟩
  rw [← hTt]
  have hTv : ∀ i, T ≠ vertexAngle i := fun i e => h i (by rw [← hTt, e, loop_vertexAngle])
  have hray : ∀ (i : Fin 4) (j : Fin (size ring i)), ¬ IsExit ring i j →
      raySign j * (T - vertexAngle i) ∈ Ioo 0 (slotWidth ring i j) →
      ∃ (i : Fin 4) (j : Fin (size ring i)), ∃ ρ ∈ Ioo 0 (slotRadius ring i j),
        windowRay ring i j ρ = loop T := by
    intro i j hj hd
    obtain ⟨ρ, -, e, hρ0, hρ1, -, -⟩ := exists_windowRay_eq ring hj
      (d := raySign j * (T - vertexAngle i))
      ⟨hd.1.le, hd.2.le.trans (slotWidth_mem ring i j).2.le⟩
    refine ⟨i, j, ρ, ⟨hρ0 hd.1, hρ1 hd.2⟩, ?_⟩
    rw [e, ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel]
  have hseg : ∀ σ, segDir σ * (T - segStart ring σ) ∈ Icc 0 (segLength ring σ) →
      ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, loop (segTime ring σ s) = loop T := by
    intro σ hd
    have hL := segLength_pos ring σ
    refine ⟨σ, segDir σ * (T - segStart ring σ) / segLength ring σ,
      ⟨div_nonneg hd.1 hL.le, (div_le_one hL).2 hd.2⟩, congrArg loop ?_⟩
    have hd2 : segDir σ * segDir σ = 1 := by fin_cases σ <;> simp [segDir]
    rw [segTime, mul_div_assoc', mul_assoc (segDir σ) (segLength ring σ),
      mul_div_assoc, mul_div_cancel_left₀ _ hL.ne', ← mul_assoc, hd2, one_mul, add_sub_cancel]
  rcases le_or_gt T (-π + leftAngle ring) with a | a
  · exact Or.inr (hseg 3 (by simp [segDir, segStart, segLength]; constructor <;> linarith [hT.1]))
  rcases lt_or_ge T (-arcsin (24 / 25)) with b | b
  · refine Or.inl ?_
    rcases lt_or_gt_of_ne (hTv 0) with v | v
    · exact hray 0 ⟨0, by cases ring <;> decide⟩ (by simp [IsExit])
        (by cases ring <;> simp [raySign, slotWidth, slotTime, vertexAngle, leftAngle] at v a ⊢ <;>
            constructor <;> linarith)
    · refine hray 0 (segSlot ring (0, false)).2 (not_isExit_segSlot ring 0 false) ?_
      cases ring <;>
        simp [segSlot, raySign, slotWidth, slotTime, vertexAngle, arcsin_neg] at v ⊢ <;>
        constructor <;> linarith
  rcases le_or_gt T (arcsin (2 / 5)) with c | c
  · exact Or.inr (hseg 0 (by simp [segDir, segStart, segLength]; constructor <;> linarith))
  rcases lt_or_ge T (arcsin (3 / 5)) with d | d
  · refine Or.inl ?_
    rcases lt_or_gt_of_ne (hTv 3) with v | v
    · exact hray 3 ⟨0, by cases ring <;> decide⟩ (by simp [IsExit])
        (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢; constructor <;> linarith)
    · exact hray 3 ⟨1, by cases ring <;> decide⟩ (by simp [IsExit])
        (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢; constructor <;> linarith)
  rcases le_or_gt T (arcsin (24 / 25)) with f | f
  · exact Or.inr (hseg 1 (by simp [segDir, segStart, segLength]; constructor <;> linarith))
  rcases lt_or_ge T (π - arcsin (24 / 25)) with g | g
  · refine Or.inl ?_
    rcases lt_or_gt_of_ne (hTv 1) with v | v
    · exact hray 1 ⟨0, by cases ring <;> decide⟩ (by simp [IsExit])
        (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢; constructor <;> linarith)
    · exact hray 1 ⟨2, by cases ring <;> decide⟩ (by simp [IsExit])
        (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢; constructor <;> linarith)
  rcases le_or_gt T (π - arcsin (3 / 5)) with m | m
  · exact Or.inr (hseg 2 (by simp [segDir, segStart, segLength]; constructor <;> linarith))
  refine Or.inl ?_
  rcases lt_or_gt_of_ne (hTv 2) with v | v
  · exact hray 2 ⟨0, by cases ring <;> decide⟩ (by simp [IsExit])
      (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢; constructor <;> linarith)
  · exact hray 2 ⟨1, by cases ring <;> decide⟩ (by simp [IsExit])
      (by simp [raySign, slotWidth, slotTime, vertexAngle] at v ⊢
          constructor <;> linarith [hT.2])

end DefectTQFT.FRS.CapPiece

end
