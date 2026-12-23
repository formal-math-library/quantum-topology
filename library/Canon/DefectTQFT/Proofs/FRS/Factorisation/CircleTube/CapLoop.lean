/-
The ribbons on the loop of the window of a cap.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures

/-!
# The loop of a cap outside its rectangles

Outside the insides of the rectangles at the upper sites and of the squares of the field and of
the pair, the loop of the window of a cap consists of the four segments and the link, and where it
rises or falls it does so in the sense of the segment; the link falls.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CapPiece.loop_segTime_outside`, `DefectTQFT.FRS.CapPiece.loop_linkTime_outside`:
  the segments and the link are outside.
* `DefectTQFT.FRS.CapPiece.exists_of_loop_outside`: nothing else is.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- The inside of the square of the field (`true`) or of the pair, by its inequalities. -/
theorem mem_fieldInside_iff (field : Bool) {z : Plane} :
    z ∈ fieldInside field ↔ if field then z 0 ∈ Ioo (-(5 / 2) : ℝ) (-(1 / 2)) ∧ z 1 ∈ Ioo (3 : ℝ) 4
      else z 0 ∈ Ioo (-1 : ℝ) 1 ∧ z 1 ∈ Ioo (1 / 2 : ℝ) (773 / 625) := by
  simp only [fieldInside, mem_image, CapPiece.fieldSquare_apply]
  constructor
  · rintro ⟨q, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    cases field <;> simp <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro h
    cases field <;> simp at h <;> obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    · refine ⟨((z 0 + 1) / 2, (z 1 - 1 / 2) * 1250 / 921),
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      ext k
      fin_cases k <;> simp <;> ring
    · refine ⟨((z 0 + 5 / 2) / 2, z 1 - 3), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        ?_⟩
      ext k
      fin_cases k <;> simp <;> ring

namespace CapPiece

theorem loopVel_one_apply (t : ℝ) : loopVel t 1 = (2 - 4 * sin t) * cos t :=
  rfl

/-- A point of the loop with these sine and cosine is outside the rectangles. -/
theorem loop_notMem_capInside {t : ℝ}
    (h : sin t ∈ Icc (fieldTop) (2 / 5) ∨ sin t ∈ Icc (3 / 5) (24 / 25) ∨
      (sin t ∈ Icc (-(24 / 25)) fieldBottom) ∨ sin t ∈ Icc (-(24 / 25)) (2 / 5) ∧ 0 < cos t) :
    loop t ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) := by
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  obtain ⟨hu, hu'⟩ := fieldTop_mem
  have hsq := sin_sq_add_cos_sq t
  have hh : height (sin t) = 5 + 2 * sin t - 2 * sin t ^ 2 := rfl
  rintro (hi | hf)
  · obtain ⟨⟨i, hi⟩, hm⟩ := mem_iUnion.1 hi
    obtain ⟨h0, h1⟩ := mem_apexInside_iff.1 hm
    rw [loop_zero_apply, abs_lt] at h0
    rw [loop_one_apply, abs_lt, hh] at h1
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [place, apexWidth, apexHeight] at h0 h1
    · have hc : cos t ^ 2 ≤ 841 / 10000 := by nlinarith
      rcases h with h | h | h | ⟨h, -⟩ <;> nlinarith [h.1, h.2]
    all_goals rcases h with h | h | h | ⟨h, -⟩ <;> nlinarith [h.1, h.2]
  · obtain ⟨field, hm⟩ := mem_iUnion.1 hf
    have hm' := (mem_fieldInside_iff field).1 hm
    rw [loop_zero_apply, loop_one_apply, hh] at hm'
    have eB : height fieldBottom = 3 := height_fieldBottom
    have eT : height fieldTop = 4 := height_fieldTop
    simp only [height] at eB eT
    cases field <;> simp at hm' <;> obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hm'
    · rcases h with h | h | h | ⟨h, -⟩ <;> nlinarith [h.1, h.2]
    · rcases h with h | h | h | ⟨h, hc⟩
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
      · nlinarith

/-- A time by an angle of the right half turn with the same sine and a signed cosine. -/
theorem sin_mem_of_arcsin_mem {a b u t c : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (arcsin a) (arcsin b)) (hb1 : b < 1) (ha1 : -1 < a) (hs : sin t = sin u)
    (hc : cos t = c * cos u) : sin t ∈ Icc a b ∧ 0 < cos u := by
  have h1 := neg_pi_div_two_le_arcsin a
  have h2 := arcsin_le_pi_div_two b
  refine ⟨hs ▸ ⟨?_, ?_⟩, cos_pos_of_mem_Ioo ⟨?_, ?_⟩⟩
  · rw [← sin_arcsin ha.1 ha.2]
    exact sin_le_sin_of_le_of_le_pi_div_two h1 (by linarith [hu.2]) hu.1
  · rw [← sin_arcsin hb.1 hb.2]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) h2 hu.2
  · exact (neg_pi_div_two_lt_arcsin.2 ha1).trans_le hu.1
  · exact hu.2.trans_lt (arcsin_lt_pi_div_two.2 hb1)

/-- The sine on a segment, and the sign of the cosine. -/
theorem sin_segTime (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sin (segTime false σ s) ∈ ![Icc (-(24 / 25) : ℝ) (2 / 5), Icc (3 / 5) (24 / 25),
        Icc (3 / 5) (24 / 25), Icc fieldTop (2 / 5)] σ ∧
      0 < ![1, 1, -1, -1] σ * cos (segTime false σ s) := by
  have m := segTime_mem false σ hs
  obtain ⟨hu, hu'⟩ := fieldTop_mem
  fin_cases σ <;> simp [leftAngle] at m ⊢
  · obtain ⟨h, h'⟩ := sin_mem_of_arcsin_mem (a := -(24 / 25)) (b := 2 / 5) (c := 1)
      (t := segTime false 0 s) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by rw [arcsin_neg]; exact m.1, m.2⟩ (by norm_num) (by norm_num) rfl (one_mul _).symm
    exact ⟨h, h'⟩
  · obtain ⟨h, h'⟩ := sin_mem_of_arcsin_mem (a := 3 / 5) (b := 24 / 25) (c := 1)
      (t := segTime false 1 s) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      m (by norm_num) (by norm_num) rfl (one_mul _).symm
    exact ⟨h, h'⟩
  · obtain ⟨h, h'⟩ := sin_mem_of_arcsin_mem (a := 3 / 5) (b := 24 / 25) (c := -1)
      (t := segTime false 2 s) (u := π - segTime false 2 s)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [m.2], by linarith [m.1]⟩
      (by norm_num) (by norm_num) (sin_pi_sub _).symm (by rw [cos_pi_sub]; ring)
    rw [cos_pi_sub] at h'
    exact ⟨h, by linarith⟩
  · obtain ⟨h, h'⟩ := sin_mem_of_arcsin_mem (a := fieldTop) (b := 2 / 5) (c := -1)
      (t := segTime false 3 s) (u := -π - segTime false 3 s)
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [m.2], by linarith [m.1]⟩
      (by norm_num) (by linarith) (sin_neg_pi_sub _).symm
      (by rw [show -π - segTime false 3 s = -(segTime false 3 s + π) by ring, cos_neg,
        cos_add_pi]; ring)
    rw [show -π - segTime false 3 s = -(segTime false 3 s + π) by ring, cos_neg,
      cos_add_pi] at h'
    exact ⟨h, by linarith⟩

/-- **A segment is outside and runs in its sense.** -/
theorem loop_segTime_outside (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loop (segTime false σ s) ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) ∧
      0 < segDir σ * loopVel (segTime false σ s) 1 := by
  obtain ⟨h, hc⟩ := sin_segTime σ hs
  rw [loopVel_one_apply]
  refine ⟨loop_notMem_capInside ?_, ?_⟩ <;> fin_cases σ <;> simp [segDir] at h hc ⊢
  all_goals first
    | exact Or.inr (Or.inr (Or.inr ⟨h, hc⟩))
    | exact Or.inr (Or.inl h)
    | exact Or.inl h
    | nlinarith [h.1, h.2]

/-- **The link is outside and falls.** -/
theorem loop_linkTime_outside {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loop (linkTime s) ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) ∧
      loopVel (linkTime s) 1 < 0 := by
  have ht := linkTime_mem hs
  obtain ⟨h, hc⟩ := sin_mem_link ht
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  refine ⟨loop_notMem_capInside (Or.inr (Or.inr (Or.inl h))), ?_⟩
  have hc' : cos (linkTime s) < 0 := hc.lt_of_ne fun e => by
    have := sin_sq_add_cos_sq (linkTime s)
    rw [e] at this
    nlinarith [h.1, h.2]
  rw [loopVel_one_apply]
  exact mul_neg_of_pos_of_neg (by linarith [h.2]) hc'

/-- **Outside the rectangles the loop is a segment or the link where it rises or falls.** -/
theorem exists_of_loop_outside {t : ℝ}
    (h : loop t ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f))
    (hv : loopVel t 1 ≠ 0) :
    (∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, loop (segTime false σ s) = loop t) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, loop (linkTime s) = loop t := by
  have hvel : ∀ {T}, loop T = loop t → loopVel t = loopVel T := fun e => by
    obtain ⟨k, rfl⟩ := loop_eq_loop_iff.1 e
    exact (loop_add_int_mul _ k).2
  have happ : ∀ i : Fin 4, i ≠ 0 → loop t ∉ apexInside i := fun i hi hm =>
    h (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, hm⟩))
  have hplace : ∀ i, loop t ≠ place i := fun i e => by
    rcases eq_or_ne i 0 with rfl | hi
    · refine hv ?_
      rw [hvel ((loop_vertexAngle 0).trans e.symm), loopVel_one_apply]
      simp [vertexAngle]
    · refine happ i hi (mem_apexInside_iff.2 ?_)
      rw [e]
      simp [(apex_pos i).1, (apex_pos i).2.1]
  rcases exists_segTime_or_windowRay false hplace with ⟨i, j, ρ, hρ, e⟩ | hseg
  swap
  · exact Or.inl hseg
  rcases ne_or_eq i 0 with hi | rfl
  · obtain ⟨h0, h1, -⟩ := apex_before false (Or.inr hi) (Ioo_subset_Icc_self hρ)
    refine absurd (mem_apexInside_iff.2 ⟨?_, ?_⟩) (happ i hi)
    · have := apexInv_windowRay false i j ρ
      rw [this, e] at h0
      fin_cases i <;> simp [rise, abs_sub_comm] at h0 ⊢ <;> exact h0
    · have h1' := h1 hρ.2
      rw [apexInv_windowRay false i j ρ, e] at h1'
      fin_cases i <;> simp [rise, abs_sub_comm] at h1' ⊢ <;> exact h1'
  have hnE : ¬ IsExit false 0 j := by simp [IsExit]
  have hm := slotRadius_mem false 0 j
  obtain ⟨hd0, hd1⟩ := two_arcsin_lt_slotWidth false hnE ⟨hρ.1.le, hρ.2⟩
  rw [windowRay_eq_loop false hnE (abs_le_four false ⟨hρ.1.le, hρ.2.le.trans hm.2.le⟩),
    rayTime] at e
  obtain ⟨T, hT, eT⟩ : ∃ T ∈ Ioo (slotTime false 0 0) (slotTime false 0 1),
      loop T = loop t := by
    refine ⟨_, ?_, e⟩
    obtain ⟨-, -, -, hf4, -, -⟩ := field_times
    obtain ⟨-, hf2, hf3, -, -, -⟩ := field_times
    have hs0 := field_times.1
    have hpos : 0 < arcsin (ρ / 4) := arcsin_pos.2 (by linarith [hρ.1])
    fin_cases j <;> simp [raySign, slotWidth, vertexAngle] at hd1 ⊢ <;>
      constructor <;> linarith
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  obtain ⟨hu, hu'⟩ := fieldTop_mem
  have hfield : ∀ f, loop T ∉ fieldInside f := fun f hf =>
    h (eT ▸ Or.inr (mem_iUnion.2 ⟨f, hf⟩))
  have hsq := sin_sq_add_cos_sq T
  rcases lt_or_ge T linkEnd with hlo | hlo
  · refine absurd ((mem_fieldInside_iff true).2 ?_) (hfield true)
    obtain ⟨⟨hs, hs'⟩, hc⟩ := sin_mem_field ⟨hT.1.le, hlo.le⟩
    obtain ⟨hT0, hT1⟩ := hT
    rw [slotTime_zero.1] at hT0
    rw [linkEnd] at hlo
    have hl : fieldBottom < sin T := hs.lt_of_ne fun e' => by
      have : -π - T = arcsin fieldBottom := by
        rw [e', ← sin_neg_pi_sub, arcsin_sin] <;>
          linarith [neg_pi_div_two_le_arcsin fieldBottom, arcsin_le_pi_div_two fieldTop]
      linarith
    have hr : sin T < fieldTop := hs'.lt_of_ne fun e' => by
      have : -π - T = arcsin fieldTop := by
        rw [← e', ← sin_neg_pi_sub, arcsin_sin] <;>
          linarith [neg_pi_div_two_le_arcsin fieldBottom, arcsin_le_pi_div_two fieldTop]
      linarith
    have h3 := height_lt_height hl (by linarith)
    have h4 := height_lt_height hr (by linarith)
    rw [height_fieldBottom] at h3
    rw [height_fieldTop] at h4
    simp only [if_true, loop_zero_apply, loop_one_apply]
    exact ⟨⟨by linarith [neg_one_le_cos T], by nlinarith⟩, h3, h4⟩
  rcases le_or_gt T linkStart with hhi | hhi
  · refine Or.inr ⟨(linkStart - T) / (linkStart - linkEnd), ?_, eT ▸ congrArg loop ?_⟩
    · have hpos : 0 < linkStart - linkEnd := sub_pos.2 field_times.2.1
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    · have : linkStart - linkEnd ≠ 0 := (sub_pos.2 field_times.2.1).ne'
      rw [linkTime]
      field_simp
      ring
  · refine absurd ((mem_fieldInside_iff false).2 ?_) (hfield false)
    have hs := sin_le_pair ⟨hhi.le, hT.2.le⟩
    have hs' : sin T < -(24 / 25) := hs.lt_of_ne fun e' => by
      obtain ⟨hT0, hT1⟩ := hT
      rw [slotTime_zero.2] at hT1
      rw [linkStart] at hhi
      rcases le_total T (-(π / 2)) with hm' | hm'
      · have : -π - T = arcsin (-(24 / 25)) := by
          rw [← e', ← sin_neg_pi_sub, arcsin_sin] <;>
            linarith [arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 24 / 25), pi_pos]
        rw [arcsin_neg] at this
        linarith
      · have : T = arcsin (-(24 / 25)) := by
          rw [← e', arcsin_sin] <;> linarith [arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 24 / 25)]
        rw [arcsin_neg] at this
        linarith
    have h3 := height_lt_height hs' (by norm_num)
    rw [height_neg_slot] at h3
    have h1 : 1 ≤ height (sin T) := by
      simp only [height]
      nlinarith [neg_one_le_sin T]
    simp only [Bool.false_eq_true, if_false, loop_zero_apply, loop_one_apply]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, h3⟩

end CapPiece

end DefectTQFT.FRS

end
