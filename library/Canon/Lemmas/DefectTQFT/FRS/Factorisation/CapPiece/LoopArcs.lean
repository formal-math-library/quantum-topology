/-
The loop outside the rectangles at its sites.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Apex
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Segments

/-!
# The loop outside its rectangles

In the figure round a circle the loop is outside the open rectangles at the four sites exactly on
the four segments.  There its height is strictly monotone in the sense of the segment.  The loop
and the rectangles keep a distance above `1` and below `8` from the centre of the loop.

## Main results

* `DefectTQFT.FRS.CapPiece.mem_apex_or_segTime`, `DefectTQFT.FRS.CapPiece.notMem_apex_segTime`:
  the loop outside the rectangles.
* `DefectTQFT.FRS.CapPiece.segDir_mul_loopVel_pos`: the segments rise or fall.
-/

open Set Real
open RibbonGraphB (level)

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar)

/-- A point of the loop is inside a rectangle or on a segment. -/
theorem mem_apex_or_segTime (t : ℝ) :
    (∃ i, |loop t 0 - place i 0| < apexWidth i ∧ |loop t 1 - place i 1| < apexHeight i) ∨
      ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, loop (segTime true σ s) = loop t := by
  by_cases hp : ∃ i, loop t = place i
  · obtain ⟨i, hi⟩ := hp
    exact Or.inl ⟨i, by simpa [hi] using (apex_pos i).1, by simpa [hi] using (apex_pos i).2.1⟩
  simp only [not_exists] at hp
  refine (exists_segTime_or_windowRay true hp).imp_left fun ⟨i, j, ρ, hρ, e⟩ => ⟨i, ?_⟩
  obtain ⟨h0, h1, -⟩ := apex_before true (i := i) (j := j) (Or.inl rfl) (Ioo_subset_Icc_self hρ)
  have h1 := h1 hρ.2
  rw [apexInv_windowRay, e] at h0 h1
  have hr : |rise i| = 1 := by fin_cases i <;> simp [rise]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, hr, one_mul] at h0 h1
  exact ⟨h0, h1⟩

/-- A segment is outside the open rectangles. -/
theorem notMem_apex_segTime (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 4) :
    ¬ (|loop (segTime true σ s) 0 - place i 0| < apexWidth i ∧
      |loop (segTime true σ s) 1 - place i 1| < apexHeight i) := by
  rintro ⟨h0, h1⟩
  have hr : |rise i| = 1 := by fin_cases i <;> simp [rise]
  obtain ⟨-, -, hW, hH⟩ := apex_pos i
  set z := rise i • (loop (segTime true σ s) - place i) with hz
  have hbox : z ∈ Net.box (apexWidth' i) (apexHeight' i) := by
    constructor <;>
      simp only [hz, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, hr, one_mul]
    exacts [(h0.trans hW).le, (h1.trans hH).le]
  have hd := mapsTo_apexMap true (Or.inl rfl) hbox
  rw [Metric.mem_ball, apexMap, hz, smul_smul, rise_mul_self, one_smul,
    add_sub_cancel] at hd
  obtain ⟨e, rfl, hle⟩ := exists_segSlot_of_dist_le true hs hd.le
  set i := (segSlot true (σ, e)).1
  set j := ((segSlot true (σ, e)).2 : ℕ)
  obtain ⟨hw0, hw1⟩ := slotWidth_mem true i j
  have hL : 0 ≤ segLength true σ * |s - level e| :=
    mul_nonneg (segLength_pos true σ).le (abs_nonneg _)
  have hm := (apexInv_one_mono true i j).monotoneOn ⟨hw0.le, hw1.le⟩
    ⟨by linarith, hle⟩ (by linarith : slotWidth true i j ≤
      slotWidth true i j + segLength true σ * |s - level e|)
  rw [show vertexAngle i + raySign j * slotWidth true i j = slotTime true i j by
      rw [slotWidth, ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel],
    ← loop_one_apply, loop_slotTime_one, rise_mul_slotHeight true (Or.inl rfl),
    ← loop_one_apply, ← loop_segTime true σ e s hs] at hm
  have h := le_abs_self (rise i * (loop (segTime true σ s) 1 - place i 1))
  rw [abs_mul, hr, one_mul] at h
  linarith

/-- Along a segment the height is strictly monotone in its sense. -/
theorem segDir_mul_loopVel_pos (σ : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < segDir σ * loopVel (segTime true σ s) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := slot_angles
  obtain ⟨-, e1, e2, e3⟩ := sin_arcsin_slot
  have hpi := pi_pos
  set t := segTime true σ s with ht
  have hm := segTime_mem true σ hs
  rw [← ht] at hm
  have hlow : ∀ u ∈ Icc (-arcsin (24 / 25)) (arcsin (2 / 5)), 0 < (2 - 4 * sin u) * cos u :=
    fun u hu => mul_pos (by
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) (by linarith) hu.2
      rw [e3] at this
      linarith) (cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hhigh : ∀ u ∈ Icc (arcsin (3 / 5)) (arcsin (24 / 25)), (2 - 4 * sin u) * cos u < 0 :=
    fun u hu => mul_neg_of_neg_of_pos (by
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hu.2]) hu.1
      rw [e2] at this
      linarith) (cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  fin_cases σ <;> simp [leftAngle] at hm <;> simp [segDir, loopVel, -mul_eq_mul_left_iff]
  · exact hlow t hm
  · exact hhigh t hm
  · have := hhigh (π - t) ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [sin_pi_sub, cos_pi_sub] at this
    linarith
  · have := hlow (-π - t) ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [sin_neg_pi_sub, show -π - t = -(t + π) by ring, cos_neg, cos_add_pi] at this
    linarith

/-- The loop keeps its distances from the centre. -/
theorem one_lt_norm_loop_sub (t : ℝ) :
    1 < ‖loop t - !₂[0, 3]‖ ∧ ‖loop t - !₂[0, 3]‖ ≤ 8 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, lt_sqrt zero_le_one, sqrt_le_left (by norm_num)]
  simp [loop, Real.norm_eq_abs, sq_abs]
  set S := sin t with hS
  have hc : cos t ^ 2 = 1 - S ^ 2 := cos_sq' t
  have h1 := neg_one_le_sin t
  have h2 := sin_le_one t
  rw [← hS] at h1 h2
  rw [show (3 : ℝ) + 2 * S + 2 * cos t ^ 2 - 3 = 2 * S + 2 * (1 - S ^ 2) by rw [hc]; ring,
    show (2 * |cos t|) ^ 2 = 4 * (1 - S ^ 2) by rw [mul_pow, sq_abs, hc]; ring]
  refine ⟨?_, by nlinarith⟩
  rcases lt_or_ge (S ^ 2) (3 / 4) with h | h
  · nlinarith [sq_nonneg (2 * S + 2 * (1 - S ^ 2))]
  rcases le_or_gt 0 S with h' | h'
  · nlinarith [mul_nonneg h' (sub_nonneg.2 h2)]
  · have h'' : 17 / 20 ≤ -S := by nlinarith
    nlinarith

/-- The rectangles lie in the window and keep their distances from the centre. -/
theorem one_lt_norm_apex_sub (i : Fin 4) {z : Plane} (h0 : |z 0 - place i 0| ≤ apexWidth i)
    (h1 : |z 1 - place i 1| ≤ apexHeight i) :
    z ∈ box \ {!₂[0, 3]} ∧ 1 < ‖z - !₂[0, 3]‖ ∧ ‖z - !₂[0, 3]‖ ≤ 8 := by
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have h3 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3' := sqrt_nonneg (3 : ℝ)
  obtain ⟨hx, hy, hy'⟩ : |z 0| ≤ 2 ∧ 1 < |z 1 - 3| ∧ |z 1 - 3| ≤ 3 := by
    rw [abs_le, lt_abs, abs_le]
    fin_cases i <;> simp [place, apexWidth, apexHeight] at a0 a1 b0 b1 <;>
      refine ⟨⟨by linarith, by linarith⟩, ?_, ⟨by linarith, by linarith⟩⟩ <;>
      first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)
  obtain ⟨x0, x1⟩ := abs_le.1 hx
  obtain ⟨y0, y1⟩ := abs_le.1 hy'
  refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun e => ?_⟩, ?_, ?_⟩
  · rw [mem_singleton_iff.1 e] at hy
    simp at hy
    linarith
  all_goals
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  · rw [lt_sqrt zero_le_one]
    nlinarith [sq_abs (z 1 - 3), sq_nonneg (z 0)]
  · rw [sqrt_le_left (by norm_num)]
    nlinarith

end DefectTQFT.FRS.CapPiece

end
