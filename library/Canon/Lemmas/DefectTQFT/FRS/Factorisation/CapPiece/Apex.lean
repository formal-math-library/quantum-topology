/-
The upper sites of the loop of a cap, from their rectangles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.StarSquare
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Chart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Rays

/-!
# The rectangles at the upper sites

At the top and at the two highest points of the loop, and at the bottom in the figure round a
circle, an upright rectangle holds the site and is left by all rays once, upwards at the bottom
and the top and downwards at the highest points.

## Main definitions

* `DefectTQFT.FRS.CapPiece.apexWidth`, `DefectTQFT.FRS.CapPiece.apexHeight`: the rectangles.
* `DefectTQFT.FRS.CapPiece.apexMap`, `DefectTQFT.FRS.CapPiece.apexInv`: their coordinates.

## Main results

* `DefectTQFT.FRS.CapPiece.mapsTo_apexMap`: the rectangles lie in the discs.
* `DefectTQFT.FRS.CapPiece.apex_before`, `DefectTQFT.FRS.CapPiece.apex_after`: the rays in them.
-/

open Set Metric Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar)

variable (ring : Bool)

/-- Half the width of the rectangle at a site of one coupon. -/
def apexWidth : Fin 4 → ℝ :=
  ![29 / 50, 29 / 50, 3 / 20, 3 / 20]

/-- Half the height of the rectangle. -/
def apexHeight : Fin 4 → ℝ :=
  ![148 / 625, 48 / 625, 1 / 50, 1 / 50]

/-- Half the width of a larger one. -/
def apexWidth' : Fin 4 → ℝ :=
  ![3 / 5, 3 / 5, 1 / 5, 1 / 5]

/-- Half its height. -/
def apexHeight' : Fin 4 → ℝ :=
  ![1 / 4, 2 / 25, 1 / 40, 1 / 40]

theorem apex_pos (i : Fin 4) : 0 < apexWidth i ∧ 0 < apexHeight i ∧
    apexWidth i < apexWidth' i ∧ apexHeight i < apexHeight' i := by
  fin_cases i <;> norm_num [apexWidth, apexHeight, apexWidth', apexHeight']

/-- The coordinates at a site: upright, or turned by half a turn where the rays fall. -/
def apexMap (i : Fin 4) (z : Plane) : Plane :=
  toDisc (place i + rise i • z)

/-- Their inverse. -/
def apexInv (i : Fin 4) (p : Plane) : Plane :=
  rise i • (fromDisc p - place i)

theorem rise_mul_self (i : Fin 4) : rise i * rise i = 1 := by
  fin_cases i <;> simp [rise]

theorem apexInv_apexMap (i : Fin 4) (z : Plane) : apexInv i (apexMap i z) = z := by
  rw [apexInv, apexMap, fromDisc_toDisc, add_sub_cancel_left, smul_smul, rise_mul_self, one_smul]

theorem apexMap_apexInv (i : Fin 4) (p : Plane) : apexMap i (apexInv i p) = p := by
  rw [apexInv, apexMap, smul_smul, rise_mul_self, one_smul, add_sub_cancel, toDisc_fromDisc]

theorem contDiff_apexMap (i : Fin 4) : ContDiff ℝ ∞ (apexMap i) :=
  contDiff_toDisc.comp (contDiff_const.add (contDiff_id.const_smul (rise i)))

theorem contDiff_apexInv (i : Fin 4) : ContDiff ℝ ∞ (apexInv i) :=
  (contDiff_fromDisc.sub contDiff_const).const_smul (rise i)

theorem mapsTo_apexMap {i : Fin 4} (hi : ring = true ∨ i ≠ 0) :
    MapsTo (apexMap i) (Net.box (apexWidth' i) (apexHeight' i))
      (ball (centre i) (discRadius ring i)) := by
  rintro z ⟨h0, h1⟩
  rw [mem_ball, apexMap, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    sqrt_lt' (discRadius_mem ring i).1, centre_apply]
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h31 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h32 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  fin_cases i
  all_goals
    simp [apexWidth', apexHeight', toDisc, place, rise, discRadius, Real.dist_eq, sq_abs]
      at a0 a1 b0 b1 hi ⊢
  · subst hi
    have hx : z 0 ^ 2 ≤ 9 / 25 := by nlinarith
    simp
    nlinarith [mul_le_mul hx hx (sq_nonneg (z 0)) (by norm_num), sq_nonneg (z 0)]
  · have hx : z 0 ^ 2 ≤ 9 / 25 := by nlinarith
    nlinarith [mul_le_mul hx hx (sq_nonneg (z 0)) (by norm_num)]
  all_goals
    have hx : z 0 ^ 2 ≤ 1 / 25 := by nlinarith
    have hm : -(7 / 20) ≤ √3 * z 0 ∧ √3 * z 0 ≤ 7 / 20 := by constructor <;> nlinarith
    nlinarith [sq_nonneg (z 0), mul_self_le_mul_self (abs_nonneg _)
      (abs_le.2 (⟨by linarith, by linarith [sq_nonneg (z 0)]⟩ :
        -(2 / 5 : ℝ) ≤ -z 1 - √3 * z 0 - z 0 ^ 2 / 2 ∧
          -z 1 - √3 * z 0 - z 0 ^ 2 / 2 ≤ 2 / 5)),
      abs_mul_abs_self (-z 1 - √3 * z 0 - z 0 ^ 2 / 2)]

theorem apexInv_windowRay (i : Fin 4) (j : ℕ) (ρ : ℝ) :
    apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)) = rise i •
        (windowRay ring i j ρ - place i) :=
  rfl

/-- The height above a site along a ray, in the coordinates of the site. -/
theorem apexInv_one_mono (i : Fin 4) (j : ℕ) :
    StrictMonoOn (fun d => rise i * (height (sin (vertexAngle i + raySign j * d)) - place i 1))
      (Icc 0 (discWidth ring i)) := fun a ha b hb hab => by
  have := strictMonoOn_rise_height ring i j ha hb hab
  simp only [mul_sub]
  linarith

theorem rise_mul_slotHeight {i : Fin 4} (hi : ring = true ∨ i ≠ 0) (j : ℕ) :
    rise i * (slotHeight ring i j - place i 1) = apexHeight i := by
  fin_cases i <;> simp [rise, slotHeight, place, apexHeight] at hi ⊢
  · subst hi
    simp
    norm_num
  all_goals norm_num

/-- A straight ray has its slot at the height of the rectangle. -/
theorem slotRadius_exit {i : Fin 4} (hi : ring = true ∨ i ≠ 0) {j : ℕ} (h : IsExit ring i j) :
    slotRadius ring i j = apexHeight i ∧ rise i = 1 := by
  have hrise : rise i = 1 := by rcases h.1 with rfl | ⟨-, rfl⟩ <;> simp [rise]
  rw [slotRadius, if_pos h, ← rise_mul_slotHeight ring hi j, hrise, one_mul]
  exact ⟨rfl, rfl⟩

/-- Up to the slot a ray stays over the rectangle. -/
theorem abs_sub_place_lt {i : Fin 4} (hi : ring = true ∨ i ≠ 0) {j : ℕ} {d : ℝ}
    (hd : d ∈ Icc 0 (slotWidth ring i j)) :
    |2 * cos (vertexAngle i + raySign j * d) - place i 0| < apexWidth i := by
  obtain ⟨hw0, hw1⟩ := slotWidth_mem ring i j
  have hd' : d ∈ Icc 0 (discWidth ring i) := ⟨hd.1, hd.2.trans hw1.le⟩
  have hlt : d < π / 6 := hd'.2.trans_lt (discWidth_lt_pi_div_six ring hi)
  have hY := (apexInv_one_mono ring i j).monotoneOn hd' ⟨hw0.le, hw1.le⟩ hd.2
  have hslot : vertexAngle i + raySign j * slotWidth ring i j = slotTime ring i j := by
    rw [slotWidth, ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel]
  simp only [hslot] at hY
  rw [← loop_one_apply (slotTime ring i j), loop_slotTime_one ring, rise_mul_slotHeight ring hi]
      at hY
  set t := vertexAngle i + raySign j * d with ht
  have hsq := sin_sq_add_cos_sq t
  have h31 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h32 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hI : t ∈ Ioo (vertexAngle i - π / 6) (vertexAngle i + π / 6) := by
    rcases (show raySign j = -1 ∨ raySign j = 1 by
      unfold raySign; split_ifs <;> simp) with e | e <;>
      constructor <;> simp only [ht, e] <;> linarith [hd.1]
  have hpi := pi_pos
  rw [abs_lt]
  fin_cases i
  all_goals simp [rise, place, apexHeight, apexWidth, height, vertexAngle] at hY hI ⊢
  · have hs : sin t < -(1 / 2) := by
      rw [← sin_pi_div_six, ← sin_neg]
      rcases le_total (-(π / 2)) t with h | h
      · exact sin_lt_sin_of_lt_of_le_pi_div_two h (by linarith) (by linarith [hI.2])
      · rw [← sin_neg_pi_sub t]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hI.1])
    have h96 : sin t ≤ -(24 / 25) := by nlinarith [neg_one_le_sin t]
    constructor <;> nlinarith
  · have hs : 1 / 2 < sin t := by
      rw [← sin_pi_div_six]
      rcases le_total t (π / 2) with h | h
      · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h (by linarith [hI.1])
      · rw [← sin_pi_sub t]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hI.2])
    have h96 : 24 / 25 ≤ sin t := by nlinarith [sin_le_one t]
    constructor <;> nlinarith
  · have hc : cos t ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by linarith [hI.1]) (by linarith [hI.2])
    have h2 : 2 / 5 ≤ sin t ∧ sin t ≤ 3 / 5 := by constructor <;> nlinarith
    constructor <;> nlinarith
  · have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have h2 : 2 / 5 ≤ sin t ∧ sin t ≤ 3 / 5 := by constructor <;> nlinarith
    constructor <;> nlinarith

/-- **Up to the slot a ray runs inside the rectangle**, which it meets there at the upper side. -/
theorem apex_before {i : Fin 4} (hi : ring = true ∨ i ≠ 0) {j : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (slotRadius ring i j)) :
    |apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)) 0| < apexWidth i ∧
      (ρ < slotRadius ring i j →
        |apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)) 1| < apexHeight i) ∧
      (ρ = slotRadius ring i j →
        apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)) 1 = apexHeight i) := by
  rw [apexInv_windowRay ring]
  by_cases hj : IsExit ring i j
  · obtain ⟨hr, hrise⟩ := slotRadius_exit ring hi hj
    rw [windowRay_exit ring hj, hr] at *
    have hx : place i 0 = 0 := by rcases hj.1 with rfl | ⟨-, rfl⟩ <;> simp [place]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · simpa [hx, hrise] using (apex_pos i).1
    · simp [hrise, abs_of_nonneg hρ.1, h]
    · simp [hrise, h]
  set d := 2 * arcsin (ρ / 4) with hd
  have hρd : ρ ∈ Icc 0 (discRadius ring i) := ⟨hρ.1, hρ.2.trans (slotRadius_mem ring i j).2.le⟩
  rw [windowRay_eq_loop ring hj (abs_le_four ring hρd), rayTime, ← hd]
  obtain ⟨hw0, hw1⟩ := slotWidth_mem ring i j
  have hdw : d ∈ Icc 0 (slotWidth ring i j) := by
    rcases hρ.2.lt_or_eq with h | h
    · exact Ico_subset_Icc_self (two_arcsin_lt_slotWidth ring hj ⟨hρ.1, h⟩)
    · rw [hd, h, two_arcsin_slotRadius ring hj]
      exact ⟨hw0.le, le_rfl⟩
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, loop_zero_apply, loop_one_apply,
    abs_mul]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [show |rise i| = 1 by fin_cases i <;> simp [rise], one_mul]
    exact abs_sub_place_lt ring hi hdw
  · have hdlt : d < slotWidth ring i j := (two_arcsin_lt_slotWidth ring hj ⟨hρ.1, h⟩).2
    have hd' : d ∈ Icc 0 (discWidth ring i) := ⟨hdw.1, hdw.2.trans hw1.le⟩
    have h2 := apexInv_one_mono ring i j hd' ⟨hw0.le, hw1.le⟩ hdlt
    have h1 := (apexInv_one_mono ring i j).monotoneOn (left_mem_Icc.2 (discWidth_pos ring i).le)
        hd' hdw.1
    clear_value d
    simp only [mul_zero, add_zero] at h1 h2
    rw [← loop_one_apply (vertexAngle i), loop_vertexAngle, sub_self, mul_zero] at h1
    rw [slotWidth, ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel,
      ← loop_one_apply (slotTime ring i j), loop_slotTime_one ring, rise_mul_slotHeight ring hi]
      at h2
    rw [← abs_mul, abs_of_nonneg h1]
    exact h2
  · rw [hd, h, two_arcsin_slotRadius ring hj, slotWidth, ← mul_assoc, raySign_mul_self, one_mul,
      add_sub_cancel, ← loop_one_apply, loop_slotTime_one ring, rise_mul_slotHeight ring hi]

/-- **Beyond the slot a ray runs above the rectangle.** -/
theorem apex_after {i : Fin 4} (hi : ring = true ∨ i ≠ 0) {j : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Ioc (slotRadius ring i j) (discRadius ring i)) :
    apexHeight i < apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)) 1 := by
  rw [apexInv_windowRay ring]
  by_cases hj : IsExit ring i j
  · obtain ⟨hr, hrise⟩ := slotRadius_exit ring hi hj
    rw [hr] at hρ
    rw [windowRay_exit ring hj]
    simp [hrise]
    exact hρ.1
  obtain ⟨hw0, hw1⟩ := slotWidth_mem ring i j
  have hd := slotWidth_lt_two_arcsin ring hj hρ
  rw [windowRay_eq_loop ring hj
      (abs_le_four ring ⟨((slotRadius_mem ring i j).1.trans hρ.1).le, hρ.2⟩), rayTime]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, loop_one_apply]
  have h2 := apexInv_one_mono ring i j ⟨hw0.le, hw1.le⟩ ⟨(hw0.trans hd.1).le, hd.2⟩ hd.1
  simp only at h2
  rwa [show vertexAngle i + raySign j * slotWidth ring i j = slotTime ring i j by
      rw [slotWidth, ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel],
    ← loop_one_apply (slotTime ring i j), loop_slotTime_one ring, rise_mul_slotHeight ring hi] at h2

end DefectTQFT.FRS.CapPiece

end
