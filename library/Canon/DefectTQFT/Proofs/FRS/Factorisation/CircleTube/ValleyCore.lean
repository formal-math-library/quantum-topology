/-
The core of the new tube in the drawing with a valley.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyPlaces

/-!
# The core in the drawing with a valley

At the middle of the arc the core is turned into a vertical by a quarter turn, and the shear
raises it towards both poles.  The rise outweighs the turn, so the height grows along the core
from the middle to the upper pole; the place moves one way.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.middleTurnAngle ε`: the angle of the turn at the middle.
* `DefectTQFT.FRS.Horseshoe.middleStep ε`: how far aside a point of the core is drawn.
* `DefectTQFT.FRS.Horseshoe.middleLift ε`: how high.

## Main results

* `DefectTQFT.FRS.Horseshoe.valleyPull_middle`: the pull at the middle of the core.
* `DefectTQFT.FRS.Horseshoe.valleyPull_middleSquare`: the pull of a small square there.
* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_middleStep`,
  `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_middleLift`: the signs of the velocity.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε : ℝ}

/-! ### The rise along the core -/

theorem flatAbs_of_abs_le {b v : ℝ} (hb : 0 < b) (hv : |v| ≤ b) : flatAbs b v = 0 := by
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have h : ∀ w, w ≤ b → smoothTransition (w / b - 1) = 0 := fun w hw =>
    smoothTransition.zero_of_nonpos (by linarith [(div_le_one hb).2 hw])
  rw [flatAbs, h v v2, h (-v) (by linarith), sub_zero, mul_zero]

theorem flatAbs_neg (b v : ℝ) : flatAbs b (-v) = flatAbs b v := by
  simp only [flatAbs, neg_neg]
  ring

/-- At the middle the rise is `ε / 4`. -/
theorem valleyShift_middle (hε : 0 < ε) {u : ℝ} (hu : |u - π / 2| ≤ ε / 960) :
    valleyShift ε u = ε / 4 := by
  have h : |cos u| ≤ ε / 960 := by
    have := abs_sin_le_abs (x := π / 2 - u)
    rw [sin_pi_div_two_sub] at this
    exact this.trans (by rwa [abs_sub_comm])
  simp [valleyShift, flatAbs_of_abs_le (show 0 < ε / 960 by positivity) h]

/-- The rise is the same on both sides of the middle. -/
theorem valleyShift_middle_neg (ε D : ℝ) :
    valleyShift ε (π / 2 + -D) = valleyShift ε (π / 2 + D) := by
  have e : cos (π / 2 + -D) = -cos (π / 2 + D) := by
    rw [cos_add, cos_add, sin_neg, cos_neg, cos_pi_div_two]
    ring
  simp only [valleyShift, e, flatAbs_neg]

/-- The rise grows from the middle to the upper pole, strictly off the middle, and at least as fast
as `5` near it. -/
theorem exists_hasDerivAt_valleyShift (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {D : ℝ}
    (hD : D ∈ Icc 0 (π / 2)) :
    ∃ d, HasDerivAt (fun D => valleyShift ε (π / 2 + D)) d D ∧ 0 ≤ d ∧
      (ε / 960 < sin D → D < π / 2 → 0 < d) ∧
      (D ∈ Icc (ε / 400) (ε / 20) → 5 ≤ d) := by
  have hπ := pi_gt_three
  set b := ε / 960 with hb0
  have hb : 0 < b := by positivity
  set v := sin D
  have hv : 0 ≤ v := sin_nonneg_of_mem_Icc ⟨hD.1, by linarith [hD.2]⟩
  have hcos : 0 ≤ cos D := cos_nonneg_of_mem_Icc ⟨by linarith [hD.1], hD.2⟩
  have hcv : cos (π / 2 + D) = -v := by
    rw [add_comm, cos_add_pi_div_two]
  set G := flatAbs b v with hG
  have hG0 : 0 ≤ G := flatAbs_nonneg hb v
  -- the smooth absolute value near `v`
  obtain ⟨g, hg, hg0, hg1, hg2⟩ : ∃ g, HasDerivAt (flatAbs b) g v ∧ 0 ≤ g ∧ (b < v → 0 < g) ∧
      (2 * b ≤ v → g = 1) := by
    set S := smoothTransition (v / b - 1)
    set T := deriv smoothTransition (v / b - 1)
    have hat : HasDerivAt (fun w => smoothTransition (w / b - 1)) (T * (1 / b)) v :=
      (hasDerivAt_smoothTransition _).comp (h := fun w => w / b - 1) v
        (((hasDerivAt_id' v).div_const b).sub_const 1)
    have hneg : (fun w => smoothTransition (-w / b - 1)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show -b < v by linarith)] with w hw
      exact smoothTransition.zero_of_nonpos
        (by linarith [(div_le_one hb).2 (show -w ≤ b by linarith [mem_Ioi.1 hw])])
    refine ⟨S + v * (T * (1 / b)), (((hasDerivAt_id' v).mul hat).congr_of_eventuallyEq
      (hneg.mono fun w hw => ?_)).congr_deriv (by ring), ?_, fun h => ?_, fun h => ?_⟩
    · simp [flatAbs, hw]
    · exact add_nonneg (smoothTransition.nonneg _) (mul_nonneg hv
        (mul_nonneg (deriv_smoothTransition_nonneg _) (by positivity)))
    · exact add_pos_of_pos_of_nonneg
        (smoothTransition.pos_of_pos (by linarith [(one_lt_div hb).2 h]))
        (mul_nonneg hv (mul_nonneg (deriv_smoothTransition_nonneg _) (by positivity)))
    · have h1 : 1 ≤ v / b - 1 := by linarith [(le_div_iff₀ hb).2 h]
      simp only [S, T, smoothTransition.one_of_one_le h1,
        deriv_smoothTransition_of_one_le h1, zero_mul, mul_zero, add_zero]
  have hd1 : HasDerivAt (fun D => flatAbs b (sin D)) (g * cos D) D :=
    hg.comp (h := sin) D (hasDerivAt_sin D)
  have hne : ε / 4 + G ≠ 0 := by positivity
  have e : (fun D => valleyShift ε (π / 2 + D)) =
      fun D => ε / 4 + 2 * ε * (flatAbs b (sin D) / (ε / 4 + flatAbs b (sin D))) := by
    funext D
    simp only [valleyShift, add_comm (π / 2) D, cos_add_pi_div_two, flatAbs_neg, ← hb0]
  have hd2 := ((hd1.div (hd1.const_add (ε / 4)) hne).const_mul (2 * ε)).const_add (ε / 4)
  have hd : HasDerivAt (fun D => valleyShift ε (π / 2 + D))
      (ε ^ 2 / 2 * (g * cos D) / (ε / 4 + G) ^ 2) D := by
    rw [e]
    exact hd2.congr_deriv (by simp only [← hG, v]; ring)
  refine ⟨_, hd, by positivity, fun h h' => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have := hg1 h
    have : 0 < cos D := cos_pos_of_mem_Ioo ⟨by linarith [hD.1], h'⟩
    positivity
  · have hD0 : 0 < D := by linarith
    have hs1 : v ≤ D := sin_le hD.1
    have hs2 : D - D ^ 3 / 6 < v := sin_gt_sub_cube hD0
    have hsq : D ^ 3 ≤ D / 100 := by
      nlinarith [mul_le_mul_of_nonneg_left (show D ^ 2 ≤ 1 / 100 by nlinarith) hD0.le]
    have h2b : 2 * b ≤ v := by linarith
    have hGv : G = v := by
      rw [hG, flatAbs, smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hb).2 h2b]),
        smoothTransition.zero_of_nonpos (x := -v / b - 1)
          (by linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hv) hb.le]),
        sub_zero, mul_one]
    have hc : 999 / 1000 ≤ cos D := by nlinarith [one_sub_sq_div_two_le_cos (x := D)]
    have hden : (ε / 4 + G) ^ 2 ≤ (3 / 10 * ε) ^ 2 := by
      rw [hGv]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [le_div_iff₀ (by positivity), hg2 h2b, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg ε), sq_nonneg ε]

/-! ### The turn at the middle -/

/-- The angle of the quarter turn at the distance `d` along the core from the middle. -/
def middleTurnAngle (ε d : ℝ) : ℝ :=
  π / 2 * middleRadius (ε / 80) (d ^ 2)

/-- How far aside the point at the distance `d` from the middle is drawn. -/
def middleStep (ε d : ℝ) : ℝ :=
  d * cos (middleTurnAngle ε d)

/-- The height of the point at the distance `d` from the middle. -/
def middleLift (ε d : ℝ) : ℝ :=
  d * sin (middleTurnAngle ε d) + valleyShift ε (π / 2 + middleStep ε d)

theorem middleTurnAngle_mem (ε d : ℝ) : middleTurnAngle ε d ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩

theorem middleTurnAngle_of_le (hε : 0 < ε) {d : ℝ} (hd : |d| ≤ ε / 80) :
    middleTurnAngle ε d = π / 2 := by
  rw [middleTurnAngle, middleRadius_of_le (by positivity) (sq_le_sq' (abs_le.1 hd).1
    (abs_le.1 hd).2), mul_one]

theorem middleTurnAngle_of_ge (hε : 0 < ε) {d : ℝ} (hd : ε / 20 ≤ |d|) :
    middleTurnAngle ε d = 0 := by
  rw [middleTurnAngle, middleRadius_of_ge (by positivity), mul_zero]
  rw [← sq_abs d]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem middleTurnAngle_neg (ε d : ℝ) : middleTurnAngle ε (-d) = middleTurnAngle ε d := by
  rw [middleTurnAngle, middleTurnAngle, neg_sq]

theorem middleStep_neg (ε d : ℝ) : middleStep ε (-d) = -middleStep ε d := by
  rw [middleStep, middleStep, middleTurnAngle_neg, neg_mul]

theorem contDiff_middleTurnAngle (hε : 0 < ε) : ContDiff ℝ ∞ (middleTurnAngle ε) :=
  contDiff_const.mul ((contDiff_middleRadius (by positivity)).comp (contDiff_id.pow 2))

theorem middleStep_le (ε : ℝ) {d : ℝ} (hd : 0 ≤ d) : middleStep ε d ∈ Icc 0 d :=
  ⟨mul_nonneg hd (cos_nonneg_of_mem_Icc
      ⟨by linarith [(middleTurnAngle_mem ε d).1, pi_pos], (middleTurnAngle_mem ε d).2⟩),
    mul_le_of_le_one_right hd (cos_le_one _)⟩

/-- Past the middle the turn fades. -/
theorem exists_hasDerivAt_middleTurnAngle (hε : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∃ a, HasDerivAt (middleTurnAngle ε) a d ∧ a ≤ 0 ∧ -(a * ε) ≤ 84 ∧
      (d ≤ ε / 20 ∨ a = 0) := by
  set r := ε / 80 with hr0
  have hr : 0 < r := by positivity
  have hat : HasDerivAt (fun t => π / 2 * smoothTransition ((4 * r - t) / (3 * r)))
      (π / 2 * (deriv smoothTransition ((4 * r - d) / (3 * r)) * (-1 / (3 * r)))) d :=
    ((hasDerivAt_smoothTransition _).comp (h := fun t => (4 * r - t) / (3 * r)) d
      (((hasDerivAt_id' d).const_sub (4 * r)).div_const (3 * r))).const_mul (π / 2)
  set T := deriv smoothTransition ((4 * r - d) / (3 * r)) with hT
  have hT0 : 0 ≤ T := deriv_smoothTransition_nonneg _
  refine ⟨_, hat.congr_of_eventuallyEq ?_, ?_, ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds hd] with t ht
    rw [middleTurnAngle, middleRadius, ← hr0, sqrt_sq (mem_Ioi.1 ht).le]
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hT0 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by positivity)))
  · have e : -(π / 2 * (T * (-1 / (3 * r))) * ε) = π / 2 * T * (80 / 3) := by
      rw [hr0]
      field_simp
    rw [e]
    nlinarith [mul_le_mul (show π / 2 ≤ 63 / 40 by linarith [pi_lt_d2])
      (deriv_smoothTransition_le_two ((4 * r - d) / (3 * r))) hT0 (by norm_num)]
  · rcases le_or_gt d (ε / 20) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [hT, deriv_smoothTransition_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by rw [hr0]; linarith) (by positivity)), zero_mul, mul_zero]

/-- Past the middle the drawn point moves aside, strictly once the turn begins to fade. -/
theorem exists_hasDerivAt_middleStep (hε : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∃ a, HasDerivAt (middleStep ε) a d ∧ 0 ≤ a ∧ (ε / 80 < d → 0 < a) := by
  obtain ⟨a, ha, a0, -, -⟩ := exists_hasDerivAt_middleTurnAngle hε hd
  obtain ⟨m1, m2⟩ := middleTurnAngle_mem ε d
  have hs := sin_nonneg_of_mem_Icc (x := middleTurnAngle ε d) ⟨m1, by linarith [pi_pos]⟩
  have hc := cos_nonneg_of_mem_Icc (x := middleTurnAngle ε d) ⟨by linarith [pi_pos], m2⟩
  have h1 : 0 ≤ d * (sin (middleTurnAngle ε d) * -a) :=
    mul_nonneg hd.le (mul_nonneg hs (neg_nonneg.2 a0))
  refine ⟨_, (hasDerivAt_id' d).mul ha.cos, by nlinarith, fun h => ?_⟩
  have hlt : middleTurnAngle ε d < π / 2 := by
    refine mul_lt_of_lt_one_right (by positivity) (smoothTransition.lt_one_of_lt_one ?_)
    rw [div_lt_one (by positivity), sqrt_sq hd.le]
    linarith
  nlinarith [cos_pos_of_mem_Ioo (x := middleTurnAngle ε d) ⟨by linarith [pi_pos], hlt⟩]

/-- **Past the middle the core rises.** -/
theorem exists_hasDerivAt_middleLift (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {d : ℝ} (hd : 0 < d)
    (hd1 : d < π / 2) : ∃ a, HasDerivAt (middleLift ε) a d ∧ 0 < a := by
  obtain ⟨a, ha, a0, a1, a2⟩ := exists_hasDerivAt_middleTurnAngle hε hd
  set ψ := middleTurnAngle ε d with hψ
  obtain ⟨m1, m2⟩ := middleTurnAngle_mem ε d
  have hs := sin_nonneg_of_mem_Icc (x := ψ) ⟨m1, by linarith [pi_pos]⟩
  have hc := cos_nonneg_of_mem_Icc (x := ψ) ⟨by linarith [pi_pos], m2⟩
  have hsq := sin_sq_add_cos_sq ψ
  have hst : HasDerivAt (middleStep ε) (cos ψ + d * (-sin ψ * a)) d :=
    ((hasDerivAt_id' d).mul ha.cos).congr_deriv (by rw [one_mul])
  obtain ⟨D0, D1⟩ := middleStep_le ε hd.le
  obtain ⟨c, hcd, c0, c1, c2⟩ :=
    exists_hasDerivAt_valleyShift hε hε1 (D := middleStep ε d) ⟨D0, by linarith⟩
  have hsum : HasDerivAt (middleLift ε)
      (sin ψ + d * (cos ψ * a) + c * (cos ψ + d * (-sin ψ * a))) d :=
    (((hasDerivAt_id' d).mul ha.sin).add (hcd.comp (h := middleStep ε) d hst)).congr_deriv
      (by rw [one_mul])
  refine ⟨_, hsum, ?_⟩
  have h3 : 0 ≤ c * (d * (sin ψ * -a)) :=
    mul_nonneg c0 (mul_nonneg hd.le (mul_nonneg hs (neg_nonneg.2 a0)))
  rcases a2 with hle | rfl
  swap
  · rcases eq_or_lt_of_le hs with hs' | hs'
    · have hψ0 : ψ = 0 := by
        by_contra hne
        exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne m1 (Ne.symm hne))
          (by linarith [pi_pos])).ne hs'
      have hD : middleStep ε d = d := by rw [middleStep, ← hψ, hψ0, cos_zero, mul_one]
      have hge : ε / 80 < d := by
        by_contra hn
        have := middleTurnAngle_of_le hε (d := d) (by rw [abs_of_pos hd]; linarith)
        rw [← hψ, hψ0] at this
        linarith [pi_pos]
      have hsd : ε / 960 < sin d := by
        have h4 : ε / 81 ≤ ε / 80 - (ε / 80) ^ 3 / 6 := by
          nlinarith [mul_nonneg hε.le (sq_nonneg ε), sq_nonneg ε]
        have := sin_gt_sub_cube (show 0 < ε / 80 by positivity)
        linarith [sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hd1.le hge]
      have := c1 (hD.symm ▸ hsd) (hD.symm ▸ hd1)
      rw [hψ0, cos_zero, sin_zero]
      linarith
    · nlinarith [mul_nonneg c0 hc]
  set k := -a
  have hk : d * k ≤ 21 / 5 := by
    calc d * k ≤ ε / 20 * k := mul_le_mul_of_nonneg_right hle (neg_nonneg.2 a0)
      _ = -(a * ε) / 20 := by ring
      _ ≤ 21 / 5 := by linarith
  suffices h : d * cos ψ * k < sin ψ + c * cos ψ by nlinarith
  rcases lt_or_ge (middleStep ε d) (ε / 400) with hsmall | hbig
  · have h1 : d * cos ψ * k ≤ 21 / 100 := by
      calc d * cos ψ * k ≤ ε / 400 * k :=
            mul_le_mul_of_nonneg_right hsmall.le (neg_nonneg.2 a0)
        _ = -(a * ε) / 400 := by ring
        _ ≤ 21 / 100 := by linarith
    rcases lt_or_ge (ε / 80) d with hge | hge
    · have hcs : cos ψ ≤ 1 / 5 := by
        by_contra hn
        have : ε / 400 ≤ d * cos ψ :=
          calc ε / 400 = ε / 80 * (1 / 5) := by ring
            _ ≤ d * cos ψ := mul_le_mul hge.le (not_le.1 hn).le (by norm_num) hd.le
        exact absurd hsmall (not_lt.2 this)
      have : 21 / 100 < sin ψ := by nlinarith
      nlinarith [mul_nonneg c0 hc]
    · rw [hψ, middleTurnAngle_of_le hε (by rwa [abs_of_pos hd]), cos_pi_div_two, sin_pi_div_two]
      linarith
  · have hc5 := c2 ⟨hbig, D1.trans hle⟩
    have hpos : 0 < cos ψ := by
      by_contra hn
      have : middleStep ε d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 hn)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hk hpos.le]

/-- Up to the distance `ε / 80` on both sides the core is drawn as a vertical. -/
theorem middleStep_middleLift_of_le (hε : 0 < ε) {d : ℝ} (hd : |d| ≤ ε / 80) :
    middleStep ε d = 0 ∧ middleLift ε d = d + ε / 4 := by
  have h : middleStep ε d = 0 := by
    rw [middleStep, middleTurnAngle_of_le hε hd, cos_pi_div_two, mul_zero]
  refine ⟨h, ?_⟩
  rw [middleLift, h, middleTurnAngle_of_le hε hd, sin_pi_div_two, mul_one, add_zero,
    valleyShift_middle hε (by rw [sub_self, abs_zero]; positivity)]

theorem contDiff_middleStep (hε : 0 < ε) : ContDiff ℝ ∞ (middleStep ε) :=
  contDiff_id.mul (contDiff_middleTurnAngle hε).cos

/-! ### The pull along the core -/

/-- **The pull at the middle of the core** and across it, within `ε / 16`. -/
theorem valleyPull_middle (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {d s : ℝ} (hd : |d| ≤ 7 / 20)
    (hs : |s| ≤ ε / 16) :
    valleyPull ε (π / 2 + d, 0, s) =
      columnUndo ε (s, π / 2 - middleStep ε d, middleLift ε d) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have e : polesUndo ε (spiralsUndo (tubeUndo (π / 2 + d, 0, s))) = (s, π / 2 - d, 0) := by
    have e1 : tubeUndo (π / 2 + d, 0, s) = (s, π / 2 - d, 0) := by
      have hd2 : 6 / 5 ≤ π - (π / 2 + d) := by linarith [pi_gt_d2]
      simp [tubeUndo, planeSpin, tubeTurn_of_ge hd2]
      ring
    rw [e1, spiralsUndo, Function.comp_apply, spiral_of_far _ (c := π) (p := (s, π / 2 - d, 0))
        (by nlinarith), spiral_of_far _ (c := 0) (p := (s, π / 2 - d, 0)) (by nlinarith),
      polesUndo_of_ge hε (by linarith)]
  have et : discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) (s, π / 2 - d, 0) =
      (s, π / 2 - middleStep ε d, d * sin (middleTurnAngle ε d)) := by
    simp only [discTurn, planeSpin, sub_sub_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero,
      neg_mul, cos_neg, sin_neg, mul_zero, middleStep, middleTurnAngle]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  simp only [valleyPull, Function.comp_apply, e, et]
  obtain ⟨hstep, hlift⟩ : |middleStep ε d| ≤ |d| ∧ |d * sin (middleTurnAngle ε d)| ≤ ε / 20 := by
    refine ⟨(by
      rw [middleStep, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)), ?_⟩
    rcases le_or_gt |d| (ε / 20) with h | h
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h
    · rw [middleTurnAngle_of_ge hε h.le, sin_zero, mul_zero, abs_zero]
      positivity
  obtain ⟨s1, s2⟩ := abs_le.1 (hstep.trans hd)
  set x := π / 2 - middleStep ε d with hx
  set z := d * sin (middleTurnAngle ε d) with hz
  have hsl : sliceAngle (s, x, z) = π / 2 + middleStep ε d := by
    simp only [sliceAngle, spirals, Function.comp_apply]
    rw [spiral_of_far _ (c := 0) (p := (s, x, 0)) (by nlinarith),
      spiral_of_far _ (c := π) (p := (s, x, 0)) (by nlinarith)]
    rw [hx]
    ring
  have hw : valleyWeight ε (s, x, z) = valleyShift ε (π / 2 + middleStep ε d) := by
    rw [valleyWeight, lowerWeight_div_of_ge hε (show -(ε / 16) ≤ s from h1),
      shearCutoff_eq_one hε (hs.trans (by linarith)) ⟨by linarith, by linarith⟩
        (hlift.trans (by linarith)), hsl]
    ring
  have hsum : 0 ≤ z + valleyShift ε (π / 2 + middleStep ε d) := by
    linarith [valleyShift_ge hε (π / 2 + middleStep ε d), (abs_le.1 hlift).1]
  simp only [valleyShear, hw, bendUndo, lowerWeight_div_of_ge hε h1,
    mul_zero, zero_mul, add_zero,
    cubeDepth_of_nonneg (div_nonneg hsum hε.le), middleLift, ← hz]

/-- A small square across the middle of the core becomes upright. -/
theorem valleyPull_middleSquare (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {d a : ℝ}
    (hd : |d| ≤ ε / 960) (ha : |a| ≤ ε / 960) :
    valleyPull ε (π / 2 + d, a, 0) = columnUndo ε (0, π / 2 + a, d + ε / 4) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have e : polesUndo ε (spiralsUndo (tubeUndo (π / 2 + d, a, 0))) = (0, π / 2 - d, a) := by
    have e1 : tubeUndo (π / 2 + d, a, 0) = (0, π / 2 - d, a) := by
      have h : tubeTurn (π - (π / 2 + d)) = 0 := tubeTurn_of_ge (by linarith)
      simp only [tubeUndo, h, planeSpin, neg_zero, cos_zero, sin_zero]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    rw [e1, spiralsUndo, Function.comp_apply, spiral_of_far _ (c := π) (p := (0, π / 2 - d, a))
        (by nlinarith), spiral_of_far _ (c := 0) (p := (0, π / 2 - d, a)) (by nlinarith),
      polesUndo_of_ge hε (by linarith)]
  have et : discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) (0, π / 2 - d, a) =
      (0, π / 2 + a, d) := by
    simp only [discTurn, planeSpin, sub_sub_cancel_left, neg_sq,
      middleRadius_of_le (show 0 < ε / 80 by positivity)
        (show d ^ 2 + a ^ 2 ≤ (ε / 80) ^ 2 by nlinarith), mul_one, cos_neg, sin_neg,
      cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  simp only [valleyPull, Function.comp_apply, e, et]
  have hsl : sliceAngle (0, π / 2 + a, d) = π / 2 - a := by
    simp only [sliceAngle, spirals, Function.comp_apply]
    rw [spiral_of_far _ (c := 0) (p := (0, π / 2 + a, 0)) (by nlinarith),
      spiral_of_far _ (c := π) (p := (0, π / 2 + a, 0)) (by nlinarith)]
    ring
  have hw : valleyWeight ε (0, π / 2 + a, d) = ε / 4 := by
    rw [valleyWeight, lowerWeight_div_of_ge hε (by show -(ε / 16) ≤ (0 : ℝ); linarith),
      shearCutoff_eq_one hε (by norm_num) ⟨by linarith, by linarith⟩
        (hd.trans (by linarith)), hsl, valleyShift]
    rw [show cos (π / 2 - a) = sin a from cos_pi_div_two_sub a]
    rcases le_or_gt |sin a| (ε / 960) with h | h
    · simp [flatAbs_of_abs_le (show 0 < ε / 960 by positivity) h]
    · exfalso
      linarith [(abs_sin_le_abs (x := a)).trans ha]
  have hsum : 0 ≤ (d + ε / 4) / ε := div_nonneg (by linarith) hε.le
  simp only [valleyShear, hw, bendUndo, lowerWeight_div_of_ge hε
    (show -(ε / 16) ≤ (0 : ℝ) by linarith), mul_zero, zero_mul, add_zero,
    cubeDepth_of_nonneg hsum]

end DefectTQFT.FRS.Horseshoe

end
