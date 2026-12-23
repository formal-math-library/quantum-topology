/-
The height of the bent arc in the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArcRates

/-!
# The height of the pulled arc

The height rises towards falling abscissa before the middle turn and from where the place stands
still: up to the turn the rise along the core does it, and near the upper pole the bend of the
upper side.  The arc is under the core before the middle turn and over all of it after.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.arcPulled_height`, `DefectTQFT.FRS.Horseshoe.arcPulled_side`.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-- The rate of the rise of the upper side: that of the rise farther than `√(9/50)` from the upper
pole, more than `9 R v / 10` at the distance `v ≤ 7/20` from it. -/
theorem exists_hasDerivAt_archShift (hR : 0 < R) (u : ℝ) :
    ∃ g, HasDerivAt (archShift R) g u ∧
      (9 / 50 ≤ (π - u) ^ 2 → g = 16 * R / cosh (2 * u) ^ 2 + R / 100) ∧
      (|π - u| ≤ 7 / 20 → 9 / 10 * R * (π - u) + R / 100 ≤ g) := by
  have hr := (hasDerivAt_riseShift R u).congr_deriv
    (show _ = 16 * R / cosh (2 * u) ^ 2 + R / 100 by ring)
  set v := π - u with hv
  have hv2 : HasDerivAt (fun u => (π - u) ^ 2) (-2 * v) u :=
    (((hasDerivAt_id u).const_sub π).pow 2).congr_deriv (by simp [hv])
  have hb := hv2.mul ((hasDerivAt_smoothTransition _).comp u
    ((hv2.const_sub (9 / 50)).const_mul (20 : ℝ)))
  refine ⟨_, hr.sub (hb.const_mul (9 * R / 20)), fun h => ?_, fun h => ?_⟩
  · simp only [Function.comp_apply, ← hv]
    rw [smoothTransition.zero_of_nonpos (by linarith), deriv_smoothTransition_of_nonpos
      (by linarith)]
    ring
  · have hq : v ^ 2 ≤ 49 / 400 := by nlinarith [sq_abs v, abs_nonneg v]
    simp only [Function.comp_apply, ← hv]
    rw [smoothTransition.one_of_one_le (by linarith), deriv_smoothTransition_of_one_le
      (by linarith)]
    have : 0 ≤ 16 * R / cosh (2 * u) ^ 2 := by positivity
    linarith

theorem exists_hasDerivAt_tubeTurn (v : ℝ) : ∃ d ≤ 0, HasDerivAt tubeTurn d v := by
  refine ⟨π * (deriv smoothTransition ((6 / 5 - v) * (5 / 2)) * (-1 * (5 / 2))), ?_,
    ((hasDerivAt_smoothTransition _).comp v
      (((hasDerivAt_id v).const_sub (6 / 5)).mul_const (5 / 2))).const_mul π⟩
  exact mul_nonpos_of_nonneg_of_nonpos pi_pos.le
    (mul_nonpos_of_nonneg_of_nonpos (deriv_smoothTransition_nonneg _) (by norm_num))

/-- The rate of the height between the lines. -/
theorem hasDerivAt_arcPulled_height (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : |x| < ε / 32) {u' a' θ' g : ℝ}
    (hA : HasDerivAt (arcPlace R) (u', a', 0) x)
    (hθ : HasDerivAt tubeTurn θ' (π - (arcPlace R x).1))
    (hg : HasDerivAt (archShift R) g (arcPlace R x).1) :
    HasDerivAt (fun x => (arcPulled ε R x).2.2)
      ((a' * cos (tubeTurn (π - (arcPlace R x).1)) +
        (arcPlace R x).2.1 * sin (tubeTurn (π - (arcPlace R x).1)) * θ' * u' + g * u') /
          (50 * ε)) x := by
  have f1 : HasDerivAt (fun x => (arcPlace R x).1) u' x := hA.fst
  have f2 : HasDerivAt (fun x => (arcPlace R x).2.1) a' x := hA.snd.fst
  have fθ : HasDerivAt (fun x => tubeTurn (π - (arcPlace R x).1)) (θ' * -u') x :=
    HasDerivAt.comp (h₂ := tubeTurn) (h := fun x => π - (arcPlace R x).1) x hθ (f1.const_sub π)
  refine ((((((f2.mul fθ.cos).add_const (ε / 4)).add (hg.comp x f1)).div_const
    (50 * ε)).add_const (1 / 2)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds hx] with y hy
  rw [arcPulled_formula hε hε1 hR hRε (le_of_lt hy), columnUndo_mk]
  rfl

/-- The height of the two lines beside the arc. -/
theorem arcPulled_lineHeight (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {x : ℝ}
    (hx : 4 / 5 * R ≤ |x|) :
    (arcPulled ε R x).2.2 = columnLevel ε (|x| * (if x ≤ 0 then 1 else -1) +
      shearWeight ε R (0, if x ≤ 0 then 0 else π, |x| * (if x ≤ 0 then 1 else -1))) := by
  have hπ := pi_gt_three
  rcases le_or_gt x 0 with h | h
  · rw [if_pos h, if_pos h, abs_of_nonpos h, mul_one]
    rw [abs_of_nonpos h] at hx
    simp only [arcPulled, (arcPlace_of_ge hR (le_neg.1 hx)).1, risingPull, Function.comp_apply]
    rw [polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ (by norm_num), sub_self]
    simp only [risingShear, bendUndo, zero_mul, add_zero, columnUndo_mk]
  · rw [if_neg h.not_ge, if_neg h.not_ge, abs_of_pos h, mul_neg, mul_one]
    rw [abs_of_pos h] at hx
    simp only [arcPulled, (arcPlace_of_le hR hx).1, risingPull, Function.comp_apply]
    rw [polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ (by norm_num)]
    simp only [risingShear, bendUndo, zero_mul, add_zero, columnUndo_mk]

/-- On the two lines the height falls with the abscissa. -/
theorem deriv_arcPulled_line_neg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : 4 / 5 * R < |x|) :
    deriv (fun x => (arcPulled ε R x).2.2) x < 0 := by
  set c : ℝ := if x ≤ 0 then 0 else π with hc
  have hev : (fun y => (arcPulled ε R y).2.2) =ᶠ[𝓝 x]
      fun y => columnLevel ε (-y + shearWeight ε R (0, c, -y)) := by
    rcases le_or_gt x 0 with h | h
    · rw [abs_of_nonpos h] at hx
      filter_upwards [Iio_mem_nhds (show x < -(4 / 5 * R) by linarith)] with y hy
      have hy0 : y ≤ 0 := (mem_Iio.1 hy).le.trans (by linarith)
      rw [arcPulled_lineHeight hε hε1 hR
        (by rw [abs_of_nonpos hy0]; linarith [mem_Iio.1 hy]), if_pos hy0, if_pos hy0,
        abs_of_nonpos hy0, mul_one, hc, if_pos h]
    · rw [abs_of_pos h] at hx
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy0 : 0 < y := (by positivity : (0 : ℝ) < 4 / 5 * R).trans hy
      rw [arcPulled_lineHeight hε hε1 hR (by rw [abs_of_pos hy0]; exact (mem_Ioi.1 hy).le),
        if_neg hy0.not_ge, if_neg hy0.not_ge, abs_of_pos hy0, mul_neg, mul_one, hc,
        if_neg h.not_ge]
  have hF : HasFDerivAt (shearWeight ε R) (fderiv ℝ (shearWeight ε R) (0, c, -x)) (0, c, -x) :=
    (contDiff_shearWeight.differentiable (by simp) _).hasFDerivAt
  have hcur : HasDerivAt (fun y : ℝ => ((0 : ℝ), c, -y)) (0, 0, -1) x :=
    (hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_const x c).prodMk (hasDerivAt_id x).neg)
  have hw := ((((hasDerivAt_id x).neg.add (hF.comp_hasDerivAt x hcur)).div_const
    (50 * ε)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq hev
  rw [hw.deriv, show ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) = -(0, 0, 1) by simp, map_neg]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  linarith [(abs_lt.1 (abs_fderiv_shearWeight_lt hε hR (by linarith) (0, c, -x))).1]

/-! ### The angle along the arc -/

theorem neg_arcPlace_snd_pos (hR : 0 < R) (x : ℝ) : 0 < -(arcPlace R x).2.1 := by
  simp only [arcPlace, neg_neg]
  exact (le_norm_bendLine hR x).trans_lt' (by positivity)

/-- In the middle of the arc the radius stands still. -/
theorem arcRate_middle (hR : 0 < R) {x u' a' : ℝ} (hx : |x| ≤ 3 / 5 * R)
    (hA : HasDerivAt (arcPlace R) (u', a', 0) x) : a' = 0 := by
  have f2 : HasDerivAt (fun x => (arcPlace R x).2.1) a' x := hA.snd.fst
  refine IsLocalMin.hasDerivAt_eq_zero ?_ f2
  filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds
    (show |x| < 4 / 5 * R by linarith)] with y hy
  rw [(arcPlace_middle hR hx).1]
  dsimp only
  linarith [(neg_arcPlace_snd_mem hR (le_of_lt hy)).2]

/-- The angle is farther than `7/10` from the upper pole before the middle turn. -/
theorem seven_tenths_lt (hR : 0 < R) {x : ℝ} (hx : -(3 / 5 * R) ≤ x) :
    7 / 10 < π - (arcPlace R x).1 := by
  have hm := (antitone_arcPlace_fst hR) hx
  refine lt_of_lt_of_le ?_ (sub_le_sub_left hm π)
  have he : |-(3 / 5 * R)| ≤ 3 / 5 * R := by rw [abs_neg, abs_of_pos]; positivity
  dsimp only
  rw [(arcPlace_middle hR he).1]
  dsimp only
  rw [show -(3 / 5 * R) / R = -(3 / 5) by field_simp, arccos_neg, sub_sub_cancel]
  by_contra h
  have h7 := one_sub_sq_div_two_le_cos (x := (7 / 10 : ℝ))
  have h8 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg (3 / 5)) (by linarith [pi_gt_three])
    (not_lt.1 h)
  rw [cos_arccos (by norm_num) (by norm_num)] at h8
  linarith

/-- Before the middle turn the height falls with the abscissa. -/
theorem heightRate_neg_of_ge (hR : 0 < R) {x u' a' θ' g : ℝ}
    (hx : x ∈ Icc (-(3 / 5 * R)) (4 / 5 * R)) (hA : HasDerivAt (arcPlace R) (u', a', 0) x)
    (hu' : u' ≤ 0) (hu'' : FRS.bendCutoff (x / R) ≠ 0 → u' < 0) (hθ : θ' ≤ 0)
    (hid : -a' * cos (arcPlace R x).1 + (arcPlace R x).2.1 * sin (arcPlace R x).1 * u' = 1)
    (hg : g = 16 * R / cosh (2 * (arcPlace R x).1) ^ 2 + R / 100) :
    a' * cos (tubeTurn (π - (arcPlace R x).1)) +
      (arcPlace R x).2.1 * sin (tubeTurn (π - (arcPlace R x).1)) * θ' * u' + g * u' < 0 := by
  have hπ := pi_gt_three
  set u := (arcPlace R x).1 with hudef
  set a := (arcPlace R x).2.1 with hadef
  have ha : 0 < -a := neg_arcPlace_snd_pos hR x
  have hs := sin_nonneg_of_mem_Icc (tubeTurn_mem (π - u))
  have hg0 : 0 < g := by rw [hg]; positivity
  rcases le_or_gt x (3 / 5 * R) with h | h
  · have hx' : |x| ≤ 3 / 5 * R := abs_le.2 ⟨hx.1, h⟩
    have hneg : u' < 0 := hu'' (by
      rw [FRS.bendCutoff_of_abs_le (by rwa [abs_div, abs_of_pos hR, div_le_iff₀ hR])]
      exact one_ne_zero)
    rw [arcRate_middle hR hx' hA, zero_mul, zero_add]
    have h0 : 0 ≤ a * sin (tubeTurn (π - u)) * θ' :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs) hθ
    nlinarith
  -- beside the lower line the rise is steep
  obtain ⟨hc, hsn⟩ := arcPlace_coords R x
  rw [← hudef, ← hadef] at hc hsn
  have hx8 : |x| ≤ 4 / 5 * R := abs_le.2 ⟨by linarith, hx.2⟩
  have hn := neg_arcPlace_snd_mem hR hx8
  rw [← hadef] at hn
  have hu0 := arcPlace_fst_mem hR x
  rw [← hudef] at hu0
  have hcu : 3 / 5 ≤ cos u := by
    by_contra hcon
    nlinarith [hn.2, mul_lt_mul_of_pos_left (not_le.1 hcon) ha]
  have hsu : sin u ≤ 4 / 5 := by nlinarith [sin_sq_add_cos_sq u, sin_nonneg_of_mem_Icc hu0]
  have hu94 : u ≤ 47 / 50 := by
    by_contra hcon
    have h1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) hu0.2 (le_of_not_ge hcon)
    have h2 := (abs_le.1 (cos_bound (x := (47 / 50 : ℝ)) (by norm_num))).2
    norm_num at h2
    linarith
  have hv : 6 / 5 ≤ π - u := by linarith
  rw [tubeTurn_of_ge hv, cos_zero, sin_zero, mul_zero, zero_mul, zero_mul, add_zero, mul_one]
  have hcosh : cosh (2 * u) ^ 2 ≤ 12 := by
    have h1 : cosh (2 * u) ≤ cosh (47 / 25) :=
      cosh_le_cosh.2 (by rw [abs_of_nonneg (by linarith [hu0.1]), abs_of_pos] <;> linarith)
    have h2 : exp (47 / 100) ≤ 1601 / 1000 := by
      refine (exp_bound' (n := 4) (by norm_num) (by norm_num) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : exp (47 / 25) ≤ (1601 / 1000) ^ 4 := by
      rw [show (47 / 25 : ℝ) = (4 : ℕ) * (47 / 100) by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le h2 4
    have h4 : exp (-(47 / 25)) ≤ 1 / 4 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 47 / 25 by norm_num)
      norm_num at this ⊢
      linarith
    have h5 : cosh (2 * u) ≤ 173 / 50 := by
      rw [cosh_eq (47 / 25)] at h1
      norm_num at h3
      linarith
    nlinarith [cosh_pos (2 * u)]
  have hge : -a * sin u ≤ g * cos u := by
    have h1 : 4 / 3 * R ≤ g := by
      rw [hg]
      have h1 : 16 * R / 12 ≤ 16 * R / cosh (2 * u) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcosh
      linarith
    calc -a * sin u ≤ R * (4 / 5) :=
          mul_le_mul hn.2 hsu (sin_nonneg_of_mem_Icc hu0) hR.le
      _ = 4 / 3 * R * (3 / 5) := by ring
      _ ≤ g * cos u := mul_le_mul h1 hcu (by norm_num) hg0.le
  by_contra hcon
  nlinarith [mul_nonneg (not_lt.1 hcon) (show 0 ≤ cos u by linarith),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hge) hu']

/-- From where the place stands still the height falls with the abscissa, as the upper side bends
down there. -/
theorem heightRate_neg_of_le (hR : 0 < R) {x u' a' θ' g : ℝ}
    (hx : x ∈ Icc (-(4 / 5 * R)) 0) (hv : π - (arcPlace R x).1 ≤ 7 / 20) (hu' : u' ≤ 0)
    (hid : -a' * cos (arcPlace R x).1 + (arcPlace R x).2.1 * sin (arcPlace R x).1 * u' = 1)
    (hg : 9 / 10 * R * (π - (arcPlace R x).1) + R / 100 ≤ g) :
    a' * cos (tubeTurn (π - (arcPlace R x).1)) +
      (arcPlace R x).2.1 * sin (tubeTurn (π - (arcPlace R x).1)) * θ' * u' + g * u' < 0 := by
  have hπ := pi_gt_three
  obtain ⟨hc, hsn⟩ := arcPlace_coords R x
  have hu0 := arcPlace_fst_mem hR x
  set u := (arcPlace R x).1 with hudef
  set a := (arcPlace R x).2.1 with hadef
  rw [tubeTurn_of_le (by linarith), cos_pi, sin_pi, mul_zero, zero_mul, zero_mul, add_zero,
    mul_neg_one]
  set v := π - u with hvdef
  have hv0 : 0 ≤ v := by linarith [hu0.2]
  have hcv : cos u = -cos v := by rw [hvdef, cos_pi_sub, neg_neg]
  have hsv : sin u = sin v := by rw [hvdef, sin_pi_sub]
  have hc0 : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith)
  rw [hcv, hsv] at hid
  rw [hcv] at hc
  have hpoly : 4 / 5 * sin v ≤ (9 / 10 * v + 1 / 100) * cos v ^ 2 := by
    have h1 : 1 - v ^ 2 ≤ cos v ^ 2 := by
      nlinarith [sin_sq_add_cos_sq v, sin_le hv0]
    have h2 : 4 / 5 * v ≤ (9 / 10 * v + 1 / 100) * (1 - v ^ 2) := by
      nlinarith [mul_nonneg hv0 (sub_nonneg.2 hv), mul_nonneg (mul_nonneg hv0 hv0) hv0]
    nlinarith [sin_le hv0]
  have hge : -a * sin v ≤ g * cos v := by
    refine le_of_mul_le_mul_right ?_ hc0
    calc -a * sin v * cos v = -x * sin v := by linear_combination -sin v * hc
      _ ≤ 4 / 5 * R * sin v := mul_le_mul_of_nonneg_right (by linarith [hx.1]) hs0
      _ ≤ R * ((9 / 10 * v + 1 / 100) * cos v ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hpoly hR.le]
      _ ≤ g * cos v * cos v := by
        nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (cos v))]
  by_contra hcon
  nlinarith [mul_nonneg (not_lt.1 hcon) hc0.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hge) hu']

/-- Its height rises towards falling `x` before the turn at `-3 R / 5` and from where the place
stands still. -/
theorem arcPulled_height (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (∀ x ≥ -(3 / 5 * R), deriv (fun x => (arcPulled ε R x).2.2) x < 0) ∧
    ∀ x ≤ (0 : ℝ), π - 7 / 20 ≤ (arcPlace R x).1 →
      deriv (fun x => (arcPulled ε R x).2.2) x < 0 := by
  have key : ∀ x : ℝ, |x| ≤ 4 / 5 * R →
      (-(3 / 5 * R) ≤ x ∨ x ≤ 0 ∧ π - 7 / 20 ≤ (arcPlace R x).1) →
      deriv (fun x => (arcPulled ε R x).2.2) x < 0 := fun x hx hcase => by
    obtain ⟨u', a', hA, hu', hu'', hid⟩ := exists_arcRates hR x
    obtain ⟨θ', hθ0, hθ⟩ := exists_hasDerivAt_tubeTurn (π - (arcPlace R x).1)
    obtain ⟨g, hg, hg1, hg2⟩ := exists_hasDerivAt_archShift hR (arcPlace R x).1
    rw [(hasDerivAt_arcPulled_height hε hε1 hR hRε (hx.trans_lt (by linarith)) hA hθ hg).deriv]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rcases hcase with h | ⟨h, hu⟩
    · exact heightRate_neg_of_ge hR ⟨h, h2⟩ hA hu' hu'' hθ0 hid
        (hg1 (by nlinarith [seven_tenths_lt hR h]))
    · exact heightRate_neg_of_le hR ⟨h1, h⟩ (by linarith) hu' hid
        (hg2 (abs_le.2 ⟨by linarith [(arcPlace_fst_mem hR x).2, pi_gt_three], by linarith⟩))
  refine ⟨fun x hx => ?_, fun x hx hu => ?_⟩ <;>
    rcases le_or_gt |x| (4 / 5 * R) with h | h
  exacts [key x h (.inl hx), deriv_arcPulled_line_neg hε hε1 hR hRε h,
    key x h (.inr ⟨hx, hu⟩), deriv_arcPulled_line_neg hε hε1 hR hRε h]

/-- The rise over the core is at most `8 R` and the rise of the slope up to past the upper pole. -/
theorem peakShift_le (hR : 0 < R) {u : ℝ} (hu : u ≤ π + 1 / 40) :
    peakShift R u ≤ 8032 / 1000 * R := by
  have h1 := (abs_lt.1 (abs_tanh_lt_one (2 * u))).2
  have h2 : 0 ≤ (u - (π - 7 / 10)) * smoothTransition ((u - (π - 7 / 10)) * (20 / 3)) := by
    rcases le_or_gt (u - (π - 7 / 10)) 0 with h | h
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · exact mul_nonneg h.le (smoothTransition.nonneg _)
  rw [peakShift, riseShift]
  nlinarith [pi_lt_d2]

/-- After the middle turn the disc has turned more than a quarter and a bit. -/
theorem cos_tubeTurn_le {v : ℝ} (hv : v ≤ 24 / 25) : cos (tubeTurn v) ≤ -(1 / 5) := by
  have hst : 16 / 25 ≤ smoothTransition ((6 / 5 - v) * (5 / 2)) := by
    refine le_trans ?_ (smoothTransition.monotone (show (3 / 5 : ℝ) ≤ _ by linarith))
    have he : exp (-(1 - 3 / 5 : ℝ)⁻¹) ≤ 9 / 16 * exp (-(3 / 5 : ℝ)⁻¹) := by
      rw [show -(1 - 3 / 5 : ℝ)⁻¹ = -(3 / 5 : ℝ)⁻¹ + -(5 / 6) by norm_num, exp_add,
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num
      linarith [add_one_le_exp (5 / 6 : ℝ)]
    rw [smoothTransition, expNegInvGlue, if_neg (by norm_num), expNegInvGlue,
      if_neg (by norm_num), le_div_iff₀ (by positivity)]
    linarith
  have h1 : 16 / 25 * π ≤ tubeTurn v := by
    rw [tubeTurn, mul_comm]
    exact mul_le_mul_of_nonneg_left hst pi_pos.le
  refine (cos_le_cos_of_nonneg_of_le_pi (by positivity) (tubeTurn_mem v).2 h1).trans ?_
  rw [show 16 / 25 * π = π / 2 + 7 / 50 * π by ring, add_comm, cos_add_pi_div_two]
  have h2 := mul_le_sin (x := 7 / 50 * π) (by positivity) (by linarith [pi_pos])
  have h3 : 2 / π * (7 / 50 * π) = 7 / 25 := by field_simp; norm_num
  linarith

/-- It is under the core before the middle turn, over all of it from `-59 R / 100` on. -/
theorem arcPulled_side (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (∀ x ∈ Icc 0 (4 / 5 * R), (arcPulled ε R x).2.2 <
      (corePulled ε R (arcPlace R x).1).2.2) ∧
    (∀ x ∈ Icc (-(3 / 5 * R)) 0, (arcPulled ε R x).2.2 =
        (corePulled ε R (arcPlace R x).1).2.2 → 1 / 2 < (arcPulled ε R x).1) ∧
    (∀ x ≤ -(59 / 100 * R), ∀ u ∈ Icc (-(25 * ε)) (π + 25 * ε),
      (corePulled ε R u).2.2 < (arcPulled ε R x).2.2) ∧
    ∀ x ≤ ε / 4, x < -(4 / 5 * R) ∨
      (arcPulled ε R x).2.2 ≤ columnLevel ε (ε / 4 + 11 * R) := by
  have hπ := pi_gt_three
  have hsmall : ∀ x, |x| ≤ 4 / 5 * R → |x| ≤ ε / 32 := fun x hx => hx.trans (by linarith)
  have hdiff : ∀ x, -(3 / 5 * R) ≤ x → |x| ≤ 4 / 5 * R →
      ((arcPulled ε R x).2.2 - (corePulled ε R (arcPlace R x).1).2.2) * (50 * ε) =
        (arcPlace R x).2.1 * cos (tubeTurn (π - (arcPlace R x).1)) := fun x h0 hx => by
    have hv := seven_tenths_lt hR h0
    rw [arcPulled_formula hε hε1 hR hRε (hsmall x hx),
      corePulled_axis hε hε1 hR hRε (arcPlace_fst_mem hR x)]
    simp only [columnUndo_mk, columnLevel]
    rw [archShift, peakShift, smoothTransition.zero_of_nonpos
        (x := ((arcPlace R x).1 - (π - 7 / 10)) * (20 / 3)) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * (9 / 50 - (π - (arcPlace R x).1) ^ 2))
        (by nlinarith)]
    field_simp
    ring
  refine ⟨fun x hx => ?_, fun x hx he => ?_, fun x hx u hu => ?_, fun x hx => ?_⟩
  · have ha := neg_arcPlace_snd_pos hR x
    have hd := hdiff x (by linarith [hx.1]) (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
    have hu2 : (arcPlace R x).1 ≤ π / 2 :=
      (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.2 hx.1)
    rw [tubeTurn_of_ge (by linarith), cos_zero, mul_one] at hd
    nlinarith
  · have hx8 : |x| ≤ 4 / 5 * R := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := hdiff x hx.1 hx8
    rw [he, sub_self, zero_mul] at hd
    refine (arcPulled_depth hε hε1 hR hRε (hsmall x hx8)).2 ?_
    by_contra hn
    have hs := sin_tubeTurn_eq_zero (v := π - (arcPlace R x).1)
      fun h => hn ⟨by linarith [h.2], by linarith [h.1]⟩
    rcases mul_eq_zero.1 hd.symm with h | h
    · linarith [neg_arcPlace_snd_pos hR x]
    · nlinarith [sin_sq_add_cos_sq (tubeTurn (π - (arcPlace R x).1))]
  · -- the bound of the core
    have hcore : (corePulled ε R u).2.2 ≤ columnLevel ε (ε / 4 + 8032 / 1000 * R) := by
      have hd : 0 < 50 * ε := by positivity
      obtain ⟨w, hwz, hw0⟩ : ∃ w, (corePulled ε R u).2.2 = columnLevel ε (coreRise ε R w u) ∧
          (0 ≤ w ∨ w < 0) := by
        rcases le_or_gt u (π - 3 / 5) with h | h
        · exact ⟨u, by rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], h⟩]; rfl,
            le_or_gt 0 u⟩
        · exact ⟨π - u, by
            rw [corePulled_upper hε hε1 hR ⟨by linarith, by linarith [hu.2]⟩]; rfl,
            le_or_gt 0 (π - u)⟩
      rw [hwz, columnLevel, columnLevel]
      refine add_le_add_left (div_le_div_of_nonneg_right ?_ hd.le) _
      have hp := peakShift_le hR (u := u) (by linarith [hu.2])
      have l0 : 0 ≤ lowerWeight (w / ε) := smoothTransition.nonneg _
      have l1 : lowerWeight (w / ε) ≤ 1 := smoothTransition.le_one _
      rcases hw0 with h | h
      · rw [coreRise, lowerWeight_div_of_ge hε (by linarith)]
        linarith
      · rw [coreRise]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le l0, mul_nonneg l0 hR.le]
    refine hcore.trans_lt ?_
    -- the height of the arc where it is nearest
    have hin : ∀ x, x ≤ -(59 / 100 * R) → |x| ≤ 4 / 5 * R →
        columnLevel ε (ε / 4 + 8032 / 1000 * R) < (arcPulled ε R x).2.2 := fun x hx hx8 => by
      have hu0 := arcPlace_fst_mem hR x
      obtain ⟨hc, -⟩ := arcPlace_coords R x
      have hn := neg_arcPlace_snd_mem hR hx8
      set u := (arcPlace R x).1 with hudef
      set a := (arcPlace R x).2.1 with hadef
      have hv : π - u ≤ 24 / 25 := by
        by_contra hcon
        have h1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hu0.1])
          (le_of_not_ge hcon)
        have h2 := (abs_le.1 (cos_bound (x := (24 / 25 : ℝ)) (by norm_num))).2
        norm_num at h2
        rw [cos_pi_sub] at h1
        nlinarith [hn.1, hn.2]
      have ht := cos_tubeTurn_le hv
      have htanh : 999 / 1000 ≤ tanh (2 * u) := by
        have h4 : exp 4 ≤ exp (2 * u) := exp_le_exp.2 (by linarith)
        have h1 : (27 / 10 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
        rw [← exp_nat_mul] at h1
        norm_num at h1
        have hp := exp_pos (-(2 * u))
        have he : exp (2 * u) * exp (-(2 * u)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _), sinh_eq, cosh_eq]
        nlinarith
      have ha := (archShift_mem hR u).1
      rw [riseShift] at ha
      have hZ : (arcPulled ε R x).2.2 =
          columnLevel ε (a * cos (tubeTurn (π - u)) + ε / 4 + archShift R u) := by
        rw [arcPulled_formula hε hε1 hR hRε (hsmall x hx8)]
        rfl
      rw [hZ, columnLevel, columnLevel]
      refine add_lt_add_left (div_lt_div_of_pos_right ?_ (by positivity)) _
      have h5 : 3 / 25 * R ≤ a * cos (tubeTurn (π - u)) := by
        calc 3 / 25 * R = 3 / 5 * R * (1 / 5) := by ring
          _ ≤ -a * -cos (tubeTurn (π - u)) :=
            mul_le_mul hn.1 (by linarith) (by norm_num) (by linarith [hn.1])
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left htanh hR.le, mul_pos hR (show 0 < u - 2 by linarith)]
    rcases le_or_gt |x| (4 / 5 * R) with h | h
    · exact hin x hx h
    have hxneg : x ≤ 0 := hx.trans (by linarith)
    rw [abs_of_nonpos hxneg] at h
    refine (hin (-(4 / 5 * R)) (by linarith)
      (by rw [abs_neg, abs_of_pos (show (0 : ℝ) < 4 / 5 * R by positivity)])).trans_le ?_
    rw [((arcPulled_line hε hε1 hR hRε).2 _ le_rfl), ((arcPulled_line hε hε1 hR hRε).2 x
      (by linarith)), neg_neg]
    dsimp only
    rw [columnLevel, columnLevel]
    refine add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _
    exact (strictMono_add_shearWeight hε hR (by linarith) 0 0).monotone
      (show 4 / 5 * R ≤ -x by linarith)
  · rcases lt_or_ge x (-(4 / 5 * R)) with h | h
    · exact Or.inl h
    refine Or.inr ?_
    rcases le_or_gt x (4 / 5 * R) with h' | h'
    · have hx8 : |x| ≤ 4 / 5 * R := abs_le.2 ⟨h, h'⟩
      have hn := neg_arcPlace_snd_mem hR hx8
      have hu0 := arcPlace_fst_mem hR x
      rw [arcPulled_formula hε hε1 hR hRε (hsmall x hx8)]
      simp only [columnUndo_mk, columnLevel]
      gcongr ?_ / _ + _
      have hc := neg_one_le_cos (tubeTurn (π - (arcPlace R x).1))
      have hr := (abs_le.1 (abs_riseShift_le hR (u := (arcPlace R x).1)
        ⟨by linarith [hu0.1], by linarith [hu0.2]⟩)).2
      nlinarith [(archShift_mem hR (arcPlace R x).1).2, hn.1, hn.2]
    · rw [(arcPulled_line hε hε1 hR hRε).1 x ⟨h'.le, hx⟩]
      simp only [columnLevel]
      gcongr ?_ / _ + _
      linarith

end DefectTQFT.FRS.Horseshoe

end
