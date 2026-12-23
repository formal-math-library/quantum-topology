import Canon.Lemmas.ComplementaryLemmas.FigureEight.TermExponent
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The rate of the terms near the segment `[3/4, 7/8]`

The second derivative of the rate of the terms of Habiro's sum for the figure-eight knot at
`q = exp ((u + 2πi) / N)` has negative real part near the segment `[3/4, 7/8]`, and the imaginary
part of its derivative is small with `Re u`.

## Main definitions

* `ComplementaryLemmas.FigureEight.rateSlope`, `ComplementaryLemmas.FigureEight.rateCurvature`: the two
  derivatives.

## Main results

* `ComplementaryLemmas.FigureEight.hasDerivAt_termRate`: the derivative of the rate.
* `ComplementaryLemmas.FigureEight.exists_region`: the derivatives near the segment.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The derivative of the rate of the terms. -/
def rateSlope (u z : ℂ) : ℂ :=
  u + log (1 - exp (-(u - angle u * z))) + log (1 - exp (-(u + angle u * z)))

/-- The second derivative of the rate of the terms. -/
def rateCurvature (u z : ℂ) : ℂ :=
  angle u * (exp (-(u + angle u * z)) / (1 - exp (-(u + angle u * z))) -
    exp (-(u - angle u * z)) / (1 - exp (-(u - angle u * z))))

variable {u z : ℂ}

theorem angle_ne_zero (hu : 0 < u.re) : angle u ≠ 0 := fun h => by
  have h1 := angle_re u
  rw [h, zero_re] at h1
  exact hu.ne h1

theorem hasDerivAt_termRate (hu : 0 < u.re) (hz : z ∈ strip u) :
    HasDerivAt (termRate u) (rateSlope u z) z := by
  have hθ := angle_ne_zero hu
  have h1 : HasDerivAt (fun z => u + angle u * z) (angle u) z := by
    simpa using ((hasDerivAt_id z).const_mul (angle u)).const_add u
  have h2 : HasDerivAt (fun z => u - angle u * z) (-angle u) z := by
    simpa using ((hasDerivAt_id z).const_mul (angle u)).const_sub u
  refine (((hasDerivAt_id z).const_mul u).add ((((hasDerivAt_expDilog hz.2).comp z h1).sub
    ((hasDerivAt_expDilog hz.1).comp z h2)).div_const (angle u))).congr_deriv ?_
  rw [rateSlope]
  field_simp
  ring

theorem hasDerivAt_log_one_sub_exp {l : ℂ → ℂ} {l' : ℂ} (hl : HasDerivAt l l' z)
    (h : 1 - exp (-(l z)) ∈ slitPlane) :
    HasDerivAt (fun z => log (1 - exp (-(l z)))) (l' * (exp (-(l z)) / (1 - exp (-(l z))))) z := by
  refine ((hl.fun_neg.cexp.const_sub 1).clog h).congr_deriv ?_
  ring

theorem hasDerivAt_rateSlope (h1 : 1 - exp (-(u - angle u * z)) ∈ slitPlane)
    (h2 : 1 - exp (-(u + angle u * z)) ∈ slitPlane) :
    HasDerivAt (rateSlope u) (rateCurvature u z) z := by
  have h3 : HasDerivAt (fun z => u + angle u * z) (angle u) z := by
    simpa using ((hasDerivAt_id z).const_mul (angle u)).const_add u
  have h4 : HasDerivAt (fun z => u - angle u * z) (-angle u) z := by
    simpa using ((hasDerivAt_id z).const_mul (angle u)).const_sub u
  refine (((hasDerivAt_log_one_sub_exp h4 h1).const_add u).add
    (hasDerivAt_log_one_sub_exp h3 h2)).congr_deriv ?_
  rw [rateCurvature]
  ring

theorem exp_rateSlope (h1 : 1 - exp (-(u - angle u * z)) ≠ 0)
    (h2 : 1 - exp (-(u + angle u * z)) ≠ 0) : exp (rateSlope u z) = factor u z := by
  rw [rateSlope, exp_add, exp_add, exp_log h1, exp_log h2, factor_eq]
  ring

/-- The cosine and sine on the segment `[3/4, 7/8]`. -/
theorem cos_sin_bounds {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 7 / 8) :
    0 ≤ Real.cos (2 * π * x) ∧ Real.cos (2 * π * x) ≤ 3 / 4 ∧ Real.sin (2 * π * x) ≤ -(7 / 10) := by
  have hπ := Real.pi_pos
  have h3 : π / 4 ≤ 2 * π * (1 - x) := by nlinarith
  have h4 : 2 * π * (1 - x) ≤ π / 2 := by nlinarith
  have e1 : Real.cos (2 * π * x) = Real.cos (2 * π * (1 - x)) := by
    rw [← Real.cos_two_pi_sub (2 * π * x)]
    ring_nf
  have e2 : Real.sin (2 * π * x) = -Real.sin (2 * π * (1 - x)) := by
    rw [← Real.sin_two_pi_sub (2 * π * (1 - x))]
    ring_nf
  have h5 : Real.cos (2 * π * (1 - x)) ≤ √2 / 2 := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h3
  have h6 : √2 / 2 ≤ Real.sin (2 * π * (1 - x)) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h4 h3
  have h7 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h8 : 7 / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨e1 ▸ Real.cos_nonneg_of_mem_Icc ⟨by linarith, h4⟩, by linarith, by linarith⟩

/-- The two exponentials at `u = 0` on the segment `[3/4, 7/8]`. -/
theorem exists_exp_eq {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 7 / 8) : ∃ c s : ℝ, 0 ≤ c ∧ c ≤ 3 / 4 ∧
    s ≤ -(7 / 10) ∧ s ^ 2 + c ^ 2 = 1 ∧ exp (-(0 - angle 0 * x)) = c + s * I ∧
      exp (-(0 + angle 0 * x)) = c - s * I := by
  obtain ⟨hc0, hc1, hs⟩ := cos_sin_bounds h1 h2
  refine ⟨Real.cos (2 * π * x), Real.sin (2 * π * x), hc0, hc1, hs, Real.sin_sq_add_cos_sq _, ?_,
    ?_⟩
  · rw [angle, show -(0 - (0 + 2 * (π : ℂ) * I) * x) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  · rw [angle, show -(0 + (0 + 2 * (π : ℂ) * I) * x) = ((-(2 * π * x) : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- **The region near the segment.** For small `u`, near the segment `[3/4, 7/8]`, the slope is the
principal logarithm of the factor, whose real part is not small, and the real part of the second
derivative of the rate is at most `-3`. -/
theorem exists_region : ∃ ε > 0, ∀ u z : ℂ, ‖u‖ < ε →
    (∃ x ∈ Icc (3 / 4 : ℝ) (7 / 8), dist z x < ε) →
    1 - exp (-(u - angle u * z)) ∈ slitPlane ∧ 1 - exp (-(u + angle u * z)) ∈ slitPlane ∧
      rateSlope u z = log (factor u z) ∧ 1 / 4 ≤ (factor u z).re ∧ (rateCurvature u z).re ≤ -3 := by
  have key : ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), ∀ᶠ p : ℂ × ℂ in 𝓝 (0, (x : ℂ)),
      1 - exp (-(p.1 - angle p.1 * p.2)) ∈ slitPlane ∧
      1 - exp (-(p.1 + angle p.1 * p.2)) ∈ slitPlane ∧
      rateSlope p.1 p.2 = log (factor p.1 p.2) ∧ 1 / 4 ≤ (factor p.1 p.2).re ∧
        (rateCurvature p.1 p.2).re ≤ -3 := by
    intro x hx
    obtain ⟨c, s, hc0, hc1, hs, hcs, e1, e2⟩ := exists_exp_eq hx.1 hx.2
    have m1 : 1 - exp (-(0 - angle 0 * x)) ∈ slitPlane := Or.inl (by
      rw [e1]
      simp
      linarith)
    have m2 : 1 - exp (-(0 + angle 0 * x)) ∈ slitPlane := Or.inl (by
      rw [e2]
      simp
      linarith)
    have c1 : ContinuousAt (fun p : ℂ × ℂ => 1 - exp (-(p.1 - angle p.1 * p.2))) (0, (x : ℂ)) := by
      unfold angle
      fun_prop
    have c2 : ContinuousAt (fun p : ℂ × ℂ => 1 - exp (-(p.1 + angle p.1 * p.2))) (0, (x : ℂ)) := by
      unfold angle
      fun_prop
    have c3 : ContinuousAt (fun p : ℂ × ℂ => rateSlope p.1 p.2) (0, (x : ℂ)) :=
      (continuousAt_fst.add (c1.clog m1)).add (c2.clog m2)
    have c4 : ContinuousAt (fun p : ℂ × ℂ => factor p.1 p.2) (0, (x : ℂ)) := by
      unfold factor angle
      fun_prop
    have c5 : ContinuousAt (fun p : ℂ × ℂ => rateCurvature p.1 p.2) (0, (x : ℂ)) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => exp (-(p.1 + angle p.1 * p.2))) (0, (x : ℂ)) := by
        unfold angle
        fun_prop
      have h2 : ContinuousAt (fun p : ℂ × ℂ => exp (-(p.1 - angle p.1 * p.2))) (0, (x : ℂ)) := by
        unfold angle
        fun_prop
      have h3 : ContinuousAt (fun p : ℂ × ℂ => angle p.1) (0, (x : ℂ)) := by
        unfold angle
        fun_prop
      exact h3.mul ((h1.div c2 (slitPlane_ne_zero m2)).sub (h2.div c1 (slitPlane_ne_zero m1)))
    have v3 : (rateSlope 0 x).im = 0 := by
      have h1 : 1 - exp (-(0 + angle 0 * x)) = (starRingEnd ℂ) (1 - exp (-(0 - angle 0 * x))) := by
        rw [e1, e2]
        simp [sub_eq_add_neg]
      rw [rateSlope, h1, log_conj _ (slitPlane_arg_ne_pi m1), zero_add, add_im, conj_im,
        add_neg_cancel]
    have v4 : (factor 0 x).re = 2 - 2 * c := by
      have h1 : exp (-(angle 0 * x)) = c - s * I := by rw [← e2, zero_add]
      have h2 : exp (angle 0 * x) = c + s * I := by rw [← e1, zero_sub, neg_neg]
      rw [factor, h1, h2]
      simp
      ring
    have v5 : (rateCurvature 0 x).re ≤ -4 := by
      have hπ := Real.pi_gt_three
      have hc : (0 : ℝ) < 1 - c := by linarith
      have hc' : (1 - c : ℂ) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_sub]
        exact ofReal_ne_zero.2 hc.ne'
      have h1 := slitPlane_ne_zero m1
      have h2 := slitPlane_ne_zero m2
      rw [e1] at h1
      rw [e2] at h2
      have hcs' : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      have h3 : rateCurvature 0 x = ((2 * π * s / (1 - c) : ℝ) : ℂ) := by
        rw [rateCurvature, e1, e2, div_sub_div _ _ h2 h1, angle]
        push_cast
        have h4 : (1 - ((c : ℂ) - s * I)) * (1 - (c + s * I)) = 2 * (1 - c) := by
          linear_combination hcs' - (s : ℂ) ^ 2 * I_sq
        rw [h4]
        field_simp
        linear_combination (-4 * π * (s : ℂ)) * I_sq
      rw [h3, ofReal_re, div_le_iff₀ hc]
      nlinarith
    filter_upwards [c1.eventually_mem (isOpen_slitPlane.mem_nhds m1),
      c2.eventually_mem (isOpen_slitPlane.mem_nhds m2),
      (continuous_im.continuousAt.comp c3).eventually (Ioo_mem_nhds (a := -1) (b := 1)
        (by simp [v3]) (by simp [v3])),
      (continuous_re.continuousAt.comp c4).eventually (lt_mem_nhds (a := 1 / 4)
        (by simp only [Function.comp, v4]; linarith)),
      (continuous_re.continuousAt.comp c5).eventually (gt_mem_nhds (a := (-3 : ℝ))
        (v5.trans_lt (by norm_num)))] with p h1 h2 h3 h4 h5
    refine ⟨h1, h2, ?_, h4.le, h5.le⟩
    have hπ := Real.pi_gt_three
    have h3' : -1 < (rateSlope p.1 p.2).im ∧ (rateSlope p.1 p.2).im < 1 := h3
    rw [← exp_rateSlope (slitPlane_ne_zero h1) (slitPlane_ne_zero h2), log_exp]
    · linarith
    · linarith
  have hK : IsCompact ((fun x : ℝ => ((0 : ℂ), (x : ℂ))) '' Icc (3 / 4 : ℝ) (7 / 8)) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_thickening_subset_open isOpen_setOfPred_eventually_nhds
    (Set.image_subset_iff.2 key)
  refine ⟨ε, hε, fun u z hu ⟨x, hx, hz⟩ => ?_⟩
  exact (hsub (Metric.mem_thickening_iff.2 ⟨(0, (x : ℂ)), ⟨x, hx, rfl⟩, by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hu) hz⟩) : ∀ᶠ p : ℂ × ℂ in 𝓝 (u, z), _).self_of_nhds

/-- The imaginary part of `2 cosh w`. -/
theorem abs_im_exp_add_exp_neg_le {w : ℂ} (hw : |w.re| ≤ 1) :
    |(exp w + exp (-w)).im| ≤ 4 * |w.re| := by
  have h1 : (exp w + exp (-w)).im = (Real.exp w.re - Real.exp (-w.re)) * Real.sin w.im := by
    rw [add_im, exp_im, exp_im, neg_im, neg_re, Real.sin_neg]
    ring
  have h2 := Real.abs_exp_sub_one_le hw
  have h3 := Real.abs_exp_sub_one_le (x := -w.re) (by rwa [abs_neg])
  rw [abs_neg] at h3
  rw [h1, abs_mul]
  have h4 : |Real.exp w.re - Real.exp (-w.re)| ≤ 4 * |w.re| := by
    rw [show Real.exp w.re - Real.exp (-w.re) = (Real.exp w.re - 1) - (Real.exp (-w.re) - 1) by
      ring]
    exact (abs_sub _ _).trans (by linarith)
  exact (mul_le_mul h4 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- The argument of a number with real part at least `1/4`. -/
theorem abs_im_log_le {F : ℂ} (hF : 1 / 4 ≤ F.re) : |(log F).im| ≤ 8 * |F.im| := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_four
  have hF0 : 0 < ‖F‖ := by linarith [re_le_norm F]
  have h1 : |arg F| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
  have h2 := Real.mul_abs_le_abs_sin h1
  rw [sin_arg, abs_div, abs_norm, le_div_iff₀ hF0] at h2
  rw [log_im]
  have h3 : 1 / 4 ≤ ‖F‖ := hF.trans (re_le_norm F)
  have h4 : 2 / π * |arg F| * (1 / 4) ≤ |F.im| :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2
  have h5 : 2 / π * |arg F| * (1 / 4) = |arg F| / (2 * π) := by
    field_simp
    ring
  rw [h5, div_le_iff₀ (by positivity)] at h4
  nlinarith [abs_nonneg F.im]

theorem abs_im_factor_le (hu : |u.re| ≤ 1) (hz : |(angle u * z).re| ≤ 1) :
    |(factor u z).im| ≤ 4 * (|u.re| + |(angle u * z).re|) := by
  rw [factor, sub_sub, sub_im]
  exact (abs_sub _ _).trans (by
    linarith [abs_im_exp_add_exp_neg_le hu, abs_im_exp_add_exp_neg_le hz])

end ComplementaryLemmas.FigureEight
