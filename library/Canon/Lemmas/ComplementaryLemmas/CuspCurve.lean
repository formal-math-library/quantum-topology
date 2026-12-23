/-
A smoothly parametrised circle with a cusp in the product of a circle and a torus.
-/
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Sutured.Models.ClosureLoops

/-!
# A circle with a cusp in `S¹ × T²`

The circle `cuspLoop` is smoothly parametrised and embedded, and it crosses the surface `{-1} × T²`
once and transversely.  Elsewhere it has a cusp: there every smooth curve that runs on it stops, so
it is not made of immersed circles.

The product piece of a closure of a sutured manifold is only topological.  So the ball has a closure
on `S¹ × T²` in which the circle through a base point off the boundary is this one.

## Main results

* `ComplementaryLemmas.CuspCurve.isEmbedding_cuspLoop`: the circle is embedded.
* `ComplementaryLemmas.CuspCurve.range_cuspLoop_inter_level`, `angularForm_cuspLoop_ne_zero`: its one
  crossing with the surface is transverse.
* `ComplementaryLemmas.CuspCurve.exists_mfderiv_eq_zero`: it is no union of immersed circles.
* `ComplementaryLemmas.CuspCurve.exists_closure`: a closure of the ball in which it is the circle through a
  base point.
-/

namespace ComplementaryLemmas.CuspCurve

open scoped Manifold ContDiff
open Set Topology Manifold Sutured.Test

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-! ### The circle run through with a stop -/

/-- The function `s - sin s` increases strictly. -/
theorem sub_sin_lt {s t : ℝ} (h : s < t) : s - Real.sin s < t - Real.sin t := by
  have h1 : Real.sin t - Real.sin s = 2 * Real.sin ((t - s) / 2) * Real.cos ((t + s) / 2) :=
    Real.sin_sub_sin t s
  have h2 : |Real.sin ((t - s) / 2)| < (t - s) / 2 := by
    rw [abs_lt]
    constructor
    · have := Real.neg_one_le_sin ((t - s) / 2)
      have h3 := Real.sin_lt (x := (t - s) / 2) (by linarith)
      by_cases h4 : (t - s) / 2 ≤ 1
      · have := Real.sin_pos_of_pos_of_le_one (x := (t - s) / 2) (by linarith) h4
        linarith
      · linarith
    · exact Real.sin_lt (by linarith)
  have h3 : 2 * Real.sin ((t - s) / 2) * Real.cos ((t + s) / 2) ≤ 2 * |Real.sin ((t - s) / 2)| := by
    have h4 := Real.abs_cos_le_one ((t + s) / 2)
    have h5 := le_abs_self (Real.sin ((t - s) / 2) * Real.cos ((t + s) / 2))
    rw [abs_mul] at h5
    nlinarith [abs_nonneg (Real.sin ((t - s) / 2))]
  linarith

/-- The map `exp s ↦ exp (s - sin s)` of the circle. -/
def slow (z : Circle) : Circle := z * Circle.exp (-(z : ℂ).im)

theorem im_exp (s : ℝ) : ((Circle.exp s : Circle) : ℂ).im = Real.sin s := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem re_exp (s : ℝ) : ((Circle.exp s : Circle) : ℂ).re = Real.cos s := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem slow_exp (s : ℝ) : slow (Circle.exp s) = Circle.exp (s - Real.sin s) := by
  rw [slow, im_exp, ← Circle.exp_add, sub_eq_add_neg]

theorem slow_one : slow 1 = 1 := by
  rw [← Circle.exp_zero, slow_exp, Real.sin_zero, sub_zero]

theorem continuous_slow : Continuous slow :=
  continuous_id.mul (Circle.exp.continuous.comp
    (Complex.continuous_im.comp continuous_subtype_val).neg)

theorem bijective_slow : Function.Bijective slow := by
  constructor
  · intro z z' h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    rw [slow_exp, slow_exp] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
    have h1 : s - Real.sin s = (t + m * (2 * Real.pi)) - Real.sin (t + m * (2 * Real.pi)) := by
      rw [Real.sin_add_int_mul_two_pi, hm]; ring
    rcases lt_trichotomy s (t + m * (2 * Real.pi)) with h2 | h2 | h2
    · exact absurd h1 (sub_sin_lt h2).ne
    · exact h2
    · exact absurd h1 (sub_sin_lt h2).ne'
  · intro z
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    have hc : ContinuousOn (fun s : ℝ => s - Real.sin s) (Icc (a - 1) (a + 1)) := by fun_prop
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) hc
      (show a ∈ Icc (a - 1 - Real.sin (a - 1)) (a + 1 - Real.sin (a + 1)) from
        ⟨by linarith [Real.neg_one_le_sin (a - 1)], by linarith [Real.sin_le_one (a + 1)]⟩)
    exact ⟨Circle.exp s, (slow_exp s).trans (congrArg Circle.exp hs)⟩

/-- The same map as a homeomorphism. -/
def slowHomeo : Circle ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective slow bijective_slow) continuous_slow

theorem slowHomeo_apply (z : Circle) : slowHomeo z = slow z := rfl

/-- The coordinates of a point of `S¹ × T²`. -/
def coords : CircleTimes TorusOverHalfSpace ≃ₜ Circle × (Circle × Circle) where
  toFun y := ((circleTimesCoord y).1, TorusOverHalfSpace.ofProd.symm (circleTimesCoord y).2)
  invFun p := circleTimesMk (p.1, TorusOverHalfSpace.ofProd p.2)
  left_inv y := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.comp contMDiff_circleTimesCoord.continuous).prodMk
    (TorusOverHalfSpace.ofProd.symm.continuous.comp
      (continuous_snd.comp contMDiff_circleTimesCoord.continuous))
  continuous_invFun := contMDiff_circleTimesMk.continuous.comp
    (continuous_fst.prodMk (TorusOverHalfSpace.ofProd.continuous.comp continuous_snd))

/-- The circle with a cusp: at the time `exp s` it is at the point with the coordinates
`exp (s - sin s)`, `exp π` and `exp (sin² s)`. -/
def cuspLoop : C^∞⟮𝓡 1, Circle; 𝓡∂ 3, CircleTimes TorusOverHalfSpace⟯ :=
  ⟨fun z => circleTimesMk (z * Circle.exp (-(z : ℂ).im),
      TorusOverHalfSpace.ofProd (Circle.exp Real.pi, Circle.exp ((z : ℂ).im ^ 2))), by
    have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).im :=
      Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
    refine contMDiff_circleTimesMk.comp (ContMDiff.prodMk ?_ ?_)
    · exact contMDiff_id.mul (contMDiff_circleExp.comp him.neg)
    · exact TorusOverHalfSpace.ofProd.contMDiff.comp (contMDiff_const.prodMk
        (contMDiff_circleExp.comp (him.pow 2)))⟩

theorem coords_cuspLoop (z : Circle) : coords (cuspLoop z) =
    (slow z, Circle.exp Real.pi, Circle.exp ((z : ℂ).im ^ 2)) :=
  coords.apply_symm_apply _

/-- It is embedded. -/
theorem isEmbedding_cuspLoop : IsEmbedding cuspLoop :=
  (cuspLoop.contMDiff.continuous.isClosedEmbedding fun z z' h =>
    bijective_slow.1 (by
      have := congrArg (fun y => (coords y).1) h
      simpa only [coords_cuspLoop] using this)).isEmbedding

/-! ### The cusp -/

theorem abs_im_slow_le {z : Circle} (hz : 0 ≤ (z : ℂ).re) :
    |(slow z : ℂ).im| ≤ 4 * Real.sin ((z : ℂ).im ^ 2) := by
  set x := (z : ℂ).im with hx
  set r := (z : ℂ).re with hr
  have h1 : r ^ 2 + x ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    rw [← this]; ring
  have h2 : (slow z : ℂ).im = x * (Real.cos x - 1) + (x - Real.sin x) + (1 - r) * Real.sin x := by
    rw [slow, Circle.coe_mul, Complex.mul_im, im_exp, re_exp, Real.sin_neg, Real.cos_neg]
    ring
  have hx1 : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hr1 : r ≤ 1 := by nlinarith
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 : |x * (Real.cos x - 1)| ≤ x ^ 2 / 2 := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one x))]
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith [abs_nonneg x, Real.cos_le_one x]
  have h4 : |x - Real.sin x| ≤ x ^ 2 / 2 := by
    have h5 := Real.sin_bound hx1
    have h6 : |x - Real.sin x| ≤ |x ^ 3 / 6| + |x| ^ 5 / 100 := by
      have : x - Real.sin x = x ^ 3 / 6 - (Real.sin x - (x - x ^ 3 / 6)) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by gcongr)
    rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 6 by norm_num)] at h6
    have h7 : |x| ^ 3 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
    have h8 : |x| ^ 5 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
    linarith [sq_nonneg x]
  have h5 : |(1 - r) * Real.sin x| ≤ x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr1)]
    have := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (Real.sin x)]
  have h6 : x ^ 2 / 2 ≤ Real.sin (x ^ 2) := by
    have h7 := Real.mul_le_sin (sq_nonneg x) (by nlinarith [Real.pi_gt_three])
    have h8 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [sq_nonneg x]
  rw [h2]
  have := (abs_add_le (x * (Real.cos x - 1) + (x - Real.sin x)) ((1 - r) * Real.sin x)).trans
    (add_le_add_left (abs_add_le _ _) _)
  linarith

theorem sin_im_sq_nonneg (z : Circle) : 0 ≤ Real.sin ((z : ℂ).im ^ 2) := by
  have h := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  refine Real.sin_nonneg_of_nonneg_of_le_pi (sq_nonneg _) ?_
  have := (sq_le_one_iff_abs_le_one (z : ℂ).im).2 h
  linarith [Real.pi_gt_three]

/-- A smooth curve on the circle with real part `1` at a time at which the derivative of the
imaginary part vanishes has velocity zero there. -/
theorem mfderiv_circle_eq_zero {c : ℝ → Circle} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c) {t : ℝ}
    (ht : c t = 1) (h : deriv (fun s => (c s : ℂ).im) t = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t = 0 := by
  have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s => (c s : ℂ) := contMDiff_coe_sphere.comp hc
  have hd' : HasDerivAt (fun s => (c s : ℂ)) (deriv (fun s => (c s : ℂ)) t) t :=
    (hd.contDiff.differentiable (by simp) t).hasDerivAt
  have hre : (deriv (fun s => (c s : ℂ)) t).re = 0 := by
    have h1 : HasDerivAt (fun s => (c s : ℂ).re) (deriv (fun s => (c s : ℂ)) t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd'
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => ?_) h1
    show (c s : ℂ).re ≤ (c t : ℂ).re
    rw [ht, Circle.coe_one, Complex.one_re]
    exact (Complex.re_le_norm _).trans (Circle.norm_coe _).le
  have him : (deriv (fun s => (c s : ℂ)) t).im = 0 := by
    have h1 : HasDerivAt (fun s => (c s : ℂ).im) (deriv (fun s => (c s : ℂ)) t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd'
    rw [← h1.deriv, h]
  have h0 : deriv (fun s => (c s : ℂ)) t = 0 := Complex.ext hre him
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere
  have h1 := mfderiv_comp t (hcoe.mdifferentiableAt (x := c t) (by simp))
    (hc.mdifferentiableAt (x := t) (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => (c s : ℂ)) t = 0 := by
    rw [mfderiv_eq_fderiv]
    ext
    exact (fderiv_apply_one_eq_deriv (f := fun s => (c s : ℂ)) (x := t)).trans h0
  refine ContinuousLinearMap.ext fun v => ?_
  refine HigherBord.injective_mfderiv_circle_coe (c t) ?_
  exact (DFunLike.congr_fun h1 v).symm.trans ((DFunLike.congr_fun h2 v).trans (map_zero _).symm)

/-- The point of `S¹ × T²` over the circle `{exp π}` with the two given coordinates. -/
def meridianPoint (p : Circle × Circle) : CircleTimes TorusOverHalfSpace :=
  circleTimesMk (p.1, TorusOverHalfSpace.ofProd (Circle.exp Real.pi, p.2))

theorem contMDiff_meridianPoint : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ meridianPoint :=
  contMDiff_circleTimesMk.comp (contMDiff_fst.prodMk
    (TorusOverHalfSpace.ofProd.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)))

/-- **The cusp.** A smooth curve on the circle with a cusp stops at the cusp. -/
theorem mfderiv_eq_zero {g : ℝ → CircleTimes TorusOverHalfSpace}
    (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ g) (hr : ∀ s, g s ∈ range cuspLoop) {t : ℝ}
    (ht : g t = cuspLoop 1) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) g t = 0 := by
  choose w hw using hr
  have hco : ∀ s, coords (g s) = (slow (w s), Circle.exp Real.pi, Circle.exp ((w s : ℂ).im ^ 2)) :=
    fun s => hw s ▸ coords_cuspLoop (w s)
  have hwt : w t = 1 := isEmbedding_cuspLoop.injective ((hw t).trans ht)
  have hZ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => slow (w s) := by
    rw [show (fun s => slow (w s)) = fun s => (circleTimesCoord (g s)).1 from
      funext fun s => (congrArg Prod.fst (hco s)).symm]
    exact contMDiff_fst.comp (contMDiff_circleTimesCoord.comp hg)
  have hV : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => Circle.exp ((w s : ℂ).im ^ 2) := by
    rw [show (fun s => Circle.exp ((w s : ℂ).im ^ 2)) = fun s =>
      (TorusOverHalfSpace.ofProd.symm (circleTimesCoord (g s)).2).2 from
      funext fun s => (congrArg (fun p => p.2.2) (hco s)).symm]
    exact contMDiff_snd.comp (TorusOverHalfSpace.ofProd.symm.contMDiff.comp
      (contMDiff_snd.comp (contMDiff_circleTimesCoord.comp hg)))
  have hwc : Continuous w := by
    have h : w = fun s => slowHomeo.symm (slow (w s)) :=
      funext fun s => (slowHomeo.symm_apply_apply (w s)).symm
    rw [h]
    exact slowHomeo.symm.continuous.comp hZ.continuous
  have hre : ∀ᶠ s in 𝓝 t, 0 < (w s : ℂ).re := by
    have hcoe : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h1 : (0 : ℝ) < ((w t : Circle) : ℂ).re := by
      rw [hwt, Circle.coe_one]; exact one_pos
    exact (hcoe.comp hwc).continuousAt.eventually (lt_mem_nhds h1)
  have him : ∀ {c : ℝ → Circle}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c →
      DifferentiableAt ℝ (fun s => (c s : ℂ).im) t := fun hc =>
    ((Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hc)).contDiff.differentiable
      (by simp)) t
  have h2 : deriv (fun s => (Circle.exp ((w s : ℂ).im ^ 2) : ℂ).im) t = 0 := by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    show ((Circle.exp ((w t : ℂ).im ^ 2) : Circle) : ℂ).im ≤
      ((Circle.exp ((w s : ℂ).im ^ 2) : Circle) : ℂ).im
    rw [im_exp, im_exp, hwt, Circle.coe_one, Complex.one_im, zero_pow two_ne_zero, Real.sin_zero]
    exact sin_im_sq_nonneg _
  have h1 : deriv (fun s => (slow (w s) : ℂ).im) t = 0 := by
    have h3 : deriv (fun s => (slow (w s) : ℂ).im +
        4 * (Circle.exp ((w s : ℂ).im ^ 2) : ℂ).im) t = 0 := by
      refine IsLocalMin.deriv_eq_zero (hre.mono fun s hs => ?_)
      show (slow (w t) : ℂ).im + 4 * ((Circle.exp ((w t : ℂ).im ^ 2) : Circle) : ℂ).im ≤
        (slow (w s) : ℂ).im + 4 * ((Circle.exp ((w s : ℂ).im ^ 2) : Circle) : ℂ).im
      rw [im_exp, im_exp, hwt, slow_one, Circle.coe_one, Complex.one_im, zero_pow two_ne_zero,
        Real.sin_zero]
      linarith [(abs_le.1 (abs_im_slow_le hs.le)).1]
    rw [deriv_fun_add (him hZ) ((him hV).const_mul 4), deriv_const_mul _ (him hV), h2] at h3
    simpa using h3
  have e : g = meridianPoint ∘ fun s => (slow (w s), Circle.exp ((w s : ℂ).im ^ 2)) :=
    funext fun s => (hw s).symm
  rw [e, mfderiv_comp t (contMDiff_meridianPoint.mdifferentiableAt (by simp))
    ((hZ.prodMk hV).mdifferentiableAt (by simp)),
    mfderiv_prodMk (hZ.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)),
    mfderiv_circle_eq_zero hZ (by rw [hwt, slow_one]) h1,
    mfderiv_circle_eq_zero hV (by rw [hwt]; simp) h2]
  exact ContinuousLinearMap.ext fun _ =>
    (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) meridianPoint _).map_zero

/-- The circle with a cusp is no union of immersed circles. -/
theorem exists_mfderiv_eq_zero {n : ℕ}
    (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡∂ 3, CircleTimes TorusOverHalfSpace⟯)
    (h : ⋃ k, range (c k) = range cuspLoop) : ∃ (k : Fin n) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) = 0 := by
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 (h.ge (mem_range_self 1))
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨k, t, congrArg (fun L => L (1 : ℝ)) (mfderiv_eq_zero
    ((c k).contMDiff.comp contMDiff_circleExp)
    (fun s => h.le (mem_iUnion.2 ⟨k, mem_range_self _⟩)) hz)⟩

/-! ### Crossing the surface -/

/-- The circle with a cusp crosses `{-1} × T²` once. -/
theorem range_cuspLoop_inter_level :
    range cuspLoop ∩ {y | (circleTimesCoord y).1 = Circle.exp Real.pi} =
      {cuspLoop (Circle.exp Real.pi)} := by
  have hpi : slow (Circle.exp Real.pi) = Circle.exp Real.pi := by
    rw [slow_exp, Real.sin_pi, sub_zero]
  have h1 : ∀ z, (circleTimesCoord (cuspLoop z)).1 = slow z := fun z =>
    congrArg Prod.fst (coords_cuspLoop z)
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact congrArg cuspLoop (bijective_slow.1 (((h1 z).symm.trans hz).trans hpi.symm))
  · rintro rfl
    exact ⟨mem_range_self _, (h1 _).trans hpi⟩

/-- The rate at which the dual function turns along the circle with a cusp. -/
theorem angularForm_cuspLoop (t : ℝ) :
    Manifold.angularForm (𝓡∂ 3) ballDual (cuspLoop (Circle.exp t))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => cuspLoop (Circle.exp r)) t (1 : ℝ)) =
      (2 * Real.pi)⁻¹ * (1 - Real.cos t) := by
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun r : ℝ => cuspLoop (Circle.exp r) :=
    cuspLoop.contMDiff.comp contMDiff_circleExp
  rw [angularForm_comp (hg.mdifferentiableAt (by simp)) (1 : ℝ)]
  have hc : (ballDual ∘ fun r : ℝ => cuspLoop (Circle.exp r)) =
      fun r : ℝ => -Complex.exp ((Real.pi * ((r - Real.sin r) / Real.pi) : ℝ) * Complex.I) := by
    funext r
    have h1 : (circleTimesCoord (cuspLoop (Circle.exp r))).1 = Circle.exp (r - Real.sin r) :=
      (congrArg Prod.fst (coords_cuspLoop _)).trans (slow_exp r)
    rw [Function.comp_apply, ballDual, h1, Circle.coe_exp, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hd : HasDerivAt (fun r : ℝ => (r - Real.sin r) / Real.pi) ((1 - Real.cos t) / Real.pi) t :=
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).div_const Real.pi
  rw [hc, angularForm_neg_exp hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
  have hv : mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ => (r - Real.sin r) / Real.pi) t (1 : ℝ) =
      (1 - Real.cos t) / Real.pi := by
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (r - Real.sin r) / Real.pi) t (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun r : ℝ => (r - Real.sin r) / Real.pi) t (1 : ℝ) = _
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [hv]
  field_simp

/-- It crosses `{-1} × T²` transversely. -/
theorem angularForm_cuspLoop_ne_zero {t : ℝ} (ht : ballDual (cuspLoop (Circle.exp t)) = 1) :
    Manifold.angularForm (𝓡∂ 3) ballDual (cuspLoop (Circle.exp t))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => cuspLoop (Circle.exp r)) t (1 : ℝ)) ≠ 0 := by
  rw [angularForm_cuspLoop]
  refine mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) fun h => ?_
  have h1 : Circle.exp t = 1 := by
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff t).1 (by linarith)
    rw [← Circle.exp_zero]
    exact Circle.exp_eq_exp.2 ⟨m, by rw [hm, zero_add]⟩
  have h2 : (circleTimesCoord (cuspLoop (Circle.exp t))).1 = 1 := by
    rw [h1]
    exact (congrArg Prod.fst (coords_cuspLoop _)).trans slow_one
  rw [ballDual, h2, Circle.coe_one] at ht
  norm_num at ht

/-! ### The closure that is bent -/

section Bend

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}

/-- **The product piece of a closure is only topological.** A homeomorphism that fixes the sutured
manifold and the surface of a closure may be applied to the product piece. -/
theorem exists_closure_comp (C : γ.Closure oY) (φ : Y ≃ₜ Y) (hM : ∀ x, φ (C.inclM x) = C.inclM x)
    (hS : ∀ y ∈ C.surface, φ y = y) :
    ∃ (C' : γ.Closure oY) (e : C.T ≃ₜ C'.T), C'.dual = C.dual ∧ C'.surface = C.surface ∧
      e '' TopManifold.boundary 2 C.T = TopManifold.boundary 2 C'.T ∧
        ∀ t u, C'.inclT (t, e u) = φ (C.inclT (t, u)) := by
  have hU : ∀ (A : Set M) (B : Set (Icc (-1 : ℝ) 1 × C.T)),
      C.inclM '' A ∪ ((φ : C(Y, Y)).comp C.inclT) '' B = φ '' (C.inclM '' A ∪ C.inclT '' B) :=
    fun A B => by
      rw [image_union, image_image, image_image]
      exact congrArg₂ (· ∪ ·) (image_congr fun x _ => (hM x).symm) rfl
  have hinv : ∀ x y, C.inclM x = φ y → C.inclM x = y := fun x y h =>
    φ.injective ((hM x).trans h)
  have hsurf : C.inclM '' γ.rPlus ∪ ((φ : C(Y, Y)).comp C.inclT) '' {p | (p.1 : ℝ) = 1} =
      C.surface := by
    rw [hU]
    exact (image_congr hS).trans (image_id _)
  refine ⟨{ C with
    inclT := (φ : C(Y, Y)).comp C.inclT
    glue := fun i z t => (congrArg φ (C.glue i z t)).trans (hM _)
    cover := ?_
    injOn_inclT_plus := fun x hx y hy h => C.injOn_inclT_plus hx hy (φ.injective h)
    injOn_inclT_minus := fun x hx y hy h => C.injOn_inclT_minus hx hy (φ.injective h)
    meet_plus := fun x hx t ht y h => C.meet_plus x hx t ht y (hinv x _ h)
    meet_minus := fun x hx t ht y h => C.meet_minus x hx t ht y (hinv x _ h)
    top_eq_bottom := by rw [hU, hU, C.top_eq_bottom]
    dual_eq_one := fun y => by rw [hsurf]; exact C.dual_eq_one y
    le_genus := by simp
    exists_nonseparating := by simp }, Homeomorph.refl _, rfl, hsurf,
      image_id _, fun t u => rfl⟩
  rw [← image_univ, ← image_univ, hU, image_univ, image_univ, C.cover]
  exact image_univ_of_surjective φ.surjective

end Bend

/-- The amount by which the circle over the base point is moved. -/
def height (z : Circle) : ℝ := ((slowHomeo.symm z : Circle) : ℂ).im ^ 2

theorem height_slow (z : Circle) : height (slow z) = (z : ℂ).im ^ 2 :=
  congrArg (fun w : Circle => (w : ℂ).im ^ 2) (slowHomeo.symm_apply_apply z)

theorem continuous_height : Continuous height :=
  (Complex.continuous_im.comp (continuous_subtype_val.comp slowHomeo.symm.continuous)).pow 2

/-- A function on the circle with the value `1` at `exp π` that vanishes to the right. -/
def cutoff (a : Circle) : ℝ := max 0 (-2 * (a : ℂ).re - 1)

theorem continuous_cutoff : Continuous cutoff :=
  continuous_const.max (((continuous_const.mul
    (Complex.continuous_re.comp continuous_subtype_val))).sub continuous_const)

/-- Each meridian of the torus over `z` is turned by an angle. -/
def turn : Circle × (Circle × Circle) ≃ₜ Circle × (Circle × Circle) where
  toFun p := (p.1, p.2.1, p.2.2 * Circle.exp (height p.1 * cutoff p.2.1))
  invFun p := (p.1, p.2.1, p.2.2 * Circle.exp (-(height p.1 * cutoff p.2.1)))
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_height.comp continuous_fst).mul
        (continuous_cutoff.comp (continuous_fst.comp continuous_snd))))))
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_height.comp continuous_fst).mul
        (continuous_cutoff.comp (continuous_fst.comp continuous_snd))).neg)))

theorem turn_eq_self {p : Circle × (Circle × Circle)} (h : height p.1 * cutoff p.2.1 = 0) :
    turn p = p := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show p.2.2 * Circle.exp (height p.1 * cutoff p.2.1) = p.2.2
  rw [h, Circle.exp_zero, mul_one]

theorem cutoff_exp_eq_zero {r : ℝ} (hr : |r| < 2) : cutoff (Circle.exp r) = 0 := by
  refine max_eq_left ?_
  have h1 : Real.cos (Real.pi - Real.pi / 3) < Real.cos |r| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg r) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])
  rw [Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_abs] at h1
  rw [re_exp]
  linarith

/-- **A closure of the ball in which the circle through a base point has a cusp.** -/
theorem exists_closure (oY : Manifold.Orientation (𝓡∂ 3) (CircleTimes TorusOverHalfSpace))
    (hor : ∀ x ∈ ballSutured.cornersᶜ,
      (ClosedBall.orientation 3).PreservesAt oY (ballInclusion torusPlane) x) :
    ∃ (C : ballSutured.Closure oY) (t₀ : C.T), C.dual = ballDual ∧
      t₀ ∉ TopManifold.boundary 2 C.T ∧
      C.inclT (⟨1, by norm_num⟩, t₀) = C.inclT (⟨-1, by norm_num⟩, t₀) ∧
      C.inclT '' {p | p.2 = t₀} = range cuspLoop := by
  let C₀ := ballClosure isOpenEmbedding_torusPlane contMDiff_torusPlane
    Surface.isOfType_torusOverHalfSpace isPlanarAt_torusOverHalfSpace oY hor
  let φ : CircleTimes TorusOverHalfSpace ≃ₜ CircleTimes TorusOverHalfSpace :=
    (coords.trans turn).trans coords.symm
  have hφ : ∀ y, height (coords y).1 * cutoff (coords y).2.1 = 0 → φ y = y := fun y hy =>
    (congrArg coords.symm (turn_eq_self hy)).trans (coords.symm_apply_apply y)
  have hM : ∀ x, φ (C₀.inclM x) = C₀.inclM x := fun x => hφ _ (by
    have h : |(shrink (drumBase x.val)).re| < 2 :=
      (Complex.abs_re_le_norm _).trans_lt (norm_shrink_lt _)
    refine mul_eq_zero_of_right _ (Eq.trans ?_ (cutoff_exp_eq_zero h))
    exact congrArg (fun p => cutoff p.2.1) (coords.apply_symm_apply
      (Circle.exp (Real.pi * (drumCoord x.val).2), Circle.exp (shrink (drumBase x.val)).re,
        Circle.exp (shrink (drumBase x.val)).im)))
  have hS : ∀ y ∈ C₀.surface, φ y = y := fun y hy => hφ _ (by
    have h : (circleTimesCoord y).1 = Circle.exp Real.pi := by
      rwa [surface_ballClosure] at hy
    refine mul_eq_zero_of_left ?_ _
    show height (circleTimesCoord y).1 = 0
    rw [h, show Circle.exp Real.pi = slow (Circle.exp Real.pi) by
      rw [slow_exp, Real.sin_pi, sub_zero], height_slow, im_exp, Real.sin_pi, zero_pow two_ne_zero])
  have hc : ∀ w, φ (circleTimesMk (slow w, (torusMeridian 1 : TorusOverHalfSpace))) =
      cuspLoop w := fun w => by
    have h : cutoff (Circle.exp Real.pi) = 1 := by
      rw [cutoff, re_exp, Real.cos_pi]; norm_num
    refine (congrArg coords.symm ?_).trans (coords.symm_apply_apply (cuspLoop w))
    refine (congrArg turn (coords.apply_symm_apply (slow w, Circle.exp Real.pi, 1))).trans
      (Eq.trans ?_ (coords_cuspLoop w).symm)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show 1 * Circle.exp (height (slow w) * cutoff (Circle.exp Real.pi)) = _
    rw [h, mul_one, one_mul, height_slow]
  obtain ⟨u₀, hb, hu⟩ : ∃ u₀ : C₀.T, u₀ ∉ TopManifold.boundary 2 C₀.T ∧
      ∀ (t : Icc (-1 : ℝ) 1) (w : Circle), Circle.exp (Real.pi * (t : ℝ)) = slow w →
        φ (C₀.inclT (t, u₀)) = cuspLoop w := by
    refine ⟨torusMeridian 1, fun h => ?_, fun t w h => ?_⟩
    · obtain ⟨z, hz⟩ := (Set.ext_iff.1 (boundary_discComplement isOpenEmbedding_torusPlane
        isPlanarAt_torusOverHalfSpace) _).1 h
      exact meridian_notMem_range 1 ⟨z, congrArg Subtype.val hz⟩
    · rw [← hc, ← h]
      rfl
  obtain ⟨C, e, h1, -, h3, h4⟩ := exists_closure_comp C₀ φ hM hS
  refine ⟨C, e u₀, h1, fun h => hb ?_, ?_, subset_antisymm ?_ ?_⟩
  · rwa [← h3, e.injective.mem_set_image] at h
  · obtain ⟨w, hw⟩ := bijective_slow.2 (Circle.exp Real.pi)
    rw [h4, h4, hu _ w ((exp_pi_mul_eq_exp_pi (one_pow 2)).trans hw.symm),
      hu _ w ((exp_pi_mul_eq_exp_pi neg_one_sq).trans hw.symm)]
  · rintro _ ⟨⟨t, u⟩, rfl, rfl⟩
    obtain ⟨w, hw⟩ := bijective_slow.2 (Circle.exp (Real.pi * (t : ℝ)))
    exact ⟨w, ((h4 t u₀).trans (hu t w hw.symm)).symm⟩
  · rintro _ ⟨w, rfl⟩
    have h : Complex.arg (slow w : ℂ) / Real.pi ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    refine ⟨(⟨_, h⟩, e u₀), rfl, (h4 _ u₀).trans (hu _ w ?_)⟩
    show Circle.exp (Real.pi * (Complex.arg (slow w : ℂ) / Real.pi)) = slow w
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]

end

end ComplementaryLemmas.CuspCurve
