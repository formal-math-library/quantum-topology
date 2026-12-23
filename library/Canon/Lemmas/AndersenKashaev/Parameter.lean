import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville

/-!
# The quantum dilogarithm as a function of its parameter

An integral of holomorphic functions bounded by one integrable function is holomorphic, so the
line integral of the kernel is holomorphic in the parameter.  Identities known for positive
parameters therefore hold on the whole right half plane; this gives the functional equation there.

## Main results

* `AndersenKashaev.differentiableAt_integral_of_dominated`
* `AndersenKashaev.differentiableAt_faddeevPhiLog`
* `AndersenKashaev.exp_faddeevPhiLog_sub_half`
-/

open MeasureTheory Filter Topology Metric
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- An integral of functions holomorphic on a disc and bounded by one integrable function is
differentiable at the centre. -/
theorem differentiableAt_integral_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {bound : X → ℝ}
    (hm : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (F z) μ) (hb : Integrable bound μ)
    (h : ∀ x, ∀ z ∈ ball z₀ r, DifferentiableAt ℂ (fun z => F z x) z ∧ ‖F z x‖ ≤ bound x) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) z₀ := by
  have hmem : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hdm : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z₀) μ := by
    set u : ℕ → ℂ := fun k => z₀ + ((r / (k + 2) : ℝ) : ℂ)
    have hu : ∀ k, u k ∈ ball z₀ r := fun k => by
      have h2 : (1 : ℝ) < k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [u, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ r / (k + 2) by positivity)]
      exact div_lt_self hr h2
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => slope (fun z => F z x) z₀ (u k))
      (fun k => (((hm _ (hu k)).sub (hm _ hmem)).const_smul ((u k - z₀)⁻¹)).congr
        (Eventually.of_forall fun x => by simp [slope_def_module]))
      (Eventually.of_forall fun x => ?_)
    refine (hasDerivAt_iff_tendsto_slope.1 (h x z₀ hmem).1.hasDerivAt).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
    · have hk : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop r
      simpa [u] using ((Complex.continuous_ofReal.tendsto 0).comp hk).const_add z₀
    · simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact (div_pos hr (by positivity)).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun z x => deriv (fun w => F w x) z) (bound := fun x => bound x / (r / 4))
    (ball_mem_nhds z₀ (half_pos hr))
    (eventually_of_mem (ball_mem_nhds z₀ hr) hm)
    (hb.mono' (hm _ hmem) (Eventually.of_forall fun x => (h x _ hmem).2)) hdm
    (Eventually.of_forall fun x z hz => ?_) (hb.div_const _)
    (Eventually.of_forall fun x z hz => ?_)).2.differentiableAt
  · have hsub : closedBall z (r / 4) ⊆ ball z₀ r := fun w hw => by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      linarith [dist_triangle w z z₀]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun w hw =>
      (h x w (hsub (sphere_subset_closedBall hw))).2
    exact DifferentiableOn.diffContOnCl fun w hw => ((h x w (hsub
      (closure_ball_subset_closedBall hw))).1).differentiableWithinAt
  · exact (h x z (ball_subset_ball (by linarith) hz)).1.hasDerivAt

/-- A lower bound of `sinh (a w)` on a line, uniform for `a` in a compact set. -/
theorem exists_exp_le_norm_sinh_line_uniform {S : Set ℂ} (hS : IsCompact S) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ a ∈ S, 0 < a.re ∧ |c| < π * a⁻¹.re) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ S, ∀ t : ℝ,
      K * Real.exp (a.re * |t|) ≤ ‖Complex.sinh (a * (t + c * Complex.I))‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun a ha => ha.elim⟩
  obtain ⟨a₀, ha₀, hmin⟩ := hS.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  have hm0 := (h a₀ ha₀).1
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA a₀ ha₀)
  set T : ℝ := (1 + A * |c|) / a₀.re with hT
  have hT0 : 0 ≤ T := by positivity
  set f : ℂ × ℝ → ℝ := fun p =>
    ‖Complex.sinh (p.1 * (p.2 + c * Complex.I))‖ * Real.exp (-(p.1.re * |p.2|)) with hf
  obtain ⟨p₀, hp₀, hmin₀⟩ := (hS.prod (isCompact_Icc (a := -T) (b := T))).exists_isMinOn
    (hne.prod (Set.nonempty_Icc.2 (by linarith))) (by fun_prop : Continuous f).continuousOn
  have hp : 0 < f p₀ := mul_pos (norm_pos_iff.2 (sinh_mul_ne_zero (h _ hp₀.1).1
    (fun e => hc (by simpa using congrArg Complex.im e)) (by simpa using (h _ hp₀.1).2)))
    (Real.exp_pos _)
  refine ⟨min (Real.exp (-(A * |c|)) / 4) (f p₀), lt_min (by positivity) hp, fun a ha t => ?_⟩
  have him : |a.im| ≤ A := by simpa using hA a ha
  rcases le_total T |t| with ht | ht
  · refine le_trans ?_ (exp_le_norm_sinh_mul (h a ha).1 (w := t + c * Complex.I) (Y := |c|)
      (by simp) ?_)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (Real.exp_pos _).le
      gcongr
    · rw [hT, div_le_iff₀ hm0] at ht
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hmin ha : a₀.re ≤ a.re) (abs_nonneg t),
        mul_le_mul_of_nonneg_right him (abs_nonneg c)]
  · have h1 : f p₀ ≤ f (a, t) := hmin₀ ⟨ha, abs_le.1 ht⟩
    calc min (Real.exp (-(A * |c|)) / 4) (f p₀) * Real.exp (a.re * |t|)
        ≤ f (a, t) * Real.exp (a.re * |t|) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h1) (Real.exp_pos _).le
      _ = _ := by
          simp only [hf]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The admissible heights are admissible for nearby parameters. -/
theorem eventually_isHeight {b₀ : ℂ} {c : ℝ} (hb : 0 < b₀.re) (hc : IsHeight b₀ c) :
    ∀ᶠ b in 𝓝 b₀, 0 < b.re ∧ IsHeight b c := by
  have h0 := ne_zero_of_re_pos hb
  filter_upwards [continuous_const.continuousAt.eventually_lt Complex.continuous_re.continuousAt hb,
    continuous_const.continuousAt.eventually_lt
      ((continuous_const.mul Complex.continuous_re).continuousAt (x := b₀)) hc.2.1,
    continuous_const.continuousAt.eventually_lt
      (((Complex.continuous_re.continuousAt).comp (continuousAt_inv₀ h0)).const_mul π) hc.2.2]
    with b h1 h2 h3
  exact ⟨h1, hc.1, h2, h3⟩

/-- The logarithm at a fixed height is holomorphic in the parameter, the argument moving
holomorphically with it. -/
theorem differentiableAt_logPhi_comp {b₀ : ℂ} {c : ℝ} (hb : 0 < b₀.re) (hc : IsHeight b₀ c)
    {ζ : ℂ → ℂ} (hζ : ∀ b, 0 < b.re → DifferentiableAt ℂ ζ b)
    (hz : |(ζ b₀).im| < width b₀ / 2) :
    DifferentiableAt ℂ (fun b => logPhi b c (ζ b)) b₀ := by
  have h0 := ne_zero_of_re_pos hb
  set δ : ℝ := (width b₀ - 2 * |(ζ b₀).im|) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hw : ContinuousAt (fun b => width b - 2 * |(ζ b).im|) b₀ := by
    unfold width
    exact (Complex.continuous_re.continuousAt.add
      (Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ h0))).sub
      (continuous_const.continuousAt.mul
        (Complex.continuous_im.continuousAt.comp (hζ b₀ hb).continuousAt).abs)
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 ((eventually_isHeight hb hc).and
    (continuous_const.continuousAt.eventually_lt hw
      (show δ < width b₀ - 2 * |(ζ b₀).im| by linarith)))
  have hS : IsCompact (closedBall b₀ ε) := isCompact_closedBall b₀ ε
  have hinv : ∀ a ∈ closedBall b₀ ε, 0 < a.re ∧ |c| < π * a⁻¹.re := fun a ha =>
    ⟨(hball ha).1.1, (hball ha).1.2.2.2⟩
  obtain ⟨K₁, h₁, d₁⟩ := exists_exp_le_norm_sinh_line_uniform hS hc.1 hinv
  obtain ⟨K₂, h₂, d₂⟩ := exists_exp_le_norm_sinh_line_uniform
    (hS.image_of_continuousOn (f := fun a : ℂ => a⁻¹) fun a ha =>
      (continuousAt_inv₀ (ne_zero_of_re_pos (hball ha).1.1)).continuousWithinAt) hc.1
    (by rintro _ ⟨a, ha, rfl⟩
        exact ⟨inv_re_pos (hball ha).1.1, by rw [inv_inv]; exact (hball ha).1.2.2.1⟩)
  obtain ⟨Z, hZ⟩ := hS.exists_bound_of_continuousOn fun a ha =>
    (hζ a (hball ha).1.1).continuousAt.continuousWithinAt
  have h₃ : 0 < |c| := abs_pos.2 hc.1
  set C : ℝ := (4 * K₁ * K₂ * |c|)⁻¹ * Real.exp (2 * Z * |c|)
  refine differentiableAt_integral_of_dominated
    (F := fun b (t : ℝ) => kernel b (ζ b) (t + c * Complex.I))
    (bound := fun t : ℝ => C * Real.exp (-δ * |t|)) hε
    (fun b hb' => (continuous_kernel (hball (ball_subset_closedBall hb')).1.1
      (hball (ball_subset_closedBall hb')).1.2 _).aestronglyMeasurable)
    ((StateIntegral.integrable_exp_neg_mul_abs hδ0).const_mul C) fun t b hb' => ?_
  obtain ⟨⟨hre, hh⟩, hlt⟩ := hball (ball_subset_closedBall hb')
  have hwne : (t : ℂ) + c * Complex.I ≠ 0 := fun e => hc.1 (by simpa using congrArg Complex.im e)
  refine ⟨?_, ?_⟩
  · have hbne := ne_zero_of_re_pos hre
    have hd := denom_ne_zero hre hwne (by simpa using hh.2.1) (by simpa using hh.2.2)
    simp only [kernel]
    refine DifferentiableAt.div ?_ ?_ hd
    · exact ((((differentiableAt_const _).mul (hζ b hre)).mul (differentiableAt_const _))).cexp
    · exact (((((differentiableAt_id.mul_const _).csinh).const_mul 4).mul
        (((differentiableAt_const _).div differentiableAt_id hbne).csinh)).mul_const _)
  set w : ℂ := t + c * Complex.I with hwdef
  have hD : 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|) ≤
      ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
    simp only [norm_mul, RCLike.norm_ofNat, div_eq_inv_mul w b]
    calc 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|)
        = 4 * (K₁ * Real.exp (b.re * |t|)) * (K₂ * Real.exp (b⁻¹.re * |t|)) * |c| := by
          rw [width, add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          · exact d₁ b (ball_subset_closedBall hb') t
          · exact d₂ b⁻¹ ⟨b, ball_subset_closedBall hb', rfl⟩ t
          · simpa [hwdef] using Complex.abs_im_le_norm w
  rw [kernel, norm_div, Complex.norm_exp, StateIntegral.re_exponent]
  have hwr : w.re = t ∧ w.im = c := by simp [hwdef]
  rw [hwr.1, hwr.2]
  refine (div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (?_ : _ ≤ 2 * Z * |c| + 2 * |(ζ b).im| * |t|)) (by positivity) hD).trans ?_
  · have hZb : |(ζ b).re| ≤ Z :=
      (Complex.abs_re_le_norm _).trans (hZ b (ball_subset_closedBall hb'))
    nlinarith [le_abs_self ((ζ b).im * t), abs_mul (ζ b).im t, le_abs_self ((ζ b).re * c),
      abs_mul (ζ b).re c, mul_le_mul_of_nonneg_right hZb (abs_nonneg c)]
  · rw [div_le_iff₀ (by positivity)]
    have e : C * Real.exp (-δ * |t|) * (4 * K₁ * K₂ * |c| * Real.exp (width b * |t|)) =
        Real.exp (2 * Z * |c| + (width b - δ) * |t|) := by
      simp only [C, Real.exp_add, sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
      field_simp
    rw [e]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hlt.le (abs_nonneg t)]

/-- The logarithm of the quantum dilogarithm is the line integral at its default height. -/
theorem faddeevPhiLog_eq_logPhi (b z : ℂ) :
    Complex.faddeevPhiLog b z = logPhi b (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ z :=
  rfl

/-- Inverting the parameter does not change the logarithm of the quantum dilogarithm. -/
theorem faddeevPhiLog_inv (b z : ℂ) :
    Complex.faddeevPhiLog b⁻¹ z = Complex.faddeevPhiLog b z := by
  simp only [faddeevPhiLog_eq_logPhi, inv_inv, add_comm b⁻¹.re⁻¹, logPhi, kernel, div_inv_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [mul_comm b⁻¹, mul_comm _ b, ← div_eq_mul_inv]
  ring

/-- The logarithm of the quantum dilogarithm is holomorphic in the parameter and the argument. -/
theorem differentiableAt_faddeevPhiLog {b₀ : ℂ} (hb : 0 < b₀.re) {ζ : ℂ → ℂ}
    (hζ : ∀ b, 0 < b.re → DifferentiableAt ℂ ζ b) (hz : |(ζ b₀).im| < width b₀ / 2) :
    DifferentiableAt ℂ (fun b => Complex.faddeevPhiLog b (ζ b)) b₀ := by
  obtain ⟨c, h0, hc⟩ := exists_isHeight hb
  refine (differentiableAt_logPhi_comp hb hc hζ hz).congr_of_eventuallyEq ?_
  have hne := ne_zero_of_re_pos hb
  have hw : ContinuousAt (fun b => width b / 2) b₀ := by
    unfold width
    exact ((Complex.continuous_re.continuousAt.add
      (Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ hne)))).div_const 2
  filter_upwards [eventually_isHeight hb hc,
    (Complex.continuous_im.continuousAt.comp (hζ b₀ hb).continuousAt).abs.eventually_lt hw hz]
    with b ⟨hb', hc'⟩ hz'
  obtain ⟨d0, hd⟩ := isHeight_default hb'
  exact integral_kernel_height_eq hb' hd d0 hc' h0 hz'

/-- The imaginary part of a shift by a multiple of `i b`. -/
theorem im_add_mul_I (z β : ℂ) (s : ℝ) : (z + s * β * Complex.I).im = z.im + s * β.re := by
  simp

/-- **The functional equation** of the quantum dilogarithm inside the strip, for every parameter
with positive real part. -/
theorem exp_faddeevPhiLog_sub_half {b z : ℂ} (hb : 0 < b.re) (hz : |z.im| < b⁻¹.re / 2) :
    Complex.exp (Complex.faddeevPhiLog b (z - b / 2 * Complex.I)) =
      (1 + Complex.exp (2 * π * b * z)) *
        Complex.exp (Complex.faddeevPhiLog b (z + b / 2 * Complex.I)) := by
  set D : ℂ → ℂ → ℂ := fun b z => Complex.exp (Complex.faddeevPhiLog b (z - b / 2 * Complex.I)) -
    (1 + Complex.exp (2 * π * b * z)) *
      Complex.exp (Complex.faddeevPhiLog b (z + b / 2 * Complex.I)) with hD
  suffices D b z = 0 from sub_eq_zero.1 this
  have key : ∀ β : ℂ, 0 < β.re → ∀ x : ℝ, D β x = 0 := by
    intro β hβ x
    set U : Set ℂ := {a | 0 < a.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hstrip : ∀ a ∈ U, ∀ s : ℝ, |s| = 1 / 2 →
        |((x : ℂ) + s * a * Complex.I).im| < width a / 2 := fun a ha s hs => by
      rw [im_add_mul_I, Complex.ofReal_im, zero_add, abs_mul, hs, abs_of_pos ha, width]
      linarith [inv_re_pos (show 0 < a.re from ha)]
    have han : AnalyticOnNhd ℂ (fun a => D a x) U := by
      refine DifferentiableOn.analyticOnNhd (fun a ha => DifferentiableAt.differentiableWithinAt ?_)
        hU
      refine DifferentiableAt.sub (DifferentiableAt.cexp
        (differentiableAt_faddeevPhiLog (ζ := fun a => (x : ℂ) - a / 2 * Complex.I) ha
          (by fun_prop) ?_)) (DifferentiableAt.mul (by fun_prop) (DifferentiableAt.cexp
        (differentiableAt_faddeevPhiLog (ζ := fun a => (x : ℂ) + a / 2 * Complex.I) ha
          (by fun_prop) ?_)))
      · convert hstrip a ha (-1 / 2) (by norm_num) using 3
        push_cast; ring
      · convert hstrip a ha (1 / 2) (by norm_num) using 3
        push_cast; ring
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [U]) ?_ hβ
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝[≠] (1 : ℂ))).frequently ?_
    · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
    · refine (eventually_mem_nhdsWithin.mono fun r hr => ?_).frequently
      have hr0 : (0 : ℝ) < 1 + r := add_pos one_pos hr
      have hs : ∀ s : ℂ, |s.im| < ((1 + r) + (1 + r)⁻¹) / 2 →
          Complex.faddeevPhiLog ((1 + r : ℝ) : ℂ) s = StateIntegral.phiLog (1 + r) s :=
          fun s hs => by
        have hb' : 0 < ((1 + r : ℝ) : ℂ).re := by simpa using hr0
        obtain ⟨d0, hd⟩ := isHeight_default hb'
        have hm : 0 < min (1 + r) (1 + r)⁻¹ := lt_min hr0 (inv_pos.2 hr0)
        have hc : IsHeight ((1 + r : ℝ) : ℂ) (π * min (1 + r) (1 + r)⁻¹ / 2) := by
          refine ⟨by positivity, ?_, ?_⟩ <;>
            rw [abs_of_pos (by positivity : (0 : ℝ) < π * min (1 + r) (1 + r)⁻¹ / 2)] <;>
            simp only [← Complex.ofReal_inv, Complex.ofReal_re]
          · nlinarith [Real.pi_pos, min_le_left (1 + r) (1 + r)⁻¹]
          · nlinarith [Real.pi_pos, min_le_right (1 + r) (1 + r)⁻¹]
        refine (integral_kernel_height_eq hb' hd d0 hc (by positivity) ?_).trans ?_
        · rwa [width, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]
        · rfl
      have hbd : ∀ s : ℝ, |s| = 1 / 2 →
          |((x : ℂ) + s * ((1 + r : ℝ) : ℂ) * Complex.I).im| < ((1 + r) + (1 + r)⁻¹) / 2 :=
        fun s hs => by
          rw [im_add_mul_I, Complex.ofReal_im, zero_add, abs_mul, hs, Complex.ofReal_re,
            abs_of_pos hr0]
          linarith [inv_pos.2 hr0]
      simp only [hD]
      rw [hs _ (by convert hbd (-1 / 2) (by norm_num) using 3; push_cast; ring),
        hs _ (by convert hbd (1 / 2) (by norm_num) using 3; push_cast; ring), sub_eq_zero]
      exact StateIntegral.exp_phiLog_sub_half hr0 (by simp; positivity)
  set V : Set ℂ := {w | |w.im| < b⁻¹.re / 2}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hconv : Convex ℝ V := by
    have : V = Complex.imLm ⁻¹' Set.Ioo (-(b⁻¹.re / 2)) (b⁻¹.re / 2) := by
      ext w; simp [V, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  obtain ⟨d0, hd⟩ := isHeight_default hb
  have han : AnalyticOnNhd ℂ (D b) V := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => DifferentiableAt.differentiableWithinAt ?_)
      hV
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |w.im| < b⁻¹.re / 2 from hw)
    have hdiff : ∀ u : ℂ, |u.im| < width b / 2 →
        DifferentiableAt ℂ (fun z => Complex.exp (Complex.faddeevPhiLog b z)) u := fun u hu =>
      (hasDerivAt_logPhi hb hd hu).differentiableAt.cexp
    refine DifferentiableAt.sub ((hdiff _ ?_).comp w (by fun_prop))
      (DifferentiableAt.mul (by fun_prop) ((hdiff _ ?_).comp w (by fun_prop))) <;>
      simp [width, abs_lt, -Complex.inv_re] <;> constructor <;> linarith
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected (z₀ := 0)
    (by simp [V, -Complex.inv_re, inv_re_pos hb]) ?_ hz
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => (r : ℂ))
    (𝓝[>] 0) (𝓝[≠] (0 : ℂ))).frequently (Eventually.of_forall fun r => key b hb r).frequently
  · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using ne_of_gt (show (0 : ℝ) < r from hr)

end AndersenKashaev
