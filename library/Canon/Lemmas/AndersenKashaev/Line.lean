import Canon.Lemmas.StateIntegral.Kernel

/-!
# The kernel of the quantum dilogarithm for a complex parameter

The integrand `exp (-2izw) / (4 sinh (bw) sinh (w/b) w)` of the logarithm of Faddeev's quantum
dilogarithm for a complex parameter `b` with positive real part, which covers both `b > 0` and
`b = exp (iθ)` with `|θ| < π / 2`: its bounds on horizontal lines and its holomorphy near the real
axis.
-/

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The integrand of the logarithm of the quantum dilogarithm with a complex parameter `b`. -/
def kernel (b z w : ℂ) : ℂ :=
  Complex.exp (-2 * Complex.I * z * w) / (4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w)

/-- A height `c` of a horizontal line between the origin and the other poles of the kernel. -/
def IsHeight (b : ℂ) (c : ℝ) : Prop :=
  c ≠ 0 ∧ |c| < π * b.re ∧ |c| < π * b⁻¹.re

/-- The width `Q = Re (b + b⁻¹)` of the strip of the line integral. -/
def width (b : ℂ) : ℝ :=
  b.re + b⁻¹.re

/-- The inverse of a number with positive real part has positive real part. -/
theorem inv_re_pos {b : ℂ} (hb : 0 < b.re) : 0 < b⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hb (Complex.normSq_pos.2 fun h => by simp [h] at hb)

/-- A number with positive real part is not zero. -/
theorem ne_zero_of_re_pos {b : ℂ} (hb : 0 < b.re) : b ≠ 0 := fun h => by simp [h] at hb

/-- The width is positive. -/
theorem width_pos {b : ℂ} (hb : 0 < b.re) : 0 < width b :=
  add_pos hb (inv_re_pos hb)

/-- Admissible heights are closed under negation. -/
theorem IsHeight.neg {b : ℂ} {c : ℝ} (h : IsHeight b c) : IsHeight b (-c) :=
  ⟨neg_ne_zero.2 h.1, by rw [abs_neg]; exact h.2.1, by rw [abs_neg]; exact h.2.2⟩

/-- An admissible positive height bounds every smaller one. -/
theorem IsHeight.of_le {b : ℂ} {c d : ℝ} (h : IsHeight b c) (hd : d ≠ 0) (hle : |d| ≤ |c|) :
    IsHeight b d :=
  ⟨hd, hle.trans_lt h.2.1, hle.trans_lt h.2.2⟩

/-- There is a positive admissible height. -/
theorem exists_isHeight {b : ℂ} (hb : 0 < b.re) : ∃ c : ℝ, 0 < c ∧ IsHeight b c := by
  have h : 0 < min b.re b⁻¹.re := lt_min hb (inv_re_pos hb)
  have h' : 0 < π * min b.re b⁻¹.re := mul_pos Real.pi_pos h
  refine ⟨π * min b.re b⁻¹.re / 2, by positivity, (by positivity : (π * min b.re b⁻¹.re / 2) ≠ 0),
    ?_, ?_⟩ <;> rw [abs_of_pos (by positivity : (0 : ℝ) < π * min b.re b⁻¹.re / 2)]
  · nlinarith [min_le_left b.re b⁻¹.re, Real.pi_pos]
  · nlinarith [min_le_right b.re b⁻¹.re, Real.pi_pos]

/-- `sinh (a w)` has no zero but the origin in the strip `|Im w| < π Re (1/a)`. -/
theorem sinh_mul_ne_zero {a w : ℂ} (ha : 0 < a.re) (hw : w ≠ 0) (h : |w.im| < π * a⁻¹.re) :
    Complex.sinh (a * w) ≠ 0 := by
  intro h0
  have hs : Complex.sin (a * w * Complex.I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hs
  have ha0 := ne_zero_of_re_pos ha
  have hw' : w = -((k : ℂ) * π * Complex.I * a⁻¹) := by
    field_simp
    linear_combination (-Complex.I) * hk + (a * w) * Complex.I_mul_I
  have him : w.im = -((k : ℝ) * π * a⁻¹.re) := by
    rw [hw']
    simp
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hw'
    exact hw hw'
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [him, abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (inv_re_pos ha)] at h
    nlinarith [mul_pos Real.pi_pos (inv_re_pos ha)]

/-- Far from the imaginary axis `sinh (a w)` grows exponentially, uniformly on horizontal strips. -/
theorem exp_le_norm_sinh_mul {a w : ℂ} {Y : ℝ} (ha : 0 < a.re) (hY : |w.im| ≤ Y)
    (h : 1 ≤ a.re * |w.re| - |a.im| * Y) :
    Real.exp (-(|a.im| * Y)) / 4 * Real.exp (a.re * |w.re|) ≤ ‖Complex.sinh (a * w)‖ := by
  have hle : a.re * |w.re| - |a.im| * Y ≤ |(a * w).re| := by
    rw [Complex.mul_re]
    have h1 : |a.re * w.re| = a.re * |w.re| := by rw [abs_mul, abs_of_pos ha]
    have h2 : |a.im * w.im| ≤ |a.im| * Y := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (a.re * w.re) (a.im * w.im)]
  refine le_trans ?_ (StateIntegral.abs_sinh_re_le_norm_sinh _)
  rw [Real.abs_sinh]
  refine le_trans ?_ (StateIntegral.quarter_exp_le_sinh (h.trans hle))
  calc Real.exp (-(|a.im| * Y)) / 4 * Real.exp (a.re * |w.re|)
      = Real.exp (a.re * |w.re| - |a.im| * Y) / 4 := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- On a line off the zeros `sinh (a w)` is at least a multiple of `exp (Re a |Re w|)`. -/
theorem exists_exp_le_norm_sinh_line {a : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : c ≠ 0)
    (hc' : |c| < π * a⁻¹.re) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      K * Real.exp (a.re * |t|) ≤ ‖Complex.sinh (a * (t + c * Complex.I))‖ := by
  set T : ℝ := (1 + |a.im| * |c|) / a.re with hT
  have hT0 : 0 ≤ T := div_nonneg (by positivity) ha.le
  set f : ℝ → ℝ := fun t =>
    ‖Complex.sinh (a * (t + c * Complex.I))‖ * Real.exp (-(a.re * |t|)) with hf
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (-T) T) (f := f)
    (Set.nonempty_Icc.2 (by linarith)) (by fun_prop : Continuous f).continuousOn
  have hm : 0 < f t₀ := mul_pos (norm_pos_iff.2 (sinh_mul_ne_zero ha
    (fun h => hc (by simpa using congrArg Complex.im h)) (by simpa using hc'))) (Real.exp_pos _)
  refine ⟨min (Real.exp (-(|a.im| * |c|)) / 4) (f t₀), lt_min (by positivity) hm, fun t => ?_⟩
  rcases le_total T |t| with ht | ht
  · refine le_trans ?_ (exp_le_norm_sinh_mul ha (w := t + c * Complex.I) (Y := |c|) (by simp) ?_)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
    · rw [hT, div_le_iff₀ ha] at ht
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      linarith
  · have h1 : f t₀ ≤ f t := ht₀ (abs_le.1 ht)
    calc min (Real.exp (-(|a.im| * |c|)) / 4) (f t₀) * Real.exp (a.re * |t|)
        ≤ f t * Real.exp (a.re * |t|) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h1) (Real.exp_pos _).le
      _ = _ := by
          simp only [hf]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The kernel decays exponentially along an admissible line. -/
theorem norm_kernel_le {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℂ) (t : ℝ), ‖kernel b z (t + c * Complex.I)‖ ≤
      K * Real.exp (2 * z.re * c) * Real.exp (-(width b - 2 * |z.im|) * |t|) := by
  obtain ⟨K₁, h₁, d₁⟩ := exists_exp_le_norm_sinh_line hb hc.1 hc.2.2
  obtain ⟨K₂, h₂, d₂⟩ := exists_exp_le_norm_sinh_line (inv_re_pos hb) hc.1
    (by rw [inv_inv]; exact hc.2.1)
  have h₃ : 0 < |c| := abs_pos.2 hc.1
  refine ⟨(4 * K₁ * K₂ * |c|)⁻¹, by positivity, fun z t => ?_⟩
  set w : ℂ := t + c * Complex.I with hwdef
  have hD : 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|) ≤
      ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
    simp only [norm_mul, RCLike.norm_ofNat, div_eq_inv_mul w b]
    calc 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|)
        = 4 * (K₁ * Real.exp (b.re * |t|)) * (K₂ * Real.exp (b⁻¹.re * |t|)) * |c| := by
          rw [width, add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          · exact d₁ t
          · exact d₂ t
          · simpa [hwdef] using Complex.abs_im_le_norm w
  rw [kernel, norm_div, Complex.norm_exp, StateIntegral.re_exponent]
  have hw : w.re = t ∧ w.im = c := by simp [hwdef]
  rw [hw.1, hw.2]
  refine (div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (?_ : _ ≤ 2 * z.re * c + 2 * |z.im| * |t|)) (by positivity) hD).trans
    (le_of_eq ?_)
  · nlinarith [le_abs_self (z.im * t), abs_mul z.im t]
  · have e : -(width b - 2 * |z.im|) * |t| = 2 * |z.im| * |t| - width b * |t| := by ring
    rw [e, Real.exp_sub, Real.exp_add]
    field_simp

/-- The denominator of the kernel does not vanish on an admissible line. -/
theorem denom_ne_zero {b w : ℂ} (hb : 0 < b.re) (hw : w ≠ 0) (h1 : |w.im| < π * b.re)
    (h2 : |w.im| < π * b⁻¹.re) :
    4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w ≠ 0 := by
  rw [div_eq_inv_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sinh_mul_ne_zero hb hw h2))
    (sinh_mul_ne_zero (inv_re_pos hb) hw (by rwa [inv_inv]))) hw

/-- The kernel is continuous along an admissible line. -/
theorem continuous_kernel {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) (z : ℂ) :
    Continuous fun t : ℝ => kernel b z (t + c * Complex.I) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t => denom_ne_zero hb
    (fun h => hc.1 (by simpa using congrArg Complex.im h)) (by simpa using hc.2.1)
    (by simpa using hc.2.2)

/-- The kernel is integrable along an admissible line for an argument in the strip. -/
theorem integrable_kernel {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) {z : ℂ}
    (hz : |z.im| < width b / 2) :
    Integrable fun t : ℝ => kernel b z (t + c * Complex.I) := by
  obtain ⟨K, -, hK⟩ := norm_kernel_le hb hc
  exact ((StateIntegral.integrable_exp_neg_mul_abs
    (by linarith : 0 < width b - 2 * |z.im|)).const_mul _).mono'
    (continuous_kernel hb hc z).aestronglyMeasurable (Eventually.of_forall fun t => hK z t)

/-- The kernel is differentiable near the real axis away from the origin. -/
theorem differentiableAt_kernel {b : ℂ} (hb : 0 < b.re) (z : ℂ) {w : ℂ} (hw : w ≠ 0)
    (h1 : |w.im| < π * b.re) (h2 : |w.im| < π * b⁻¹.re) :
    DifferentiableAt ℂ (kernel b z) w := by
  have h := denom_ne_zero hb hw h1 h2
  unfold kernel
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) h

/-- The bound at the two ends of a horizontal strip in which the kernel is holomorphic. -/
theorem exists_tendsto_bound_kernel {b : ℂ} (hb : 0 < b.re) {z : ℂ}
    (hz : |z.im| < width b / 2) (Y : ℝ) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, |y| ≤ Y →
      ‖kernel b z (R + y * Complex.I)‖ ≤ B R ∧ ‖kernel b z (-R + y * Complex.I)‖ ≤ B R := by
  set δ : ℝ := width b - 2 * |z.im| with hδ
  have hδ0 : 0 < δ := by linarith
  have hi := inv_re_pos hb
  set C : ℝ := 4 * Real.exp (2 * |z.re| * Y + |b.im| * Y + |b⁻¹.im| * Y) with hC
  refine ⟨fun R => C * Real.exp (-δ * R), ?_, ?_⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ0))).const_mul C
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop hb).eventually_ge_atTop (1 + |b.im| * Y),
      (tendsto_id.const_mul_atTop hi).eventually_ge_atTop (1 + |b⁻¹.im| * Y)]
      with R hR h1 h2 y hy
    simp only [id_eq] at h1 h2
    have key : ∀ w : ℂ, |w.re| = R → w.im = y → ‖kernel b z w‖ ≤ C * Real.exp (-δ * R) := by
      intro w hre him
      have d1 := exp_le_norm_sinh_mul hb (w := w) (Y := Y) (by rwa [him])
        (by rw [hre]; linarith)
      have d2 := exp_le_norm_sinh_mul hi (w := w) (Y := Y) (by rwa [him])
        (by rw [hre]; linarith)
      rw [hre] at d1 d2
      have d3 : 1 ≤ ‖w‖ := by linarith [Complex.abs_re_le_norm w]
      have hD : Real.exp (-(|b.im| * Y)) * Real.exp (-(|b⁻¹.im| * Y)) *
          Real.exp (width b * R) / 4 ≤
          ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
        simp only [norm_mul, RCLike.norm_ofNat, div_eq_inv_mul w b]
        calc _ = 4 * (Real.exp (-(|b.im| * Y)) / 4 * Real.exp (b.re * R)) *
              (Real.exp (-(|b⁻¹.im| * Y)) / 4 * Real.exp (b⁻¹.re * R)) * 1 := by
              rw [width, add_mul, Real.exp_add]; ring
          _ ≤ _ := by gcongr
      rw [kernel, norm_div, Complex.norm_exp, StateIntegral.re_exponent, him]
      refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2
        (?_ : _ ≤ 2 * |z.re| * Y + 2 * |z.im| * R)) (by positivity) hD).trans (le_of_eq ?_)
      · have a2 : z.im * w.re ≤ |z.im| * R := by
          rw [← hre, ← abs_mul]; exact le_abs_self _
        nlinarith [le_abs_self (z.re * y), abs_mul z.re y,
          mul_le_mul_of_nonneg_left hy (abs_nonneg z.re)]
      · have e : -δ * R = 2 * |z.im| * R - width b * R := by rw [hδ]; ring
        rw [e, Real.exp_sub, hC]
        simp only [Real.exp_add, Real.exp_neg]
        field_simp
    have hR0 : 0 ≤ R := by linarith
    exact ⟨key _ (by simp [abs_of_nonneg hR0]) (by simp),
      key _ (by simp [abs_of_nonneg hR0]) (by simp)⟩

end AndersenKashaev
