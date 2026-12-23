/-
Polynomial images of the unit circle along a thin loop around a segment.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Thin polynomial loops around a segment

A complex polynomial can carry the unit circle uniformly close to a segment `[a, b]` of the real
axis, each half circle running once along the segment, the upper half strictly above and the
lower half strictly below it away from the ends.  The limit curve is
`M + K (log (1 + r z) - log (1 - r z))`, and the polynomial is a partial sum of its Taylor
series.

## Main results

* `Complex.exists_polynomial_thin_curve`.
-/

open Real Set Filter Topology

namespace Complex

/-- On the unit circle `‖1 + r z‖² = 1 + r² + 2 r Re z`. -/
theorem log_norm_one_add_ofReal_mul {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    Real.log ‖1 + r * z‖ = Real.log (1 + r ^ 2 + 2 * r * z.re) / 2 := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← one_pow (M := ℝ) 2, ← hz, Complex.sq_norm, normSq_apply]
    ring
  have h2 : ‖1 + (r : ℂ) * z‖ ^ 2 = 1 + r ^ 2 + 2 * r * z.re := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, add_im, one_im, mul_im]
    linear_combination r ^ 2 * h1
  rw [← h2, Real.log_pow]
  simp

/-- **A polynomial carries the circle close to a segment, run once in each direction.** The
parameter `s ∈ [0, π]` runs along the segment from `a` to `b` on both half circles; above the part
`[c, d]` the upper half circle is strictly in the upper half-plane, the lower one in the lower
half-plane. -/
theorem exists_polynomial_thin_curve {a b c d δ : ℝ} (hab : a < b) (hac : a < c) (hdb : d < b)
    (hδ : 0 < δ) :
    ∃ (P : Polynomial ℂ) (X : ℝ → ℝ), Continuous X ∧ Monotone X ∧ X 0 = a ∧ X π = b ∧
      ∀ s ∈ Icc 0 π, ‖P.eval (exp ((π - s : ℝ) * I)) - X s‖ ≤ δ ∧
        ‖P.eval (exp ((π + s : ℝ) * I)) - X s‖ ≤ δ ∧
        (X s ∈ Icc c d → 0 < (P.eval (exp ((π - s : ℝ) * I))).im ∧
          (P.eval (exp ((π + s : ℝ) * I))).im < 0) := by
  set L := (b - a) / 2 with hL
  set M := (a + b) / 2 with hM
  set K := δ / (4 * π) with hK
  have hK0 : 0 < K := by positivity
  have hL0 : 0 < L := by rw [hL]; linarith
  set E := Real.exp (L / K) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (div_pos hL0 hK0)
  set r := (E - 1) / (E + 1) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  -- the real part of the limit curve
  set G : ℝ → ℝ := fun t => M + K / 2 *
    (Real.log (1 + r ^ 2 - 2 * r * t) - Real.log (1 + r ^ 2 + 2 * r * t)) with hG
  set X : ℝ → ℝ := fun s => G (Real.cos (max 0 (min π s))) with hX
  have hpos : ∀ t : ℝ, |t| ≤ 1 → 0 < 1 + r ^ 2 - 2 * r * t ∧ 0 < 1 + r ^ 2 + 2 * r * t := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hr0.le,
      mul_le_mul_of_nonneg_left h2 hr0.le, mul_pos (sub_pos.2 hr1) (sub_pos.2 hr1)]
  have hclamp : ∀ s ∈ Icc (0 : ℝ) π, max 0 (min π s) = s := fun s hs => by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hXc : Continuous X := by
    have hcos : Continuous fun s : ℝ => Real.cos (max 0 (min π s)) := by fun_prop
    refine continuous_const.add (continuous_const.mul (Continuous.sub ?_ ?_))
    · exact Continuous.log (by fun_prop) fun s => (hpos _ (Real.abs_cos_le_one _)).1.ne'
    · exact Continuous.log (by fun_prop) fun s => (hpos _ (Real.abs_cos_le_one _)).2.ne'
  have hXm : Monotone X := by
    intro s t hst
    obtain ⟨p1, p2⟩ := hpos _ (Real.abs_cos_le_one (max 0 (min π s)))
    obtain ⟨q1, q2⟩ := hpos _ (Real.abs_cos_le_one (max 0 (min π t)))
    have hcos : Real.cos (max 0 (min π t)) ≤ Real.cos (max 0 (min π s)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (le_max_left _ _)
        (max_le pi_pos.le (min_le_left _ _)) (max_le_max le_rfl (min_le_min le_rfl hst))
    have h2 := mul_le_mul_of_nonneg_left hcos hr0.le
    simp only [hX, hG]
    gcongr
  have hlog : Real.log (1 + r) - Real.log (1 - r) = L / K := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have : (1 + r) / (1 - r) = E := by
      rw [hr]
      field_simp
      ring
    rw [this, hE, Real.log_exp]
  have hlog2 : ∀ x : ℝ, Real.log (x ^ 2) = 2 * Real.log x := fun x => by simp [Real.log_pow]
  have hKL : K * (L / K) = L := mul_div_cancel₀ L hK0.ne'
  have hX0 : X 0 = a := by
    simp only [hX, hG, hclamp 0 ⟨le_rfl, pi_pos.le⟩, Real.cos_zero, mul_one]
    rw [show 1 + r ^ 2 - 2 * r = (1 - r) ^ 2 by ring, show 1 + r ^ 2 + 2 * r = (1 + r) ^ 2 by ring,
      hlog2, hlog2]
    linear_combination (norm := (rw [hM, hL]; ring)) -hKL - K * hlog
  have hXπ : X π = b := by
    simp only [hX, hG, hclamp π ⟨pi_pos.le, le_rfl⟩, Real.cos_pi]
    rw [show 1 + r ^ 2 - 2 * r * -1 = (1 + r) ^ 2 by ring,
      show 1 + r ^ 2 + 2 * r * -1 = (1 - r) ^ 2 by ring, hlog2, hlog2]
    linear_combination (norm := (rw [hM, hL]; ring)) hKL + K * hlog
  -- the limit curve
  set γ : ℂ → ℂ := fun z => M + K * (log (1 + r * z) - log (1 - r * z)) with hγ
  have hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (1 + (r : ℂ) * z).re ∧ 0 < (1 - (r : ℂ) * z).re := fun z hz => by
    have h1 := abs_le.1 (hz ▸ abs_re_le_norm z)
    simp only [add_re, sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    constructor <;> nlinarith
  have hγre : ∀ z : ℂ, ‖z‖ = 1 → (γ z).re = G (-z.re) := fun z hz => by
    simp only [hγ, hG, add_re, mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, log_re]
    rw [sub_eq_add_neg (1 : ℂ), ← mul_neg, log_norm_one_add_ofReal_mul hz,
      log_norm_one_add_ofReal_mul (z := -z) (by rwa [norm_neg]), neg_re]
    ring_nf
  have hγim : ∀ z : ℂ, (γ z).im = K * ((1 + (r : ℂ) * z).arg - (1 - (r : ℂ) * z).arg) :=
    fun z => by simp [hγ, log_im]
  have hγsmall : ∀ z : ℂ, ‖z‖ = 1 → |(γ z).im| ≤ δ / 4 := fun z hz => by
    obtain ⟨h1, h2⟩ := hre z hz
    have e1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    have e2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
    rw [hγim, abs_mul, abs_of_pos hK0, show δ / 4 = K * π by rw [hK]; field_simp]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hK0.le
  have hγup : ∀ z : ℂ, 0 < z.im → 0 < (γ z).im := fun z hz => by
    have e1 : 0 ≤ (1 + (r : ℂ) * z).arg := arg_nonneg_iff.2 (by simp; positivity)
    have e2 : (1 - (r : ℂ) * z).arg < 0 := arg_neg_iff.2 (by simp; positivity)
    rw [hγim]
    exact mul_pos hK0 (by linarith)
  have hγlow : ∀ z : ℂ, z.im < 0 → (γ z).im < 0 := fun z hz => by
    have h := mul_neg_of_pos_of_neg hr0 hz
    have e1 : (1 + (r : ℂ) * z).arg < 0 := arg_neg_iff.2 (by simpa using h)
    have e2 : 0 ≤ (1 - (r : ℂ) * z).arg := arg_nonneg_iff.2 (by simpa using h.le)
    rw [hγim]
    exact mul_neg_of_pos_of_neg hK0 (by linarith)
  -- the two half circles
  set zu : ℝ → ℂ := fun s => exp ((π - s : ℝ) * I) with hzu
  set zl : ℝ → ℂ := fun s => exp ((π + s : ℝ) * I) with hzl
  have hnu : ∀ s, ‖zu s‖ = 1 := fun s => norm_exp_ofReal_mul_I _
  have hnl : ∀ s, ‖zl s‖ = 1 := fun s => norm_exp_ofReal_mul_I _
  have hzre : ∀ s, -(zu s).re = Real.cos s ∧ -(zl s).re = Real.cos s := fun s => by
    constructor
    · simp only [hzu, exp_ofReal_mul_I_re, Real.cos_pi_sub, neg_neg]
    · simp only [hzl, exp_ofReal_mul_I_re, add_comm π s, Real.cos_add_pi, neg_neg]
  have hzim : ∀ s ∈ Ioo 0 π, 0 < (zu s).im ∧ (zl s).im < 0 := fun s hs => by
    have h := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    constructor
    · simpa only [hzu, exp_ofReal_mul_I_im, Real.sin_pi_sub] using h
    · simpa only [hzl, exp_ofReal_mul_I_im, add_comm π s, Real.sin_add_pi, neg_lt_zero] using h
  have hγc : ∀ f : ℝ → ℂ, Continuous f → (∀ s, ‖f s‖ = 1) → Continuous fun s => γ (f s) :=
    fun f hf hn => continuous_const.add (continuous_const.mul
      (((continuous_const.add (continuous_const.mul hf)).clog fun s => Or.inl (hre _ (hn s)).1).sub
        ((continuous_const.sub (continuous_const.mul hf)).clog fun s =>
          Or.inl (hre _ (hn s)).2)))
  -- the margin over `[c, d]`
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > 0, ∀ s ∈ Icc 0 π, X s ∈ Icc c d →
      μ ≤ (γ (zu s)).im ∧ μ ≤ -(γ (zl s)).im := by
    set S := Icc 0 π ∩ X ⁻¹' Icc c d
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun s hs hs' => absurd (show s ∈ S from ⟨hs, hs'⟩) (by simp [hS])⟩
    obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_Icc.inter_right (isClosed_Icc.preimage hXc)).exists_isMinOn
      hS (f := fun s => min (γ (zu s)).im (-(γ (zl s)).im))
      ((continuous_im.comp (hγc zu (by fun_prop) hnu)).min
        (continuous_im.comp (hγc zl (by fun_prop) hnl)).neg).continuousOn
    have hs0' : s₀ ∈ Ioo 0 π := by
      refine ⟨lt_of_le_of_ne hs₀.1.1 ?_, lt_of_le_of_ne hs₀.1.2 ?_⟩ <;> intro h
      · exact absurd hs₀.2.1 (by rw [← h, hX0]; exact not_le.2 hac)
      · exact absurd hs₀.2.2 (by rw [h, hXπ]; exact not_le.2 hdb)
    refine ⟨_, lt_min (hγup _ (hzim s₀ hs0').1) (neg_pos.2 (hγlow _ (hzim s₀ hs0').2)),
      fun s hs hs' => ⟨(hmin ⟨hs, hs'⟩).trans (min_le_left _ _),
        (hmin ⟨hs, hs'⟩).trans (min_le_right _ _)⟩⟩
  -- a partial sum of the series
  set η := min (δ / 2) (μ / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, K * 2 * (r ^ (N + 1) * (1 - r)⁻¹) < η := by
    have h : Tendsto (fun N : ℕ => K * 2 * (r ^ (N + 1) * (1 - r)⁻¹)) atTop (𝓝 0) := by
      simpa using (((tendsto_add_atTop_iff_nat 1).2
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).mul_const (1 - r)⁻¹).const_mul (K * 2)
    exact (h.eventually_lt_const hη0).exists
  set P : Polynomial ℂ := Polynomial.C (M : ℂ) + Polynomial.C (K : ℂ) *
    ∑ j ∈ Finset.range (N + 1), Polynomial.C ((-1 : ℂ) ^ (j + 1) / j * ((r : ℂ) ^ j - (-r : ℂ) ^ j))
      * Polynomial.X ^ j with hP
  have hPeval : ∀ z : ℂ, P.eval z =
      M + K * (logTaylor (N + 1) (r * z) - logTaylor (N + 1) (-(r * z))) := fun z => by
    simp only [hP, logTaylor, ← Finset.sum_sub_distrib, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul (r : ℂ) z, mul_pow, mul_pow]
    ring
  have herr : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z - γ z‖ < η := fun z hz => by
    refine lt_of_le_of_lt ?_ hN
    have hn : ‖(r : ℂ) * z‖ = r := by simp [hz, abs_of_pos hr0]
    have hN1 : r ^ (N + 1) * (1 - r)⁻¹ / (N + 1) ≤ r ^ (N + 1) * (1 - r)⁻¹ :=
      div_le_self (mul_nonneg (pow_nonneg hr0.le _) (inv_nonneg.2 (by linarith))) (by simp)
    have h1 := norm_log_sub_logTaylor_le N (z := (r : ℂ) * z) (by rw [hn]; exact hr1)
    have h2 := norm_log_sub_logTaylor_le N (z := -((r : ℂ) * z)) (by rw [norm_neg, hn]; exact hr1)
    rw [norm_neg, hn, ← sub_eq_add_neg] at h2
    rw [hn] at h1
    have e : P.eval z - γ z = K * ((log (1 - r * z) - logTaylor (N + 1) (-(r * z))) -
        (log (1 + r * z) - logTaylor (N + 1) (r * z))) := by
      rw [hPeval, hγ]
      ring
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hK0, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    linarith [norm_sub_le (log (1 - r * z) - logTaylor (N + 1) (-(r * z)))
      (log (1 + r * z) - logTaylor (N + 1) (r * z))]
  refine ⟨P, X, hXc, hXm, hX0, hXπ, fun s hs => ?_⟩
  have key : ∀ z : ℂ, ‖z‖ = 1 → -z.re = Real.cos s → ‖P.eval z - X s‖ ≤ δ := fun z hz hzs => by
    have h1 : ‖γ z - X s‖ ≤ δ / 4 := by
      have h3 : (γ z).re = X s := by
        rw [hγre z hz, hzs, hX]
        simp only [hclamp s hs]
      have h2 : γ z - X s = ((γ z).im : ℂ) * I := Complex.ext (by simp [h3]) (by simp)
      rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact hγsmall z hz
    linarith [norm_sub_le_norm_sub_add_norm_sub (P.eval z) (γ z) (X s : ℂ), herr z hz,
      min_le_left (δ / 2) (μ / 2)]
  refine ⟨key _ (hnu s) (hzre s).1, key _ (hnl s) (hzre s).2, fun hsX => ?_⟩
  obtain ⟨h1, h2⟩ := hμ s hs hsX
  have e1 := (abs_le.1 ((abs_im_le_norm _).trans (herr _ (hnu s)).le))
  have e2 := (abs_le.1 ((abs_im_le_norm _).trans (herr _ (hnl s)).le))
  rw [sub_im] at e1 e2
  simp only [hzu] at h1 e1
  simp only [hzl] at h2 e2
  constructor <;> linarith [e1.1, e2.2, min_le_right (δ / 2) (μ / 2)]

end Complex
