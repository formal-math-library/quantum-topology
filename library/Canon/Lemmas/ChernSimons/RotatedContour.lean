/-
The eigenvalue integrand of a Seifert homology sphere on a contour rotated off the imaginary axis.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of ratios of hyperbolic sines on a rotated contour

Along a line through the origin that is not the imaginary axis the hyperbolic sine has no zero but
the origin, is at least the real part of its argument in modulus and at most `‖z‖ exp ‖z‖`. So a
ratio of `n` sines over `n - 2` sines is bounded there by a square times an exponential, and a
product of such ratios of differences against a Gaussian is absolutely integrable.

## Main results

* `RotatedContour.sinh_ne_zero`: the only zero on such a line.
* `RotatedContour.continuous_sinhRatio`: the ratio is continuous on the line, with value zero at
  the origin.
* `RotatedContour.integrable_gaussian_mul_prod_sinhRatio`: absolute convergence.
-/

open Complex Finset MeasureTheory Filter
open scoped Real Topology

noncomputable section

namespace RotatedContour

/-- The modulus of the hyperbolic sine is at least the modulus of the real part. -/
theorem abs_re_le_norm_sinh (z : ℂ) : |z.re| ≤ ‖sinh z‖ := by
  have h1 : ‖exp z‖ - ‖exp (-z)‖ ≤ 2 * ‖sinh z‖ := by
    rw [show (2 : ℝ) * ‖sinh z‖ = ‖2 * sinh z‖ by simp, two_sinh]
    exact norm_sub_norm_le _ _
  have h2 : ‖exp (-z)‖ - ‖exp z‖ ≤ 2 * ‖sinh z‖ := by
    rw [show (2 : ℝ) * ‖sinh z‖ = ‖2 * sinh z‖ by simp, two_sinh, norm_sub_rev]
    exact norm_sub_norm_le _ _
  simp only [norm_exp, neg_re] at h1 h2
  have e : Real.sinh z.re = (Real.exp z.re - Real.exp (-z.re)) / 2 := Real.sinh_eq _
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h]
    have := Real.self_le_sinh_iff.2 h
    linarith
  · rw [abs_of_nonpos h]
    have := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
    rw [Real.sinh_neg] at this
    linarith

/-- The modulus of the hyperbolic sine is at most `‖z‖ exp ‖z‖`. -/
theorem norm_sinh_le (z : ℂ) : ‖sinh z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have key : ∀ w : ℂ, ‖exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun w => by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  have h := norm_sub_le (exp z - 1) (exp (-z) - 1)
  rw [sub_sub_sub_cancel_right, ← two_sinh, norm_mul, Complex.norm_ofNat] at h
  have h1 := key z
  have h2 := key (-z)
  rw [norm_neg] at h2
  linarith

/-- Off the imaginary axis the only zero of the hyperbolic sine on a line through the origin is
the origin. -/
theorem sinh_ne_zero {ω : ℂ} (hω : ω.re ≠ 0) {t : ℝ} (ht : t ≠ 0) : sinh (ω * t / 2) ≠ 0 := by
  intro h
  have h' := abs_re_le_norm_sinh (ω * t / 2)
  rw [h, norm_zero, abs_nonpos_iff] at h'
  simp [hω, ht] at h'

variable {ι : Type*} [Fintype ι]

/-- The ratio of the sines of the fractions of the argument over the power of the sine. -/
def sinhRatio (p : ι → ℕ) (k : ℕ) (z : ℂ) : ℂ :=
  (∏ m, 2 * sinh (z / (2 * p m))) / (2 * sinh (z / 2)) ^ k

/-- The bound of the ratio on the lines whose directions are bounded and stay away from the
imaginary axis. -/
theorem norm_sinhRatio_le_of_norm_le (p : ι → ℕ) {k : ℕ} (hk : k + 2 = Fintype.card ι) {δ : ℝ}
    (hδ : 0 < δ) (R : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ ω : ℂ, ‖ω‖ ≤ R → δ ≤ |ω.re| →
      ∀ t : ℝ, ‖sinhRatio p k (ω * t)‖ ≤ C * t ^ 2 * Real.exp (c * |t|) := by
  refine ⟨(∏ m, |R| / p m) / δ ^ k, ∑ m, |R| / p m / 2, by positivity, by positivity,
    fun ω hR hω t => ?_⟩
  have hre : ω.re ≠ 0 := abs_pos.1 (hδ.trans_le hω)
  rcases eq_or_ne t 0 with rfl | ht
  · simp [sinhRatio, ← hk]
  have hnum : ‖∏ m, 2 * sinh (ω * t / (2 * p m))‖ ≤
      (∏ m, |R| / p m) * |t| ^ (k + 2) * Real.exp ((∑ m, |R| / p m / 2) * |t|) := by
    rw [norm_prod, hk, ← card_univ, ← prod_const, ← prod_mul_distrib, Finset.sum_mul,
      Real.exp_sum, ← prod_mul_distrib]
    refine Finset.prod_le_prod (fun m _ => norm_nonneg _) fun m _ => ?_
    have e : ‖ω * t / (2 * p m)‖ ≤ |R| / p m / 2 * |t| := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, div_div, div_mul_eq_mul_div, mul_comm (p m : ℝ)]
      gcongr
      exact hR.trans (le_abs_self R)
    rw [norm_mul, Complex.norm_ofNat]
    calc 2 * ‖sinh (ω * t / (2 * p m))‖
        ≤ 2 * (‖ω * t / (2 * p m)‖ * Real.exp ‖ω * t / (2 * p m)‖) := by
          gcongr
          exact norm_sinh_le _
      _ ≤ 2 * (|R| / p m / 2 * |t| * Real.exp (|R| / p m / 2 * |t|)) := by gcongr
      _ = _ := by ring
  have hden : δ ^ k * |t| ^ k ≤ ‖(2 * sinh (ω * t / 2)) ^ k‖ := by
    rw [norm_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [norm_mul, Complex.norm_ofNat]
    have h := abs_re_le_norm_sinh (ω * t / 2)
    have e : |(ω * t / 2).re| = |ω.re| * |t| / 2 := by simp [abs_div, abs_mul]
    rw [e] at h
    nlinarith [mul_le_mul_of_nonneg_right hω (abs_nonneg t)]
  have hpos : 0 < δ ^ k * |t| ^ k := mul_pos (pow_pos hδ k) (pow_pos (abs_pos.2 ht) k)
  rw [sinhRatio, norm_div]
  refine (div_le_div₀ (by positivity) hnum hpos hden).trans (le_of_eq ?_)
  generalize ∏ m, |R| / (p m : ℝ) = A
  generalize ∑ m, |R| / (p m : ℝ) / 2 = B
  rw [pow_add, sq_abs]
  field_simp

/-- The bound of the ratio on the line of direction `ω`. -/
theorem norm_sinhRatio_le {ω : ℂ} (hω : ω.re ≠ 0) (p : ι → ℕ) {k : ℕ}
    (hk : k + 2 = Fintype.card ι) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ t : ℝ, ‖sinhRatio p k (ω * t)‖ ≤ C * t ^ 2 * Real.exp (c * |t|) :=
  let ⟨C, c, hC, hc, h⟩ := norm_sinhRatio_le_of_norm_le p hk (abs_pos.2 hω) ‖ω‖
  ⟨C, c, hC, hc, h ω le_rfl le_rfl⟩

/-- The ratio is continuous on the line, with the value zero at the origin. -/
theorem continuous_sinhRatio {ω : ℂ} (hω : ω.re ≠ 0) (p : ι → ℕ) {k : ℕ}
    (hk : k + 2 = Fintype.card ι) : Continuous fun t : ℝ => sinhRatio p k (ω * t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · obtain ⟨C, c, -, -, hb⟩ := norm_sinhRatio_le hω p hk
    have h0 : sinhRatio p k (ω * (0 : ℝ)) = 0 := by
      simpa using hb 0
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hb ?_
    have h := (show Continuous fun t : ℝ => C * t ^ 2 * Real.exp (c * |t|) by fun_prop).tendsto 0
    simpa using h
  · unfold sinhRatio
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ ?_)
    exact mul_ne_zero two_ne_zero (sinh_ne_zero hω ht)

variable {N : ℕ}

/-- A product over the pairs of ratios of differences is bounded by an exponential in the sum of
the moduli, on the lines whose directions are bounded and stay away from the imaginary axis. -/
theorem norm_prod_sinhRatio_le_of_norm_le (p : ι → ℕ) {k : ℕ} (hk : k + 2 = Fintype.card ι)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ C c : ℝ, ∀ ω : ℂ, ‖ω‖ ≤ R → δ ≤ |ω.re| → ∀ x : Fin N → ℝ,
      ‖∏ i, ∏ j ∈ Ioi i, sinhRatio p k (ω * (x i - x j : ℝ))‖ ≤
        C * Real.exp (c * ∑ i, |x i|) := by
  obtain ⟨C, c, hC, hc, hb⟩ := norm_sinhRatio_le_of_norm_le p hk hδ R
  refine ⟨(2 * C) ^ (∑ i : Fin N, (Ioi i).card), (c + 1) * (∑ i : Fin N, (Ioi i).card : ℕ),
    fun ω hR hω x => ?_⟩
  set s := ∑ i, |x i| with hs
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => abs_nonneg _
  have h1 : ∀ i : Fin N, ∀ j ∈ Ioi i, ‖sinhRatio p k (ω * (x i - x j : ℝ))‖ ≤
      2 * C * Real.exp ((c + 1) * s) := by
    intro i j hj
    have hd : |x i - x j| ≤ s := by
      refine (abs_sub (x i) (x j)).trans ?_
      rw [hs, ← sum_pair (f := fun a => |x a|) (ne_of_lt (mem_Ioi.1 hj))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => abs_nonneg _
    refine (hb ω hR hω _).trans ?_
    have hq : (x i - x j) ^ 2 ≤ 2 * Real.exp |x i - x j| := by
      have := Real.quadratic_le_exp_of_nonneg (abs_nonneg (x i - x j))
      rw [sq_abs] at this
      nlinarith [abs_nonneg (x i - x j), this]
    calc C * (x i - x j) ^ 2 * Real.exp (c * |x i - x j|)
        ≤ C * (2 * Real.exp |x i - x j|) * Real.exp (c * |x i - x j|) := by gcongr
      _ = 2 * C * Real.exp ((c + 1) * |x i - x j|) := by
          rw [show (c + 1) * |x i - x j| = |x i - x j| + c * |x i - x j| by ring, Real.exp_add]
          ring
      _ ≤ 2 * C * Real.exp ((c + 1) * s) := by gcongr
  rw [norm_prod]
  calc ∏ i, ‖∏ j ∈ Ioi i, sinhRatio p k (ω * (x i - x j : ℝ))‖
      ≤ ∏ i : Fin N, (2 * C * Real.exp ((c + 1) * s)) ^ (Ioi i).card := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod, ← prod_const]
        exact Finset.prod_le_prod (fun j _ => norm_nonneg _) (h1 i)
    _ = _ := by
        rw [prod_pow_eq_pow_sum, mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring

/-- A product over the pairs of ratios of differences is bounded by an exponential in the sum of
the moduli. -/
theorem norm_prod_sinhRatio_le {ω : ℂ} (hω : ω.re ≠ 0) (p : ι → ℕ) {k : ℕ}
    (hk : k + 2 = Fintype.card ι) :
    ∃ C c : ℝ, ∀ x : Fin N → ℝ,
      ‖∏ i, ∏ j ∈ Ioi i, sinhRatio p k (ω * (x i - x j : ℝ))‖ ≤
        C * Real.exp (c * ∑ i, |x i|) :=
  let ⟨C, c, h⟩ := norm_prod_sinhRatio_le_of_norm_le p hk (abs_pos.2 hω) ‖ω‖
  ⟨C, c, h ω le_rfl le_rfl⟩

/-- The Gaussian times an exponential in the modulus is integrable. -/
theorem integrable_gaussian_mul_exp_abs {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable fun t : ℝ => Real.exp (-b * t ^ 2) * Real.exp (c * |t|) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul
    (Real.exp (c ^ 2 / (2 * b)))) (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : 0 ≤ (b * |t| - c) ^ 2 / (2 * b) := by positivity
  rw [sub_sq, mul_pow, sq_abs] at h
  field_simp at h ⊢
  nlinarith

/-- **Absolute convergence**: a Gaussian with positive width times the product over the pairs of
the ratios of differences on a rotated contour is integrable over `ℝ^N`. -/
theorem integrable_gaussian_mul_prod_sinhRatio {ω : ℂ} (hω : ω.re ≠ 0) (p : ι → ℕ) {k : ℕ}
    (hk : k + 2 = Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : Fin N → ℝ => cexp (-(b : ℂ) * ∑ i, (x i : ℂ) ^ 2) *
      ∏ i, ∏ j ∈ Ioi i, sinhRatio p k (ω * (x i - x j : ℝ)) := by
  obtain ⟨C, c, h⟩ := norm_prod_sinhRatio_le (N := N) hω p hk
  have hg : Integrable fun x : Fin N → ℝ =>
      C * ∏ i, (Real.exp (-b * x i ^ 2) * Real.exp (c * |x i|)) :=
    (Integrable.fintype_prod fun _ => integrable_gaussian_mul_exp_abs hb c).const_mul C
  refine hg.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · refine (by fun_prop : Continuous fun x : Fin N → ℝ =>
      cexp (-(b : ℂ) * ∑ i, (x i : ℂ) ^ 2)).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (continuous_sinhRatio hω p hk).comp (by fun_prop)
  · have e : ‖cexp (-(b : ℂ) * ∑ i, (x i : ℂ) ^ 2)‖ = Real.exp (∑ i, -b * x i ^ 2) := by
      rw [norm_exp, ← mul_sum]
      congr 1
      simp [← ofReal_pow, ← ofReal_sum]
    rw [norm_mul, e, prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h x) (Real.exp_nonneg _)).trans (le_of_eq ?_)
    rw [← mul_sum]
    ring

end RotatedContour

end
