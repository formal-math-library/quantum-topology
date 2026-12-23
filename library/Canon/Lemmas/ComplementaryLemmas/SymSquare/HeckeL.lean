import Canon.Lemmas.ComplementaryLemmas.SymSquare.Expansion
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# The L-function of the squares of the primary Gaussian integers

The sum of `x² N(x)⁻ˢ` over the primary Gaussian integers `x`, continued by the Mellin transform of
the square of the odd theta series.

## Main results

* `ComplementaryLemmas.CMForm.differentiable_heckeL`: the L-function is entire.
* `ComplementaryLemmas.CMForm.hasSum_heckeL`: it is the sum of its Dirichlet series for `Re s > 2`.
-/

open Complex
open scoped Real

namespace ComplementaryLemmas.Gaussian

/-- The primary number with `a + b = 4n + 1` and `a - b = 4m + 1`. -/
def ofSumSub (p : ℤ × ℤ) : GaussianInt :=
  ⟨2 * (p.1 + p.2) + 1, 2 * (p.1 - p.2)⟩

/-- Each primary number is given by its sum and difference of coordinates. -/
def sumSubEquiv : ℤ × ℤ ≃ {x : GaussianInt // IsPrimary x} where
  toFun p := ⟨ofSumSub p, by
    constructor <;> simp only [ofSumSub] <;> lia⟩
  invFun x := ((x.1.re + x.1.im) / 4, (x.1.re - x.1.im) / 4)
  left_inv := by
    rintro ⟨n, m⟩
    simp only [ofSumSub]
    ext <;> simp only <;> lia
  right_inv := by
    rintro ⟨x, hb, hk⟩
    refine Subtype.ext ?_
    simp only [ofSumSub]
    ext <;> simp only <;> lia

/-- The values of `sumSubEquiv`. -/
theorem coe_sumSubEquiv (p : ℤ × ℤ) : (sumSubEquiv p : GaussianInt) = ofSumSub p :=
  rfl

/-- The real part of the square of `ofSumSub`. -/
theorem re_sq_ofSumSub (p : ℤ × ℤ) :
    (ofSumSub p).re ^ 2 - (ofSumSub p).im ^ 2 = (4 * p.1 + 1) * (4 * p.2 + 1) := by
  simp only [ofSumSub]
  ring

/-- The norm of `ofSumSub`. -/
theorem two_mul_norm_ofSumSub (p : ℤ × ℤ) :
    2 * (ofSumSub p).norm = (4 * p.1 + 1) ^ 2 + (4 * p.2 + 1) ^ 2 := by
  rw [norm_eq]
  simp only [ofSumSub]
  ring

/-- The power sums, counted by norms, converge absolutely. -/
theorem summable_card_primaries {s : ℝ} (hs : 2 < s) :
    Summable fun n : ℕ ↦ ((primaries n).card : ℝ) * (n : ℝ) ^ (1 - s) := by
  have h1 := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * (s - 1)) (by linarith)
  have hinj : Function.Injective fun p : ℤ × ℤ ↦
      ![(sumSubEquiv p : GaussianInt).re, (sumSubEquiv p : GaussianInt).im] := by
    intro p q h
    refine sumSubEquiv.injective (Subtype.ext (Zsqrtd.ext ?_ ?_))
    · exact congrFun h 0
    · exact congrFun h 1
  have h2 : Summable fun p : ℤ × ℤ ↦
      (((sumSubEquiv p : GaussianInt).norm.natAbs : ℕ) : ℝ) ^ (1 - s) := by
    refine (h1.comp_injective hinj).of_nonneg_of_le (fun p ↦ by positivity) fun p ↦ ?_
    have hx := (sumSubEquiv p).2
    rw [Function.comp_apply]
    generalize (sumSubEquiv p : GaussianInt) = x at hx
    have h3 : ‖![x.re, x.im]‖ ^ 2 ≤ (x.norm.natAbs : ℝ) := by
      rw [EisensteinSeries.norm_eq_max_natAbs]
      have h4 : (max x.re.natAbs x.im.natAbs) ^ 2 ≤ x.norm.natAbs := by
        have h5 : ((x.norm.natAbs : ℕ) : ℤ) = x.re ^ 2 + x.im ^ 2 := by
          rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _), norm_eq]
        have h6 : x.norm.natAbs = x.re.natAbs ^ 2 + x.im.natAbs ^ 2 := by
          rw [← Nat.cast_inj (R := ℤ), h5]
          push_cast
          rw [sq_abs, sq_abs]
        rw [h6]
        rcases max_choice x.re.natAbs x.im.natAbs with h | h <;> rw [h] <;> lia
      exact_mod_cast h4
    have h4 : 0 < ‖![x.re, x.im]‖ := by
      rw [norm_pos_iff]
      intro h
      have h5 := hx.norm_emod_two
      rw [norm_eq, show x.re = 0 from congrFun h 0, show x.im = 0 from congrFun h 1] at h5
      simp at h5
    rw [show -(2 * (s - 1)) = ((2 : ℕ) : ℝ) * (1 - s) by push_cast; ring,
      Real.rpow_mul h4.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (pow_pos h4 2) h3 (by linarith)
  have h3 := hasSum_primaries sumSubEquiv (w := fun _ ↦ 1)
    (g := fun n ↦ (((n : ℝ) ^ (1 - s) : ℝ) : ℂ)) (S := _) (by
      simp only [one_mul]
      exact (Complex.hasSum_ofReal.2 h2.hasSum))
  refine (Complex.summable_ofReal.1 (h3.summable.congr fun n ↦ ?_))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- The power sums of squares are at most `n` times the number of primary numbers of norm `n`. -/
theorem norm_powerSum_two_le (n : ℕ) : ‖powerSum 2 n‖ ≤ (primaries n).card * n := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
  have h1 := GaussianInt.intCast_real_norm x
  rw [(mem_primaries.1 hx).2, Complex.normSq_eq_norm_sq] at h1
  rw [norm_pow, ← h1]
  push_cast
  exact le_rfl

/-- The Dirichlet series of the power sums of squares converges absolutely for `Re s > 2`. -/
theorem summable_powerSum_two {s : ℝ} (hs : 2 < s) :
    Summable fun n : ℕ ↦ ‖powerSum 2 n‖ / (n : ℝ) ^ s := by
  refine (summable_card_primaries hs).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [powerSum_eq_zero_of_even 2 Even.zero, norm_zero, zero_div]
    positivity
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]
    exact norm_powerSum_two_le n

end ComplementaryLemmas.Gaussian

namespace ComplementaryLemmas.CMForm

open Gaussian Filter Asymptotics

/-- The square of the odd theta series on the imaginary axis. -/
noncomputable def thetaSq (t : ℝ) : ℂ :=
  thetaOdd (I * t) ^ 2

/-- The square of the odd theta series is the theta series of the squares of the primary numbers. -/
theorem hasSum_thetaSq {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ powerSum 2 n * Real.exp (-π * (n / 2 : ℝ) * t)) (thetaSq t) := by
  have h0 : 0 < (I * (t : ℂ)).im := by simpa using ht
  have h1 := hasSum_mul (hasSum_thetaOdd h0) (hasSum_thetaOdd h0)
  have h2 (p : ℤ × ℤ) : ((((sumSubEquiv p : GaussianInt).re ^ 2 -
      (sumSubEquiv p : GaussianInt).im ^ 2 : ℤ)) : ℂ) *
        Real.exp (-π * ((sumSubEquiv p : GaussianInt).norm.natAbs / 2 : ℝ) * t) =
      (4 * p.1 + 1 : ℂ) * cexp (π * I * (4 * p.1 + 1) ^ 2 * (I * t) / 4) *
        ((4 * p.2 + 1 : ℂ) * cexp (π * I * (4 * p.2 + 1) ^ 2 * (I * t) / 4)) := by
    have h3 : 2 * (((ofSumSub p).norm.natAbs : ℕ) : ℂ) = (4 * p.1 + 1) ^ 2 + (4 * p.2 + 1) ^ 2 := by
      rw [GaussianInt.natCast_natAbs_norm]
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (two_mul_norm_ofSumSub p)
    rw [coe_sumSubEquiv, re_sq_ofSumSub, mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    congr 2
    linear_combination (-π * t / 4) * h3 -
      (π * t / 4) * ((4 * p.1 + 1) ^ 2 + (4 * p.2 + 1) ^ 2) * I_sq
  have h3 := hasSum_primaries sumSubEquiv (w := fun x ↦ ((x.re ^ 2 - x.im ^ 2 : ℤ) : ℂ))
    (g := fun n ↦ (Real.exp (-π * (n / 2 : ℝ) * t) : ℂ)) (h1.congr_fun h2)
  rw [thetaSq, sq]
  refine h3.congr_fun fun n ↦ ?_
  rw [sum_re_sq_primaries]

/-- The functional equation of the square of the odd theta series. -/
theorem thetaSq_one_div {t : ℝ} (ht : 0 < t) : thetaSq (1 / t) = t ^ 3 * thetaSq t := by
  have h0 : 0 < (I * (t : ℂ)).im := by simpa using ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 : I * ((1 / t : ℝ) : ℂ) = -1 / (I * t) := by
    push_cast
    field_simp
    rw [I_sq]
  have h2 := neg_I_mul_cpow_half_mul_self (mul_ne_zero I_ne_zero ht0)
  rw [thetaSq, thetaSq, h1, thetaOdd_neg_one_div h0]
  have h3 : -I * (I * t) = t := by
    linear_combination -t * I_sq
  rw [h3] at h2 ⊢
  linear_combination t ^ 2 * thetaOdd (I * t) ^ 2 * h2

/-- The square of the odd theta series is continuous on the positive half line. -/
theorem continuousOn_thetaSq : ContinuousOn thetaSq (Set.Ioi 0) := by
  intro t ht
  have h0 : 0 < (I * (t : ℂ)).im := by simpa using ht
  refine ContinuousAt.continuousWithinAt (ContinuousAt.pow ?_ 2)
  exact ContinuousAt.comp (f := fun t : ℝ ↦ I * (t : ℂ)) (differentiableAt_thetaOdd h0).continuousAt
    (by fun_prop)

/-- The square of the odd theta series decays faster than every power. -/
theorem isBigO_thetaSq (r : ℝ) : (fun t ↦ thetaSq t - 0) =O[atTop] (· ^ r) := by
  obtain ⟨C, hC⟩ := exists_norm_thetaOdd_le
  have h1 : thetaSq =O[atTop] fun t : ℝ ↦ Real.exp (-(π / 2) * t) := by
    refine IsBigO.of_bound (C ^ 2) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h2 := hC (I * t) (by simpa using ht)
    rw [thetaSq, norm_pow, Real.norm_eq_abs, Real.abs_exp]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    simp
    ring
  simp only [sub_zero]
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

/-- The pair of functions that gives the functional equation. -/
noncomputable def thetaSqPair : WeakFEPair ℂ where
  f := thetaSq
  g := thetaSq
  k := 3
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := continuousOn_thetaSq.locallyIntegrableOn measurableSet_Ioi
  hg_int := continuousOn_thetaSq.locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq t ht := by
    rw [thetaSq_one_div ht, smul_eq_mul, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    push_cast
    rfl
  hf_top := isBigO_thetaSq
  hg_top := isBigO_thetaSq

/-- The L-function of the squares of the primary Gaussian integers. -/
noncomputable def heckeL (s : ℂ) : ℂ :=
  (π / 2 : ℝ) ^ s * (Gamma s)⁻¹ * mellin thetaSq s

/-- It is an entire function. -/
theorem differentiable_heckeL : Differentiable ℂ heckeL := by
  have h1 : IsStrongFEPair thetaSqPair := ⟨rfl, rfl⟩
  have h2 : Differentiable ℂ (mellin thetaSq) := by
    have h3 := h1.differentiable_Λ
    rwa [h1.Λ_eq] at h3
  have h3 : Differentiable ℂ fun s : ℂ ↦ ((π / 2 : ℝ) : ℂ) ^ s :=
    fun s ↦ (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 (by positivity))))
  exact (h3.mul Complex.differentiable_one_div_Gamma).mul h2

/-- For `Re s > 2` it is the Dirichlet series of the power sums. -/
theorem hasSum_heckeL {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ powerSum 2 n / (n : ℂ) ^ s) (heckeL s) := by
  have hs0 : 0 < s.re := by linarith
  have h1 : Summable fun n : ℕ ↦ ‖powerSum 2 n‖ / (n / 2 : ℝ) ^ s.re := by
    refine ((summable_powerSum_two hs).mul_left ((2 : ℝ) ^ s.re)).congr fun n ↦ ?_
    rw [Real.div_rpow (Nat.cast_nonneg n) zero_le_two, div_div_eq_mul_div]
    ring
  have h2 := (hasSum_mellin_pi_mul (a := powerSum 2) (q := fun n : ℕ ↦ (n / 2 : ℝ)) (fun n ↦ ?_) hs0
    (fun t ht ↦ hasSum_thetaSq ht) h1).mul_left (((π / 2 : ℝ) : ℂ) ^ s * (Gamma s)⁻¹)
  · refine h2.congr_fun fun n ↦ ?_
    have hpi : (π : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]
      exact Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero)
    have h2s : (2 : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]
      exact Or.inl two_ne_zero
    have hΓ := Gamma_ne_zero_of_re_pos hs0
    have h3 : ((π / 2 : ℝ) : ℂ) ^ s = π ^ s / 2 ^ s := by
      rw [ofReal_div, div_cpow_ofReal_nonneg Real.pi_pos.le zero_le_two, ofReal_ofNat]
    have h4 : ((n / 2 : ℝ) : ℂ) ^ s = n ^ s / 2 ^ s := by
      rw [ofReal_div, div_cpow_ofReal_nonneg (Nat.cast_nonneg n) zero_le_two, ofReal_ofNat,
        ofReal_natCast]
    rw [h3, h4, cpow_neg]
    field_simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (powerSum_eq_zero_of_even 2 Even.zero)
    · exact Or.inr (by positivity)

end ComplementaryLemmas.CMForm
