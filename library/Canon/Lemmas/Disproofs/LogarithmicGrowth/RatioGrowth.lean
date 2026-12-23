/-
The growth of the quantum invariants of the tree of rings.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.InvariantNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The growth of the quantum invariants of the tree of rings

The quotient of the invariants of the tree of rings and of the unknot with the framing `0` grows
faster than a power of the level, and slower than every larger power.
-/

namespace Disproofs

open Filter Asymptotics
open scoped Real Topology

/-- The absolute value of the quotient of the two invariants at `exp (πi / 2 r)`, where
`y = |q - q⁻¹|`. -/
noncomputable def ratioNorm (r : ℕ) (y : ℝ) : ℝ :=
  65536 * r ^ 3 * |tanSum r| / y ^ 7 / (√(32 * r) / y) ^ treeRank / (8 * r / y ^ 2)

/-- The exponent of the level in the growth of the quotient. -/
noncomputable def ratioExponent : ℝ :=
  8 - 3 * treeRank / 2

theorem ratioNorm_eq {r : ℕ} (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    ratioNorm r y = 8192 / √32 ^ treeRank * (r * y) ^ ((treeRank : ℤ) - 5) * (|tanSum r| / r) *
      (r : ℝ) ^ ratioExponent := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r : ℝ) ^ ratioExponent = r ^ 8 / (r ^ treeRank * √r ^ treeRank) := by
    rw [ratioExponent, show (8 : ℝ) - 3 * treeRank / 2 = 8 - (treeRank + 1 / 2 * treeRank) by ring,
      Real.rpow_sub hr0, Real.rpow_add hr0, Real.rpow_mul hr0.le, Real.rpow_natCast,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    norm_cast
  have h2 : √(32 * r) = √32 * √r := Real.sqrt_mul (by norm_num) _
  have h3 : (0 : ℝ) < √32 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (0 : ℝ) < √r := Real.sqrt_pos.2 hr0
  rw [ratioNorm, h1, h2, zpow_sub₀ (by positivity), zpow_natCast,
    show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
  simp only [div_pow, mul_pow]
  field_simp
  ring

theorem norm_exp_sub {r : ℕ} (hr : 0 < r) :
    ‖Complex.exp (π * Complex.I / r) ^ (1 : ℤ) - Complex.exp (π * Complex.I / r) ^ (-1 : ℤ)‖ =
      2 * Real.sin (π / r) := by
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Complex.exp (π * Complex.I / r) ^ (1 : ℤ) - Complex.exp (π * Complex.I / r) ^ (-1 : ℤ) =
      2 * Complex.I * ((Real.sin (π / r) : ℝ) : ℂ) := by
    rw [zpow_one, zpow_neg_one, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [show (π : ℂ) * Complex.I / r = π / r * Complex.I by ring, neg_mul]
    linear_combination (Complex.exp (π / r * Complex.I) - Complex.exp (-(π / r * Complex.I))) *
      Complex.I_sq
  have h2 : 0 ≤ Real.sin (π / r) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le hr0)
  rw [h1, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg h2, mul_one]

theorem tendsto_mul_sin : Tendsto (fun r : ℕ => (r : ℝ) * (2 * Real.sin (π / r))) atTop
    (𝓝 (2 * π)) := by
  have h1 : Tendsto (fun r : ℕ => π / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := ((Real.continuous_sinc.tendsto 0).comp h1).const_mul (2 * π)
  rw [Real.sinc_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [Function.comp_apply, Real.sinc_of_ne_zero (by positivity)]
  field_simp

theorem sin_pi_div_pos {r : ℕ} (hr : 2 ≤ r) : 0 < Real.sin (π / r) := by
  have hr0 : (1 : ℝ) < r := by exact_mod_cast hr
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hr0)

/-- The factor that is neither the sum of tangents nor the power of the level has a limit. -/
theorem tendsto_ratioFactor : Tendsto (fun r : ℕ => 8192 / √32 ^ treeRank *
    ((r : ℝ) * (2 * Real.sin (π / r))) ^ ((treeRank : ℤ) - 5)) atTop
      (𝓝 (8192 / √32 ^ treeRank * (2 * π) ^ ((treeRank : ℤ) - 5))) :=
  (tendsto_mul_sin.zpow₀ _ (Or.inl (by positivity))).const_mul _

/-- The quotient of the invariants grows faster than the power `ratioExponent`. -/
theorem tendsto_ratioNorm_div : Tendsto (fun r : ℕ => ratioNorm r (2 * Real.sin (π / r)) /
    (r : ℝ) ^ ratioExponent) atTop atTop := by
  refine (tendsto_ratioFactor.pos_mul_atTop (by positivity)
    (tendsto_abs_atTop_atTop.comp tendsto_tanSum_div)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [ratioNorm_eq (by omega) (mul_pos two_pos (sin_pi_div_pos hr)), Function.comp_apply, abs_div,
    abs_of_pos hr0, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr0 _).ne']

/-- The quotient of the invariants grows slower than every larger power. -/
theorem ratioNorm_isLittleO {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℕ => ratioNorm r (2 * Real.sin (π / r))) =o[atTop]
      fun r : ℕ => (r : ℝ) ^ (ratioExponent + ε) := by
  have h1 : (fun r : ℕ => 8192 / √32 ^ treeRank * ((r : ℝ) * (2 * Real.sin (π / r))) ^
      ((treeRank : ℤ) - 5) * (tanSum r / r) * (r : ℝ) ^ ratioExponent) =o[atTop]
        fun r : ℕ => 1 * (r : ℝ) ^ ε * (r : ℝ) ^ ratioExponent :=
    ((tendsto_ratioFactor.isBigO_one ℝ).mul_isLittleO (tanSum_div_isLittleO hε)).mul_isBigO
      (isBigO_refl _ _)
  refine (h1.norm_left.congr' ?_ ?_)
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h2 := sin_pi_div_pos hr
    rw [ratioNorm_eq (by omega) (mul_pos two_pos h2), norm_mul, norm_mul, Real.norm_of_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg hr0.le]
    positivity
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [one_mul, add_comm, Real.rpow_add hr0]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
