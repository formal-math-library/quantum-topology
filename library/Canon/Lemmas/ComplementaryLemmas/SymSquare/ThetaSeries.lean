import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# An odd theta series and the three even ones

The odd theta series `∑ (4n + 1) exp(πi(4n + 1)²z/4)` and the even theta series
`∑ exp(πi(n + 1/2)²z)`, `∑ exp(πin²z)`, `∑ (-1)ⁿ exp(πin²z)`, with their transformation under
`z ↦ z + 1` and `z ↦ -1/z` and their size near `i∞`.
-/

open Complex
open scoped Real

namespace ComplementaryLemmas.CMForm

/-- The odd theta series `∑ (4n + 1) exp(πi(4n + 1)²z/4)`, written with Mathlib's derivative of the
two-variable theta function; see `hasSum_thetaOdd`. -/
noncomputable def thetaOdd (z : ℂ) : ℂ :=
  -(4 * π : ℂ)⁻¹ * jacobiTheta₂' (1 / 4) (z / 4)

/-- The theta series `∑ exp(πi(n + 1/2)²z)`. -/
noncomputable def thetaTwo (z : ℂ) : ℂ :=
  cexp (π * I * z / 4) * jacobiTheta₂ (z / 2) z

/-- The theta series `∑ exp(πin²z)`. -/
noncomputable def thetaThree (z : ℂ) : ℂ :=
  jacobiTheta₂ 0 z

/-- The theta series `∑ (-1)ⁿ exp(πin²z)`. -/
noncomputable def thetaFour (z : ℂ) : ℂ :=
  jacobiTheta₂ (1 / 2) z

/-! ### The series -/

/-- The odd integers: the numbers `4n + 1` and their negatives. -/
def signedOdd (p : ℤ × Bool) : ℤ :=
  if p.2 then 4 * p.1 + 1 else -(4 * p.1 + 1)

/-- Every odd integer is written in one way as `4n + 1` or `-(4n + 1)`. -/
theorem signedOdd_injective : Function.Injective signedOdd := by
  rintro ⟨n, b⟩ ⟨m, c⟩ h
  cases b <;> cases c <;> simp only [signedOdd, if_true, Bool.false_eq_true, if_false] at h <;>
    first
    | (exfalso; lia)
    | (rw [show n = m by lia])

/-- The fourth power of `i` is one, as an integral power. -/
theorem I_zpow_four : (I : ℂ) ^ (4 : ℤ) = 1 := by
  exact_mod_cast I_pow_four

/-- The odd theta series is `∑ (4n + 1) exp(πi(4n + 1)²z/4)`. -/
theorem hasSum_thetaOdd {z : ℂ} (hz : 0 < z.im) : HasSum
    (fun n : ℤ ↦ (4 * n + 1 : ℂ) * cexp (π * I * (4 * n + 1) ^ 2 * z / 4)) (thetaOdd z) := by
  have hz' : 0 < (z / 4).im := by
    rw [Complex.div_ofNat_im]
    positivity
  let a (k : ℤ) : ℂ := jacobiTheta₂'_term k (1 / 4) (z / 4)
  have h1 : HasSum a (jacobiTheta₂' (1 / 4) (z / 4)) := hasSum_jacobiTheta₂'_term _ hz'
  have h2 : HasSum (fun k ↦ a (-k)) (jacobiTheta₂' (1 / 4) (z / 4)) :=
    (Equiv.neg ℤ).hasSum_iff.2 h1
  have h3 := ((h1.add h2).mul_left (-(8 * π : ℂ)⁻¹))
  have h4 (k : ℤ) : a k + a (-k) = 2 * π * I * k * cexp (π * I * k ^ 2 * z / 4) *
      (I ^ k - I ^ (-k)) := by
    simp only [a, jacobiTheta₂'_term, jacobiTheta₂_term]
    have e1 (k : ℤ) : cexp (2 * π * I * k * (1 / 4)) = I ^ k := by
      rw [show 2 * π * I * k * (1 / 4) = k * (π / 2 * I) by ring, Complex.exp_int_mul,
        Complex.exp_pi_div_two_mul_I]
    rw [Complex.exp_add, Complex.exp_add, e1, e1]
    push_cast
    rw [neg_sq, show π * I * (k : ℂ) ^ 2 * (z / 4) = π * I * k ^ 2 * z / 4 by ring]
    ring
  have h0 : thetaOdd z = -(8 * π : ℂ)⁻¹ *
      (jacobiTheta₂' (1 / 4) (z / 4) + jacobiTheta₂' (1 / 4) (z / 4)) := by
    rw [thetaOdd, ← two_mul, ← mul_assoc, show (8 * π : ℂ) = 2 * (4 * π) by ring, mul_inv]
    ring
  rw [← h0, ← signedOdd_injective.hasSum_iff] at h3
  · refine h3.prod_fiberwise fun n ↦ ?_
    have hI : I ^ (4 * n + 1) = I := by
      rw [zpow_add₀ I_ne_zero, zpow_mul, I_zpow_four, one_zpow, one_mul, zpow_one]
    have hI' : I ^ (-(4 * n + 1)) = -I := by rw [zpow_neg, hI, inv_I]
    have h6 := hasSum_fintype
      (fun b : Bool ↦ ((fun i ↦ -(8 * π : ℂ)⁻¹ * (a i + a (-i))) ∘ signedOdd) (n, b))
    rw [Fintype.sum_bool] at h6
    refine (congrArg (HasSum _) ?_).mp h6
    simp only [Function.comp_apply, signedOdd, if_true, Bool.false_eq_true, if_false, h4, neg_neg,
      hI, hI']
    push_cast
    rw [neg_sq]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · intro k hk
    have hev : Even k := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      obtain ⟨m, rfl⟩ := hodd
      refine hk ?_
      obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
      · exact ⟨(j, true), by simp [signedOdd]; ring⟩
      · exact ⟨(-j - 1, false), by simp [signedOdd]; ring⟩
    obtain ⟨m, rfl⟩ := hev
    have : I ^ (m + m) = I ^ (-(m + m)) := by
      rw [← two_mul, ← mul_neg, zpow_mul, zpow_mul,
        show (I : ℂ) ^ (2 : ℤ) = -1 by exact_mod_cast I_sq, zpow_neg, ← inv_zpow, inv_neg_one]
    rw [h4, this, sub_self, mul_zero, mul_zero]

/-- The series of `thetaFour`. -/
theorem hasSum_thetaFour {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * I * n ^ 2 * z)) (thetaFour z) := by
  refine (hasSum_jacobiTheta₂_term (1 / 2) hz).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, Complex.exp_add]
  congr 1
  rw [show 2 * π * I * n * (1 / 2) = n * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

/-! ### Transformation under `z ↦ -1/z` -/

/-- The point `-1/z` lies in the upper half plane. -/
theorem im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.2 fun h ↦ by simp [h] at hz)

/-- The square root of a quarter of a number is half its square root. -/
theorem div_four_cpow_half {w : ℂ} (hw : w ≠ 0) :
    (w / 4) ^ (1 / 2 : ℂ) = w ^ (1 / 2 : ℂ) / 2 := by
  have h1 : w / 4 = ((1 / 4 : ℝ) : ℂ) * w := by push_cast; ring
  have h2 : Real.exp (Real.log (1 / 4) * (1 / 2)) = 2⁻¹ := by
    rw [← Real.rpow_def_of_pos (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = 2⁻¹ ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : cexp (Real.log (1 / 4) * (1 / 2)) = 2⁻¹ := by
    rw [show (Real.log (1 / 4) * (1 / 2) : ℂ) = ((Real.log (1 / 4) * (1 / 2) : ℝ) : ℂ) by
      push_cast; rfl, ← ofReal_exp, h2]
    push_cast
    rfl
  rw [h1, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) hw),
    log_ofReal_mul (by norm_num) hw, add_mul, Complex.exp_add, h3, cpow_def_of_ne_zero hw]
  ring

/-- The square of the square root of `-iz`. -/
theorem neg_I_mul_cpow_half_mul_self {z : ℂ} (hz : z ≠ 0) :
    (-I * z) ^ (1 / 2 : ℂ) * (-I * z) ^ (1 / 2 : ℂ) = -I * z := by
  rw [← cpow_add _ _ (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz), add_halves, cpow_one]

/-- The odd theta series at `-1/z`: it has weight `3/2`. -/
theorem thetaOdd_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    thetaOdd (-1 / z) = (-I * z) * (-I * z) ^ (1 / 2 : ℂ) * thetaOdd z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0
  have hw' : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ hw ((cpow_eq_zero_iff _ _).1 h).1
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have him := im_neg_one_div_pos hz
  have him' : 0 < (-1 / (z / 4)).im := by
    rw [show -1 / (z / 4) = (4 : ℝ) * (-1 / z) by push_cast; field_simp, im_ofReal_mul]
    positivity
  have h1 := ((hasSum_jacobiTheta₂'_term ((1 / 4) / (z / 4)) him').sub
    ((hasSum_jacobiTheta₂_term ((1 / 4) / (z / 4)) him').mul_left
      (2 * π * I * (1 / 4)))).mul_left (cexp (-π * I * (1 / 4) ^ 2 / (z / 4)))
  have h2 := (Equiv.neg ℤ).hasSum_iff.2 h1
  have h3 := (hasSum_thetaOdd him).mul_left (-(π * I / 2))
  have h4 := h2.unique (h3.congr_fun fun n ↦ ?_)
  · have h5 := jacobiTheta₂'_functional_equation (1 / 4) (z / 4)
    have h6 : -I * (z / 4) = -I * z / 4 := by ring
    rw [h6, div_four_cpow_half hw] at h5
    have h7 := h5.trans (show _ = (cexp (-π * I * (1 / 4) ^ 2 / (z / 4)) *
      (jacobiTheta₂' (1 / 4 / (z / 4)) (-1 / (z / 4)) -
        2 * π * I * (1 / 4) * jacobiTheta₂ (1 / 4 / (z / 4)) (-1 / (z / 4)))) /
          ((-I * z) ^ (1 / 2 : ℂ) / 2 * (z / 4)) by ring)
    rw [h4] at h7
    rw [thetaOdd.eq_def z, h7]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · simp only [Function.comp_apply, Equiv.neg_apply, jacobiTheta₂'_term, jacobiTheta₂_term]
    rw [← sub_mul, mul_left_comm, ← Complex.exp_add, ← mul_assoc]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      field_simp
      ring

/-- The first even theta series at `-1/z`. -/
theorem thetaTwo_neg_one_div {z : ℂ} (hz : z ≠ 0) :
    thetaTwo (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * thetaFour z := by
  have hw' : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz ((cpow_eq_zero_iff _ _).1 h).1
  rw [thetaFour, jacobiTheta₂_functional_equation, thetaTwo,
    ← jacobiTheta₂_neg_left (-1 / z / 2), ← mul_assoc, ← mul_assoc, mul_one_div_cancel hw', one_mul]
  congr 2 <;> ring

/-- The second even theta series at `-1/z`. -/
theorem thetaThree_neg_one_div {z : ℂ} (hz : z ≠ 0) :
    thetaThree (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * thetaThree z := by
  have hw' : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz ((cpow_eq_zero_iff _ _).1 h).1
  rw [thetaThree, thetaThree, jacobiTheta₂_functional_equation 0 z, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel hw', one_mul, zero_div, zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, one_mul]

/-- The third even theta series at `-1/z`. -/
theorem thetaFour_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    thetaFour (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * thetaTwo z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h := thetaTwo_neg_one_div (div_ne_zero (neg_ne_zero.2 one_ne_zero) hz0)
  rw [show -1 / (-1 / z) = z by field_simp, show -I * (-1 / z) = (-I * z)⁻¹ by
    rw [mul_inv, inv_neg, inv_I]; ring, inv_cpow] at h
  · rw [h, mul_inv_cancel_left₀]
    exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0 ((cpow_eq_zero_iff _ _).1 h).1
  · rw [Ne, arg_eq_pi_iff, not_and_or]
    refine Or.inl (not_lt.2 ?_)
    simpa using hz.le

/-! ### Transformation under `z ↦ z + 1` -/

/-- The odd theta series at `z + 1`. -/
theorem thetaOdd_add_one {z : ℂ} (hz : 0 < z.im) :
    thetaOdd (z + 1) = cexp (π * I / 4) * thetaOdd z := by
  have hz' : 0 < (z + 1).im := by simpa using hz
  refine (hasSum_thetaOdd hz').unique (((hasSum_thetaOdd hz).mul_left _).congr_fun fun n ↦ ?_)
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨2 * n ^ 2 + n, by push_cast; ring⟩

/-- The first even theta series at `z + 1`. -/
theorem thetaTwo_add_one (z : ℂ) : thetaTwo (z + 1) = cexp (π * I / 4) * thetaTwo z := by
  rw [thetaTwo, thetaTwo, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    ring
  · refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
    refine ⟨m, ?_⟩
    have hm' : (n : ℂ) * (n + 1) = m + m := by exact_mod_cast hm
    linear_combination (π * I) * hm'

/-- The second even theta series at `z + 1` is the third. -/
theorem thetaThree_add_one (z : ℂ) : thetaThree (z + 1) = thetaFour z := by
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  refine ⟨m, ?_⟩
  have hm' : (n : ℂ) * (n - 1) = m + m := by exact_mod_cast hm
  linear_combination (π * I) * hm'

/-- The third even theta series at `z + 1` is the second. -/
theorem thetaFour_add_one (z : ℂ) : thetaFour (z + 1) = thetaThree z := by
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
  refine ⟨m, ?_⟩
  have hm' : (n : ℂ) * (n + 1) = m + m := by exact_mod_cast hm
  linear_combination (π * I) * hm'

/-! ### Size near `i∞` and differentiability -/

/-- The size of `exp(πirz)` for real `r`. -/
theorem norm_cexp_pi_mul_I_mul (r : ℝ) (z : ℂ) :
    ‖cexp (π * I * r * z)‖ = Real.exp (-(π * r * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_assoc]

/-- A series `∑ cᵢ exp(πi rᵢ z)` with `rᵢ ≥ 0` is bounded on `Im z ≥ 1` by the sum of the sizes of
its terms at `z = i`. -/
theorem norm_le_tsum_of_one_le_im {ι : Type*} {c : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasSum (fun i ↦ c i * cexp (π * I * r i * z)) (F z)) {z : ℂ}
    (hz : 1 ≤ z.im) : ‖F z‖ ≤ ∑' i, ‖c i * cexp (π * I * r i * I)‖ := by
  have h1 := (hF I (by simp)).summable.norm
  rw [← (hF z (by linarith)).tsum_eq]
  refine tsum_of_norm_bounded h1.hasSum fun i ↦ ?_
  rw [norm_mul, norm_mul, norm_cexp_pi_mul_I_mul, norm_cexp_pi_mul_I_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by simpa using hz) (mul_nonneg Real.pi_pos.le (hr i))

/-- The odd theta series decays exponentially near `i∞`. -/
theorem exists_norm_thetaOdd_le :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖thetaOdd z‖ ≤ C * Real.exp (-(π / 4 * z.im)) := by
  have h (z : ℂ) (hz : 0 < z.im) : HasSum (fun n : ℤ ↦ (4 * n + 1 : ℂ) *
      cexp (π * I * ((4 * n ^ 2 + 2 * n : ℤ) : ℝ) * z)) (cexp (-(π * I * z / 4)) * thetaOdd z) := by
    refine ((hasSum_thetaOdd hz).mul_left _).congr_fun fun n ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h0 (n : ℤ) : (0 : ℝ) ≤ ((4 * n ^ 2 + 2 * n : ℤ) : ℝ) := by
    rw [Int.cast_nonneg_iff]
    nlinarith [sq_nonneg n, Int.le_self_sq (-n)]
  refine ⟨∑' n : ℤ, ‖(4 * n + 1 : ℂ) * cexp (π * I * ((4 * n ^ 2 + 2 * n : ℤ) : ℝ) * I)‖,
    fun z hz ↦ ?_⟩
  have h2 : ‖cexp (-(π * I * z / 4))‖ = Real.exp (π / 4 * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp
    ring
  have h3 := norm_le_tsum_of_one_le_im h0 h hz
  rw [norm_mul, h2, mul_comm, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at h3
  exact h3

/-- The first even theta series is bounded near `i∞`. -/
theorem exists_norm_thetaTwo_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖thetaTwo z‖ ≤ C := by
  have h (z : ℂ) (hz : 0 < z.im) : HasSum (fun n : ℤ ↦ (1 : ℂ) *
      cexp (π * I * ((n + 1 / 2 : ℝ) ^ 2 : ℝ) * z)) (thetaTwo z) := by
    refine ((hasSum_jacobiTheta₂_term (z / 2) hz).mul_left _).congr_fun fun n ↦ ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add, one_mul]
    congr 1
    push_cast
    ring
  exact ⟨_, fun z hz ↦ norm_le_tsum_of_one_le_im (fun n : ℤ ↦ sq_nonneg _) h hz⟩

/-- The second even theta series is bounded near `i∞`. -/
theorem exists_norm_thetaThree_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖thetaThree z‖ ≤ C := by
  have h (z : ℂ) (hz : 0 < z.im) : HasSum (fun n : ℤ ↦ (1 : ℂ) *
      cexp (π * I * ((n : ℝ) ^ 2 : ℝ) * z)) (thetaThree z) := by
    refine (hasSum_jacobiTheta₂_term 0 hz).congr_fun fun n ↦ ?_
    rw [jacobiTheta₂_term, one_mul]
    congr 1
    push_cast
    ring
  exact ⟨_, fun z hz ↦ norm_le_tsum_of_one_le_im (fun n : ℤ ↦ sq_nonneg _) h hz⟩

/-- The third even theta series is bounded near `i∞`. -/
theorem exists_norm_thetaFour_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖thetaFour z‖ ≤ C := by
  have h (z : ℂ) (hz : 0 < z.im) : HasSum (fun n : ℤ ↦ cexp (π * I * n) *
      cexp (π * I * ((n : ℝ) ^ 2 : ℝ) * z)) (thetaFour z) := by
    refine (hasSum_jacobiTheta₂_term (1 / 2) hz).congr_fun fun n ↦ ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  exact ⟨_, fun z hz ↦ norm_le_tsum_of_one_le_im (fun n : ℤ ↦ sq_nonneg _) h hz⟩

/-- The odd theta series is holomorphic on the upper half plane. -/
theorem differentiableAt_thetaOdd {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ thetaOdd z := by
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz2 : 0 < ((z.im / 2 : ℝ) * I : ℂ).im := by simpa using half_pos hz
  have h := Complex.differentiableOn_tsum_of_summable_norm (hasSum_thetaOdd hz2).summable.norm
    (F := fun (n : ℤ) w ↦ (4 * n + 1 : ℂ) * cexp (π * I * (4 * n + 1) ^ 2 * w / 4))
    (fun n ↦ by fun_prop) hU fun n w hw ↦ ?_
  · refine DifferentiableAt.congr_of_eventuallyEq
      ((h z (half_lt_self hz)).differentiableAt (hU.mem_nhds (half_lt_self hz))) ?_
    filter_upwards [hU.mem_nhds (half_lt_self hz)] with w hw
    exact (hasSum_thetaOdd ((half_pos hz).trans hw)).tsum_eq.symm
  · have e (w : ℂ) : π * I * (4 * n + 1) ^ 2 * w / 4 =
        π * I * (((4 * n + 1) ^ 2 / 4 : ℝ) : ℂ) * w := by
      push_cast
      ring
    rw [norm_mul, norm_mul, e, e, norm_cexp_pi_mul_I_mul, norm_cexp_pi_mul_I_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using (le_of_lt hw)

/-- The third even theta series is holomorphic on the upper half plane. -/
theorem differentiableAt_thetaFour {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ thetaFour z :=
  differentiableAt_jacobiTheta₂_snd _ hz

end ComplementaryLemmas.CMForm
