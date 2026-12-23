import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.BernoulliSum

/-!
# The discrete cotangent in `ℝ[A]/(φ_{4r}(A))`

Let `Y = A ^ 4`, of order `r`.  The discrete cotangent at an integer `x` is
`(Y ^ x + 1) / (2 (Y ^ x - 1))`, and `0` if `r` divides `x`.  It is odd, has period `r` and obeys
the addition law of the cotangent; its power sums over a period are, by the Bernoulli sums,
polynomials in `r`, with leading coefficient non-zero for the even exponents.

## Main results

* `CyclicExpansion.cotTerm_mul_cotTerm`: the addition law.
* `CyclicExpansion.exists_sum_cotTerm_pow`: the power sums over a period.
-/

noncomputable section

namespace CyclicExpansion

open Finset Polynomial

variable (r : ℕ)

/-- The unit `Y = A ^ 4` of `ℝ[A]/(φ_{4r}(A))`. -/
def fourthUnit : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ))ˣ :=
  rootUnit (2 * r) ^ (4 : ℕ)

/-- The discrete cotangent `(Y ^ x + 1) / (2 (Y ^ x - 1))`, zero where `Y ^ x = 1`. -/
def cotTerm (x : ℤ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ) :=
  (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) + 1) *
    Ring.inverse (2 * (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) - 1))

variable {r}

/-- The underlying element of `Y` is `A ^ 4`. -/
theorem coe_fourthUnit : ((fourthUnit r : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) =
    AdjoinRoot.root _ ^ 4 :=
  rfl

/-- `Y ^ r = 1`. -/
theorem fourthUnit_pow_self (hr : r ≠ 0) : fourthUnit r ^ r = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, coe_fourthUnit, ← pow_mul, show 4 * r = 2 * r * 2 by ring, pow_mul,
    root_pow_eq_neg_one (2 * r) (by omega), neg_one_sq, Units.val_one]

/-- `Y ^ x = 1` at the multiples of `r`. -/
theorem fourthUnit_zpow_of_dvd (hr : r ≠ 0) {x : ℤ} (h : (r : ℤ) ∣ x) : fourthUnit r ^ x = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [zpow_mul, zpow_natCast, fourthUnit_pow_self hr, one_zpow]

/-- `Y ^ x` depends on `x` modulo `r`. -/
theorem fourthUnit_zpow_congr (hr : r ≠ 0) {x x' : ℤ} (h : (r : ℤ) ∣ x' - x) :
    fourthUnit r ^ x' = fourthUnit r ^ x := by
  rw [show x' = x + (x' - x) by ring, zpow_add, fourthUnit_zpow_of_dvd hr h, mul_one]

/-- `Y ^ x - 1` is a unit off the multiples of `r`, being one in the cyclotomic field. -/
theorem isUnit_fourthUnit_zpow_sub_one (hr : r ≠ 0) {x : ℤ} (h : ¬(r : ℤ) ∣ x) :
    IsUnit (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) - 1) := by
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = x % r :=
    ⟨(x % r).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hr')⟩
  have hk0 : k ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero (by rw [← hk, h0]; rfl))
  have hkr : k < r := by
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < r)
    omega
  rw [fourthUnit_zpow_congr hr (x := k) (x' := x) (by rw [hk]; exact Int.dvd_self_sub_emod),
    zpow_natCast, Units.val_pow_eq_pow_val, coe_fourthUnit, ← pow_mul]
  have hne : AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ (4 * k) - 1 ≠ 0 :=
    sub_ne_zero.2 fun h1 => by
      have := Nat.le_of_dvd (by omega)
        ((isPrimitiveRoot_root_rat (2 * r) (by omega)).dvd_of_pow_eq_one _ h1)
      omega
  have := (isUnit_iff_ne_zero.2 hne).map (toReal (2 * r))
  rwa [map_sub, map_pow, map_one, toReal, AdjoinRoot.map_root] at this

/-- The ring is not trivial. -/
theorem nontrivial_adjoinRoot_cyclotomic (hr : r ≠ 0) :
    Nontrivial (AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) :=
  AdjoinRoot.nontrivial _ (by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 (by omega : 0 < 2 * (2 * r))).ne')

/-- Doubling is invertible. -/
theorem isUnit_two_adjoinRoot : IsUnit (2 : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) := by
  have := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℝ) ≠ 0)).map
    (algebraMap ℝ (AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)))
  rwa [map_ofNat] at this

/-- The cotangent vanishes at the multiples of `r`. -/
theorem cotTerm_of_dvd (hr : r ≠ 0) {x : ℤ} (h : (r : ℤ) ∣ x) : cotTerm r x = 0 := by
  have := nontrivial_adjoinRoot_cyclotomic hr
  rw [cotTerm, fourthUnit_zpow_of_dvd hr h, Units.val_one, sub_self, mul_zero, Ring.inverse_zero,
    mul_zero]

/-- The defining equation of the cotangent. -/
theorem two_mul_sub_one_mul_cotTerm (hr : r ≠ 0) {x : ℤ} (h : ¬(r : ℤ) ∣ x) :
    2 * (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) - 1) * cotTerm r x =
      ((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) + 1 := by
  have e := Ring.mul_inverse_cancel _
    (isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h))
  rw [cotTerm]
  linear_combination
    (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) + 1) * e

/-- The cotangent has period `r`. -/
theorem cotTerm_congr (hr : r ≠ 0) {x x' : ℤ} (h : (r : ℤ) ∣ x' - x) :
    cotTerm r x' = cotTerm r x := by
  rw [cotTerm, cotTerm, fourthUnit_zpow_congr hr h]

/-- The cotangent is odd. -/
theorem cotTerm_neg (hr : r ≠ 0) (x : ℤ) : cotTerm r (-x) = -cotTerm r x := by
  by_cases h : (r : ℤ) ∣ x
  · rw [cotTerm_of_dvd hr h, cotTerm_of_dvd hr (dvd_neg.2 h), neg_zero]
  have h' : ¬(r : ℤ) ∣ -x := fun h' => h (dvd_neg.1 h')
  refine (isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h')).mul_left_cancel ?_
  rw [two_mul_sub_one_mul_cotTerm hr h']
  have hinv := congrArg Units.val (inv_mul_cancel (fourthUnit r ^ x))
  rw [Units.val_mul, Units.val_one] at hinv
  rw [zpow_neg]
  linear_combination
    (((fourthUnit r ^ x)⁻¹ : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) *
      (-(two_mul_sub_one_mul_cotTerm hr h)) + (2 * cotTerm r x - 1) * hinv

/-- The addition law of the cotangent. -/
theorem cotTerm_mul_cotTerm (hr : r ≠ 0) {x x' : ℤ} (h : ¬(r : ℤ) ∣ x) (h' : ¬(r : ℤ) ∣ x')
    (h'' : ¬(r : ℤ) ∣ x' - x) :
    cotTerm r x * cotTerm r x' = cotTerm r (x' - x) * (cotTerm r x - cotTerm r x') +
      algebraMap ℝ _ (1 / 4) := by
  have e := two_mul_sub_one_mul_cotTerm hr h
  have e' := two_mul_sub_one_mul_cotTerm hr h'
  have e'' := two_mul_sub_one_mul_cotTerm hr h''
  refine ((isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h)).mul
    ((isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h')).mul
      ((isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h'')).mul
        (fourthUnit r ^ x).isUnit))).mul_left_cancel ?_
  have hY := congrArg Units.val (zpow_add (fourthUnit r) (x' - x) x)
  rw [sub_add_cancel, Units.val_mul] at hY
  have h4 : (4 : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) * algebraMap ℝ _ (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℝ _) 4, ← map_mul]
    norm_num
  generalize ((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) = a at *
  generalize ((fourthUnit r ^ x' : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) = b at *
  generalize ((fourthUnit r ^ (x' - x) : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) = q at *
  generalize algebraMap ℝ (AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) (1 / 4) = k at *
  subst hY
  linear_combination (2 * (q * a - 1) * (2 * (q - 1) * a) * cotTerm r x') * e +
    ((a + 1) * (2 * (q - 1) * a)) * e' -
    (a * ((2 * (q * a - 1)) * (2 * (a - 1) * cotTerm r x) -
      (2 * (a - 1)) * (2 * (q * a - 1) * cotTerm r x'))) * e'' -
    (a * (q + 1) * (2 * (q * a - 1))) * e + (a * (q + 1) * (2 * (a - 1))) * e' +
    (-(2 * (a - 1) * (q * a - 1) * (q - 1) * a)) * h4

/-- The powers of `Y ^ x` sum to zero over a period off the multiples of `r`. -/
theorem sum_fourthUnit_zpow_mul (hr : r ≠ 0) {x : ℤ} (h : ¬(r : ℤ) ∣ x) :
    ∑ s ∈ range r, ((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s = 0 := by
  refine (isUnit_fourthUnit_zpow_sub_one hr h).mul_left_cancel ?_
  rw [mul_zero, mul_geom_sum, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    fourthUnit_zpow_of_dvd hr (dvd_mul_left _ _), Units.val_one, sub_self]

/-- The Bernoulli sums over all the powers of `Y` but `1` add up to a scalar. -/
theorem sum_bernoulliSum_fourthUnit (hr : r ≠ 0) (l : ℕ) :
    ∑ s ∈ Ico 1 r, (r : ℝ) ^ (l - 1) •
        bernoulliSum r ((fourthUnit r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s) l =
      algebraMap ℝ _ ((r : ℝ) ^ (l - 1) *
        ((r : ℝ) * bernoulliFun l 0 - ∑ k ∈ range r, bernoulliFun l ((k : ℝ) / r))) := by
  simp only [Algebra.smul_def, map_mul, ← mul_sum]
  congr 1
  have hgeo : ∀ k ∈ range r, ∑ s ∈ range r,
      ((fourthUnit r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s) ^ k =
      algebraMap ℝ _ (if k = 0 then (r : ℝ) else 0) := fun k hk => by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [if_neg hk0, map_zero, ← sum_fourthUnit_zpow_mul hr (x := (k : ℤ)) fun hd => hk0 ?_]
      · refine sum_congr rfl fun s _ => ?_
        rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_right_comm]
      · have := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hd) (mem_range.1 hk)
        exact this
  have hfull : ∑ s ∈ range r,
      bernoulliSum r ((fourthUnit r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s) l =
      algebraMap ℝ _ ((r : ℝ) * bernoulliFun l 0) := by
    simp only [bernoulliSum]
    rw [sum_comm]
    simp only [← smul_sum]
    rw [sum_congr rfl fun k hk => by rw [hgeo k hk], sum_eq_single 0 (fun k _ hk => by simp [hk])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp [Algebra.smul_def, mul_comm]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at hfull
  have h0 : bernoulliSum r ((fourthUnit r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ 0) l =
      algebraMap ℝ _ (∑ k ∈ range r, bernoulliFun l ((k : ℝ) / r)) := by
    simp [bernoulliSum, map_sum, Algebra.smul_def]
  rw [map_sub, ← hfull, h0]
  ring

/-- The Bernoulli values over a period, by the multiplication theorem. -/
theorem pow_mul_sum_bernoulliFun_div (hr : r ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    (r : ℝ) ^ (l - 1) * ∑ k ∈ range r, bernoulliFun l ((k : ℝ) / r) = bernoulliFun l 0 := by
  have h := bernoulliFun_mul l hr (0 : ℝ)
  simp only [mul_zero, zero_add] at h
  rw [h]
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- The Bernoulli numbers of positive even index are not zero: they give the values of `ζ`. -/
theorem bernoulliFun_zero_ne_zero {k : ℕ} (hk : 2 ≤ k) (he : Even k) : bernoulliFun k 0 ≠ 0 := by
  obtain ⟨m, rfl⟩ := he.two_dvd
  rw [bernoulliFun_eval_zero]
  intro h
  have h1 := hasSum_zeta_nat (k := m) (by omega)
  rw [h, mul_zero, zero_div] at h1
  have h2 := le_hasSum h1 1 fun n _ => by positivity
  norm_num at h2

/-- The cotangent is `1/2 + 1/(Y ^ x - 1)` off the multiples of `r`. -/
theorem cotTerm_eq_half_add (hr : r ≠ 0) {x : ℤ} (h : ¬(r : ℤ) ∣ x) :
    cotTerm r x = algebraMap ℝ _ (1 / 2) +
      Ring.inverse (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) - 1) := by
  refine (isUnit_two_adjoinRoot.mul (isUnit_fourthUnit_zpow_sub_one hr h)).mul_left_cancel ?_
  have e := Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr h)
  have h2 : (2 : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) * algebraMap ℝ _ (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℝ (AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ))) 2, ← map_mul]
    norm_num
  rw [two_mul_sub_one_mul_cotTerm hr h]
  linear_combination (-2) * e -
    (((fourthUnit r ^ x : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) - 1) * h2

/-- Sums over `0 ≤ s < r` of a function of period `r` do not change under a translation. -/
theorem sum_range_periodic_shift {M : Type*} [AddCommMonoid M] (hr : r ≠ 0) (f : ℤ → M)
    (hf : ∀ x x', (r : ℤ) ∣ x' - x → f x' = f x) (e : ℤ) :
    ∑ s ∈ range r, f ((s : ℤ) + e) = ∑ s ∈ range r, f (s : ℤ) := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  refine sum_nbij' (fun s => (((s : ℤ) + e) % r).toNat) (fun s => (((s : ℤ) - e) % r).toNat)
    ?_ ?_ ?_ ?_ ?_
  all_goals intro s hs
  all_goals simp only [mem_range] at hs ⊢
  · have := Int.emod_lt_of_pos ((s : ℤ) + e) (by omega : (0 : ℤ) < r)
    omega
  · have := Int.emod_lt_of_pos ((s : ℤ) - e) (by omega : (0 : ℤ) < r)
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr'), Int.emod_sub_emod, add_sub_cancel_right,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr'), Int.emod_add_emod, sub_add_cancel,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · exact (hf _ _ (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr')]
                      exact Int.dvd_self_sub_emod)).trans rfl

/-- The sum over a period of an odd power of the cotangent is zero. -/
theorem sum_cotTerm_pow_odd (hr : r ≠ 0) {k : ℕ} (hk : Odd k) :
    ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k = 0 := by
  have h : ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k = -∑ s ∈ range r, cotTerm r (s : ℤ) ^ k := by
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    conv_rhs => rw [← sum_range_periodic_shift hr (fun x => -cotTerm r x ^ k)
      (fun x x' hx => by rw [cotTerm_congr hr hx]) 1]
    refine sum_congr rfl fun s hs => ?_
    rw [← hk.neg_pow, ← cotTerm_neg hr, cotTerm_congr hr (x := -((s : ℤ) + 1)) ?_]
    rw [mem_range] at hs
    rw [show ((r - 1 - s : ℕ) : ℤ) = r - 1 - s by omega,
      show (r : ℤ) - 1 - s - -((s : ℤ) + 1) = r by ring]
  have h2 : (2 : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) *
      ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k = 0 := by linear_combination h
  exact (IsUnit.mul_right_eq_zero isUnit_two_adjoinRoot).1 h2

/-- The sum over a period of a power of the cotangent is a scalar, a polynomial in `r` of degree at
most the exponent, of that degree for an even exponent and zero for an odd one. -/
theorem exists_sum_cotTerm_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ C : ℝ, (Even k → κ ≠ 0) ∧ (Odd k → κ = 0) ∧ ∀ r : ℕ, r ≠ 0 → ∃ q : ℝ,
      |q - κ * (r : ℝ) ^ k| ≤ C * (r : ℝ) ^ (k - 1) ∧
      ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k = algebraMap ℝ _ q := by
  rcases Nat.even_or_odd k with he | ho
  swap
  · exact ⟨0, 0, fun he => absurd he (Nat.not_even_iff_odd.2 ho), fun _ => rfl, fun r hr =>
      ⟨0, by simp, by rw [sum_cotTerm_pow_odd hr ho, map_zero]⟩⟩
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := he; omega
  choose c hc0 hc using fun j : {j : ℕ // 1 ≤ j} => exists_pow_eq_sum_bernoulliSum j.2
  -- the sums of the powers of `1 / (Y ^ s - 1)`
  let P : ℕ → ℕ → ℝ := fun l r => if h : 1 ≤ l then
      ∑ i ∈ Icc 1 l, c ⟨l, h⟩ i * ((r : ℝ) ^ i * bernoulliFun i 0 - bernoulliFun i 0)
    else (r : ℝ) - 1
  let D : ℕ → ℝ := fun l => if h : 1 ≤ l then
      ∑ i ∈ Icc 1 l, |c ⟨l, h⟩ i| * (2 * |bernoulliFun i 0|) else 1
  let κ : ℝ := c ⟨k, hk⟩ k * bernoulliFun k 0
  refine ⟨κ, (∑ l ∈ range k, |(1 / 2 : ℝ) ^ (k - l) * (k.choose l : ℝ)| * D l) +
    (D k + |κ|), fun _ => mul_ne_zero (hc0 _) (bernoulliFun_zero_ne_zero hk2 he),
    fun ho => absurd he (Nat.not_even_iff_odd.2 ho), fun r hr =>
    ⟨∑ l ∈ range (k + 1), (1 / 2 : ℝ) ^ (k - l) * (k.choose l : ℝ) * P l r, ?_, ?_⟩⟩
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hone : ∀ i, (1 : ℝ) ≤ (r : ℝ) ^ i := fun i => one_le_pow₀ hr1
    have hterm : ∀ (a : ℝ) (i : ℕ), i ≤ k - 1 →
        |a * ((r : ℝ) ^ i * bernoulliFun i 0 - bernoulliFun i 0)| ≤
          |a| * (2 * |bernoulliFun i 0|) * (r : ℝ) ^ (k - 1) := fun a i hi => by
      have hpow : (r : ℝ) ^ i ≤ (r : ℝ) ^ (k - 1) := pow_le_pow_right₀ hr1 hi
      rw [← sub_one_mul, abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.2 (hone i) : (0 : ℝ) ≤ (r : ℝ) ^ i - 1)]
      nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg (bernoulliFun i 0)), hone (k - 1)]
    have hlow : ∀ l < k, |P l r| ≤ D l * (r : ℝ) ^ (k - 1) := fun l hl => by
      by_cases h : 1 ≤ l
      · simp only [P, D, dif_pos h, sum_mul]
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i hi => hterm _ _ (by rw [mem_Icc] at hi; omega))
      · simp only [P, D, dif_neg h, one_mul]
        rw [abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (le_self_pow₀ hr1 (by omega))
    have htop : |P k r - κ * (r : ℝ) ^ k| ≤ (D k + |κ|) * (r : ℝ) ^ (k - 1) := by
      simp only [P, D, dif_pos hk, κ]
      rw [← Finset.Ico_insert_right hk, sum_insert (by simp), sum_insert (by simp),
        show c ⟨k, hk⟩ k * ((r : ℝ) ^ k * bernoulliFun k 0 - bernoulliFun k 0) +
          ∑ i ∈ Ico 1 k, c ⟨k, hk⟩ i * ((r : ℝ) ^ i * bernoulliFun i 0 - bernoulliFun i 0) -
          c ⟨k, hk⟩ k * bernoulliFun k 0 * (r : ℝ) ^ k = (∑ i ∈ Ico 1 k,
            c ⟨k, hk⟩ i * ((r : ℝ) ^ i * bernoulliFun i 0 - bernoulliFun i 0)) -
          c ⟨k, hk⟩ k * bernoulliFun k 0 by ring]
      refine (abs_sub _ _).trans ((add_le_add (abs_sum_le_sum_abs _ _) le_rfl).trans ?_)
      refine (add_le_add (sum_le_sum fun i hi => hterm _ i (by rw [mem_Ico] at hi; omega))
        le_rfl).trans ?_
      rw [← sum_mul]
      have h1 : 0 ≤ |c ⟨k, hk⟩ k| * (2 * |bernoulliFun k 0|) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hone (k - 1))
        (abs_nonneg (c ⟨k, hk⟩ k * bernoulliFun k 0)),
        mul_nonneg h1 (zero_le_one.trans (hone (k - 1)))]
    rw [sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
      add_sub_assoc, add_mul _ _ ((r : ℝ) ^ (k - 1)), sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun l hl => ?_)) htop)
    rw [abs_mul, mul_assoc |_|]
    exact mul_le_mul_of_nonneg_left (hlow l (mem_range.1 hl)) (abs_nonneg _)
  · set U : ℕ → AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ) := fun s =>
      Ring.inverse (((fourthUnit r : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s - 1)
    have hU : ∀ s ∈ Ico 1 r, ¬(r : ℤ) ∣ (s : ℤ) := fun s hs hd => by
      rw [mem_Ico] at hs
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hd)
      omega
    have hsum : ∀ l, ∑ s ∈ Ico 1 r, U s ^ l = algebraMap ℝ _ (P l r) := fun l => by
      by_cases h : 1 ≤ l
      · simp only [P, dif_pos h, map_sum]
        have hu : ∀ s ∈ Ico 1 r, U s ^ l = ∑ i ∈ Icc 1 l, c ⟨l, h⟩ i • ((r : ℝ) ^ (i - 1) •
            bernoulliSum r ((fourthUnit r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)) ^ s) i) :=
          fun s hs => hc ⟨l, h⟩ _ r _ _ hr (by
            rw [pow_right_comm, ← Units.val_pow_eq_pow_val, fourthUnit_pow_self hr, Units.val_one,
              one_pow]) (Ring.mul_inverse_cancel _ (by
            have := isUnit_fourthUnit_zpow_sub_one hr (hU s hs)
            rwa [zpow_natCast, Units.val_pow_eq_pow_val] at this))
        rw [sum_congr rfl hu, sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [← smul_sum, sum_bernoulliSum_fourthUnit hr, Algebra.smul_def, ← map_mul, mul_sub,
          pow_mul_sum_bernoulliFun_div hr (mem_Icc.1 hi).1, ← mul_assoc ((r : ℝ) ^ (i - 1)),
          pow_sub_one_mul (by rw [mem_Icc] at hi; omega)]
      · obtain rfl : l = 0 := by omega
        simp only [P, dif_neg h, pow_zero, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, map_sub,
          map_natCast, map_one]
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hr), Nat.cast_one]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.cast_zero,
      cotTerm_of_dvd hr (dvd_zero _),
      zero_pow (by omega), zero_add, map_sum]
    calc ∑ s ∈ Ico 1 r, cotTerm r (s : ℤ) ^ k
        = ∑ s ∈ Ico 1 r, (U s + algebraMap ℝ _ (1 / 2)) ^ k := sum_congr rfl fun s hs => by
          rw [cotTerm_eq_half_add hr (hU s hs), zpow_natCast, Units.val_pow_eq_pow_val, add_comm]
      _ = _ := by
        simp only [add_pow]
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        simp only [← hsum, map_mul, map_pow, map_natCast, mul_assoc, ← sum_mul]
        ring

end CyclicExpansion
