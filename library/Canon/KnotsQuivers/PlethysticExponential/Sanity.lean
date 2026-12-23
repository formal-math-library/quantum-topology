/-
Tests for plethystic exponentials.
-/
import Canon.KnotsQuivers.PlethysticExponential
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for plethystic exponentials

* the coefficients in degrees zero, one and two, and at `(1, 1)` in two variables;
* sums of families go to products, and a monomial `c x`, `q ^ i x` among them, goes to
  `1 / (1 - c x)`;
* the closed form of the `q`-exponential.
-/

noncomputable section

namespace KnotsQuivers.PlethysticExponentialSanity

variable {K : Type*} [Field K] [CharZero K] {σ : Type*}

/-- The coefficients of an exponential, as finite sums. -/
lemma coeff_exp_subst (g : MvPowerSeries σ K) (hg : MvPowerSeries.constantCoeff g = 0)
    (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e ((PowerSeries.exp K).subst g) =
      ∑ d ∈ Finset.range (e.degree + 1), (d.factorial : K)⁻¹ * MvPowerSeries.coeff e (g ^ d) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (e.degree + 1))]
  · exact Finset.sum_congr rfl fun d _ => by simp [PowerSeries.coeff_exp]
  · intro d hd
    by_contra h
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
    refine hd ?_
    show _ • MvPowerSeries.coeff e (g ^ d) = 0
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (f := g) (m := 1) (by simp [hg])
      (by omega), smul_zero]

/-- The constant term is one. -/
theorem coeff_zero (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f : (σ →₀ ℕ) → K) :
    MvPowerSeries.coeff 0 (plethysticExp ψ q hψq f) = 1 := by
  rw [plethysticExp, coeff_exp_subst _ (constantCoeff_plethysticSum ψ q f)]
  simp

/-- In degree one the exponential is linear. -/
theorem coeff_single_one (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f : (σ →₀ ℕ) → K) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (plethysticExp ψ q hψq f) =
      ψ 1 (f (Finsupp.single i 1)) / (q⁻¹ - q) := by
  classical
  rw [plethysticExp, coeff_exp_subst _ (constantCoeff_plethysticSum ψ q f), Finsupp.degree_single,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, MvPowerSeries.coeff_one,
    if_neg (by simp)]
  simp [MvPowerSeries.coeff_apply, plethysticSum, Finset.filter_eq_self.2,
    Finsupp.mapRange_single]

/-- In degree two: the primitive term, the doubled term and half the square. -/
theorem coeff_two (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f : (Unit →₀ ℕ) → K) :
    MvPowerSeries.coeff (Finsupp.single () 2) (plethysticExp ψ q hψq f) =
      ψ 1 (f (Finsupp.single () 2)) / (q⁻¹ - q) +
        ψ 2 (f (Finsupp.single () 1)) / (2 * ((q ^ 2)⁻¹ - q ^ 2)) +
          (ψ 1 (f (Finsupp.single () 1)) / (q⁻¹ - q)) ^ 2 / 2 := by
  rw [plethysticExp, coeff_exp_subst _ (constantCoeff_plethysticSum ψ q f), Finsupp.degree_single,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_two
      (plethysticSum ψ q f), pow_one, pow_zero]
  have h0 : PowerSeries.constantCoeff (plethysticSum ψ q f : PowerSeries K) = 0 :=
    constantCoeff_plethysticSum ψ q f
  have h1 : PowerSeries.coeff 1 (plethysticSum ψ q f : PowerSeries K) =
      ψ 1 (f (Finsupp.single () 1)) / (q⁻¹ - q) := by
    simp [coeff_plethysticSum, Finset.filter_singleton]
  have h2 : PowerSeries.coeff 2 (plethysticSum ψ q f : PowerSeries K) =
      ψ 1 (f (Finsupp.single () 2)) / (q⁻¹ - q) +
        ψ 2 (f (Finsupp.single () 1)) / (2 * ((q ^ 2)⁻¹ - q ^ 2)) := by
    rw [coeff_plethysticSum, show (Finset.Icc 1 2).filter (· ∣ 2) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.div_one, Nat.div_self two_pos, Nat.cast_one, inv_one, one_mul, pow_one]
    push_cast
    rw [mul_div_assoc, ← div_eq_inv_mul, div_div, mul_comm ((q ^ 2)⁻¹ - q ^ 2) 2]
  have hsq : PowerSeries.coeff 2
      ((plethysticSum ψ q f : PowerSeries K) * plethysticSum ψ q f) =
      (ψ 1 (f (Finsupp.single () 1)) / (q⁻¹ - q)) ^ 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      PowerSeries.coeff i (plethysticSum ψ q f : PowerSeries K) *
        PowerSeries.coeff j (plethysticSum ψ q f : PowerSeries K)]
    simp [Finset.sum_range_succ, h0, h1, pow_two]
  change _ + _ * PowerSeries.coeff 2 (plethysticSum ψ q f : PowerSeries K) +
    _ * PowerSeries.coeff 2 ((plethysticSum ψ q f : PowerSeries K) * plethysticSum ψ q f) = _
  rw [h2, hsq]
  simp [MvPowerSeries.coeff_one]
  ring

/-- A family that does not involve the variable `i` has an exponential free of it: the operation
`ψ_s` contributes only at exponents all of whose entries `s` divides. -/
theorem free_of_variable (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f : (σ →₀ ℕ) → K) (i : σ)
    (hf : ∀ d : σ →₀ ℕ, d i ≠ 0 → f d = 0) (e : σ →₀ ℕ) (he : e i ≠ 0) :
    MvPowerSeries.coeff e (plethysticExp ψ q hψq f) = 0 := by
  classical
  have hsum : ∀ a : σ →₀ ℕ, a i ≠ 0 → MvPowerSeries.coeff a (plethysticSum ψ q f) = 0 := by
    intro a ha
    rw [MvPowerSeries.coeff_apply, plethysticSum]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [hf _ (by simpa using (Nat.div_pos (Nat.le_of_dvd (by omega) (hs.2 i)) hs.1.1).ne'),
      _root_.map_zero, mul_zero, zero_div]
  have hpow : ∀ n : ℕ, ∀ a : σ →₀ ℕ, a i ≠ 0 →
      MvPowerSeries.coeff a (plethysticSum ψ q f ^ n) = 0 := by
    intro n
    induction n with
    | zero => intro a ha; rw [pow_zero, MvPowerSeries.coeff_one, if_neg]; rintro rfl; simp at ha
    | succ n ih =>
      intro a ha
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_antidiagonal] at hb
      rcases eq_or_ne (b.1 i) 0 with h | h
      · rw [hsum b.2 (by rw [← hb, Finsupp.add_apply, h, zero_add] at ha; exact ha), mul_zero]
      · rw [ih b.1 h, zero_mul]
  rw [plethysticExp, coeff_exp_subst _ (constantCoeff_plethysticSum ψ q f)]
  exact Finset.sum_eq_zero fun n _ => by rw [hpow n e he, mul_zero]

/-- Sums of families go to products. -/
theorem map_add (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f g : (Unit →₀ ℕ) → K) :
    (plethysticExp ψ q hψq (f + g) : PowerSeries K) =
      (plethysticExp ψ q hψq f : PowerSeries K) * plethysticExp ψ q hψq g :=
  plethysticExp_add ψ q hψq f g

/-- The monomial `c x`, that is the family `c (q⁻¹ - q)` in degree one, goes to `1 / (1 - c x)`. -/
theorem monomial (ψ : ℕ → K →+* K) (q c : K) (hψ : ∀ n, n ≠ 0 → ψ n c = c ^ n)
    (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s) (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) :
    (plethysticExp ψ q hψq (degreeOneFamily (c * (q⁻¹ - q))) : PowerSeries K) *
      (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  have h0 : PowerSeries.constantCoeff (logOneSub c) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [logOneSub]
  have hsum : (plethysticSum ψ q (degreeOneFamily (c * (q⁻¹ - q))) : PowerSeries K) +
      logOneSub c = 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show PowerSeries.constantCoeff (plethysticSum ψ q
          (degreeOneFamily (c * (q⁻¹ - q))) : PowerSeries K) = 0 from
          constantCoeff_plethysticSum ψ q _]
    have hd : (q ^ n)⁻¹ - q ^ n ≠ 0 := fun h => by
      have h2 := hq (n + n) (by omega)
      rw [sub_eq_zero] at h
      apply h2
      rw [pow_add]
      nth_rw 1 [← h]
      exact inv_mul_cancel₀ (pow_ne_zero n hq0)
    rw [_root_.map_add, coeff_plethysticSum_degreeOne ψ q _ hn, map_mul, map_sub, map_inv₀,
      hψ n hn, hψq n hn, logOneSub, PowerSeries.coeff_mk]
    rw [_root_.map_zero]
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hd]
    ring
  rw [← exp_subst_logOneSub c, plethysticExp]
  refine (exp_subst_add (constantCoeff_plethysticSum ψ q _) h0).symm.trans ?_
  rw [hsum, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

/-- The law of the source: the monomial `q ^ i x` goes to `1 / (1 - q ^ i x)`, for every integer
`i`, whatever `ψ_s` does to the other elements. -/
theorem qpow_monomial (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) (i : ℤ) :
    (plethysticExp ψ q hψq (degreeOneFamily (q ^ i * (q⁻¹ - q))) : PowerSeries K) *
      (1 - PowerSeries.C (q ^ i) * PowerSeries.X) = 1 :=
  monomial ψ q (q ^ i)
    (fun n hn => by rw [map_zpow₀, hψq n hn, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, mul_comm])
    hψq hq hq0

/-- The closed form of the exponential of `c x / (q⁻¹ - q)`. -/
theorem closed_form (ψ : ℕ → K →+* K) (q c : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (hψ : ∀ n, n ≠ 0 → ψ n c = c ^ n)
    (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (plethysticExp ψ q hψq (degreeOneFamily c) : PowerSeries K) =
      (c * q) ^ n / ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) :=
  coeff_plethysticExp_degreeOne hψq hψ hq hq0 n

end KnotsQuivers.PlethysticExponentialSanity

end
