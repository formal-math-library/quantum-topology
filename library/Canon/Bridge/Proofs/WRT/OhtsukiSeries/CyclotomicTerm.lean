/-
The surgery term of Habiro's basis element at a root of unity of prime order.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.GaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist

/-!
# The surgery term of a cyclotomic basis element

At a primitive `p`-th root `ζ`, write `v = ζ ^ (1/2)` and `{d} = v ^ d - v ^ (-d)`. For a framing
`f` prime to `p` the sum over colours of `ζ ^ (f (n²-1)/4) [n]` times the `k`-th element of
Habiro's basis, divided by the Gauss sum and multiplied by `ζ - 1`, is `OhtsukiGauss.termValue`.
It is congruent to the series `OhtsukiGauss.termSeries` to the order `p - 2 - k`; for `k = 0` it
is a unit, and the series has the constant term `-2 / f`.

## Main results

* `OhtsukiGauss.isCongr_termValue`
* `OhtsukiGauss.isCongr_inv_termValue_zero`
-/

noncomputable section

open Finset CyclotomicAdic LaurentPolynomial OhtsukiLaplace Canon

namespace OhtsukiGauss

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- `χ(a) - χ(-a)`. -/
def brace (a : ZMod p) : ℂ := character hζ a - character hζ (-a)

/-- The square root `ζ ^ (1/2)` of order dividing `p`. -/
def halfRoot : ℂˣ where
  val := character hζ 2⁻¹
  inv := character hζ (-2⁻¹)
  val_inv := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  inv_val := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem halfRoot_zpow (d : ℤ) :
    ((halfRoot hζ ^ d : ℂˣ) : ℂ) = character hζ ((d : ZMod p) * 2⁻¹) := by
  rw [Units.val_zpow_eq_zpow_val, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]
  rfl

theorem qBrace_halfRoot (d : ℤ) : qBrace (halfRoot hζ) d = brace hζ ((d : ZMod p) * 2⁻¹) := by
  rw [qBrace, halfRoot_zpow, halfRoot_zpow, brace, Int.cast_neg, neg_mul]

theorem cast_half (hp2 : p ≠ 2) (d : ℤ) :
    (((d : ℚ) / 2 : ℚ) : ZMod p) = (d : ZMod p) * 2⁻¹ := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  rw [Rat.cast_div_of_ne_zero (by simp) (by simpa using h2)]
  simp [div_eq_mul_inv]

theorem isPIntegral_half (hp2 : p ≠ 2) (d : ℤ) : IsPIntegral p ((d : ℚ) / 2) := by
  rw [div_eq_mul_inv]
  refine (isPIntegral_intCast d).mul (isPIntegral_inv ?_)
  rw [show (2 : ℚ).num = 2 from rfl]
  exact_mod_cast fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)

include hζ in
theorem root_sub_one_ne_zero : ζ - 1 ≠ 0 :=
  sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)

theorem character_one : character hζ 1 = ζ := by
  simp [character_apply, ZMod.val_one]

theorem character_sub_one_ne_zero {a : ZMod p} (ha : a ≠ 0) : character hζ a - 1 ≠ 0 :=
  sub_ne_zero.2 fun h => ha (((character_isPrimitive hζ).zmod_char_eq_one_iff p a).1 h)

/-- The quotient `(ζ - 1) / (χ(a) - 1)` lies in `ℤ[ζ]`. -/
theorem sub_one_div_mem {a : ZMod p} (ha : a ≠ 0) :
    (ζ - 1) / (character hζ a - 1) ∈ localAdjoin p ζ := by
  have h : (ζ - 1) / (character hζ a - 1) = ∑ i ∈ range (a⁻¹ : ZMod p).val, character hζ a ^ i := by
    rw [div_eq_iff (character_sub_one_ne_zero hζ ha), geom_sum_mul, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha, character_one]
  rw [h]
  exact sum_mem fun i _ => pow_mem (adjoin_le_localAdjoin
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _)) i

theorem brace_eq (a : ZMod p) :
    brace hζ a = character hζ (-a) * (character hζ (2 * a) - 1) := by
  rw [brace, mul_sub, ← AddChar.map_add_eq_mul, mul_one]
  ring_nf

theorem brace_ne_zero (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) : brace hζ a ≠ 0 := by
  rw [brace_eq]
  exact mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hp.out.ne_zero))
    (character_sub_one_ne_zero hζ (mul_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2)) ha))

theorem sub_one_div_brace_mem (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    (ζ - 1) / brace hζ a ∈ localAdjoin p ζ := by
  have h2 := mul_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2)) ha
  have h1 : character hζ a * character hζ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [brace_eq, show (ζ - 1) / (character hζ (-a) * (character hζ (2 * a) - 1)) =
    character hζ a * ((ζ - 1) / (character hζ (2 * a) - 1)) by
      rw [div_mul_eq_div_div, eq_inv_of_mul_eq_one_left h1, div_eq_mul_inv (ζ - 1)]; ring]
  exact mul_mem (adjoin_le_localAdjoin
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _)) (sub_one_div_mem hζ h2)

/-- The series of `{j} / (ζ - 1)`. -/
def braceSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (qPow ((j : ℚ) / 2) - qPow (-((j : ℚ) / 2)))

theorem X_mul_braceSeries (j : ℕ) :
    PowerSeries.X * braceSeries j = qPow ((j : ℚ) / 2) - qPow (-((j : ℚ) / 2)) := by
  ext n
  cases n <;> simp [braceSeries]

theorem constantCoeff_braceSeries (j : ℕ) :
    PowerSeries.constantCoeff (braceSeries j) = (j : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, braceSeries, PowerSeries.coeff_mk]
  simp

theorem isCongr_brace (hp2 : p ≠ 2) (j : ℕ) :
    IsCongr p ζ (p - 2) (braceSeries j) (qBrace (halfRoot hζ) j / (ζ - 1)) := by
  have h2 : 2 ≤ p := hp.out.two_le
  rw [← isCongr_X_pow_mul_iff (root_sub_one_ne_zero hζ) (m := 1), pow_one, pow_one,
    X_mul_braceSeries, mul_div_cancel₀ _ (root_sub_one_ne_zero hζ),
    show p - 2 + 1 = p - 1 by omega, qBrace_halfRoot, brace, ← cast_half hp2, Int.cast_natCast]
  have h : IsPIntegral p ((j : ℚ) / 2) := by
    simpa only [Int.cast_natCast] using isPIntegral_half (p := p) hp2 (j : ℤ)
  simpa only [Rat.cast_neg] using (isCongr_addChar hζ h).sub (isCongr_addChar hζ h.neg)

theorem natCast_ne_zero {j : ℕ} (h0 : 0 < j) (hj : j < p) : (j : ZMod p) ≠ 0 := fun h =>
  Nat.not_dvd_of_pos_of_lt h0 hj ((ZMod.natCast_eq_zero_iff j p).1 h)

theorem isCongr_inv_brace (hp2 : p ≠ 2) {j : ℕ} (h0 : 0 < j) (hj : j < p) :
    IsCongr p ζ (p - 2) (braceSeries j)⁻¹ ((ζ - 1) / qBrace (halfRoot hζ) j) := by
  have ha : ((j : ℤ) : ZMod p) * 2⁻¹ ≠ 0 := mul_ne_zero (by exact_mod_cast natCast_ne_zero h0 hj)
    (inv_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2)))
  rw [← inv_div]
  refine (isCongr_brace hζ hp2 j).inv ?_ ?_ ?_
  · rw [constantCoeff_braceSeries, Rat.num_natCast]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt h0 hj
  · rw [qBrace_halfRoot]
    exact div_ne_zero (brace_ne_zero hζ hp2 ha) (root_sub_one_ne_zero hζ)
  · rw [inv_div, qBrace_halfRoot]
    exact sub_one_div_brace_mem hζ hp2 ha

/-- The exponents of the `2 k + 2` factors of `[n]` times the `k`-th basis element. -/
def exponent (k i : ℕ) : ℚ := if i = 2 * k + 1 then 0 else (((k : ℤ) - i : ℤ) : ℚ) / 2

/-- The combination of exponentials of `{n} {n + k} ⋯ {n - k}`. -/
def factorSeries (k : ℕ) : LaurentPolynomial (PowerSeries ℚ) :=
  ∏ i ∈ range (2 * k + 2),
    (C (qPow (exponent k i)) * T 1 - C (qPow (-exponent k i)) * T (-1))

/-- The transform of `{n} {n + k} ⋯ {n - k}`, divided by `X ^ (k + 1)`. -/
def reducedTransform (f : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + (k + 1)) (laplace f (factorSeries k))

theorem X_pow_mul_reducedTransform (f : ℤ) (k : ℕ) :
    PowerSeries.X ^ (k + 1) * reducedTransform f k = laplace f (factorSeries k) := by
  have h : VanishesBelow (factorSeries k) (2 * (k + 1)) := by
    simpa [factorSeries, mul_add] using vanishesBelow_prod (range (2 * k + 2)) (exponent k) 1
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hn
  · rw [reducedTransform, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
  · exact ((PowerSeries.X_pow_dvd_iff.1 (h.X_pow_dvd_laplace f)) n (not_le.1 hn)).symm

/-- The normalised Gauss sum of `{n} {n + k} ⋯ {n - k}` at `n = 2 x`. -/
def transformValue (f : ℤ) (k : ℕ) : ℂ :=
  (∑ x : ZMod p, character hζ ((f : ZMod p) * x ^ 2) * (brace hζ x *
      ∏ i ∈ range (2 * k + 1), brace hζ (x + (((k : ℤ) - i : ℤ) : ZMod p) * 2⁻¹))) /
    ∑ x : ZMod p, character hζ ((f : ZMod p) * x ^ 2)

theorem isCongr_transformValue (hp2 : p ≠ 2) {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) (k : ℕ) :
    IsCongr p ζ (p - 1) (laplace f (factorSeries k)) (transformValue hζ f k) := by
  have h := isCongr_prod_sum hζ hp2 (f := (f : ℚ)) (isPIntegral_intCast f)
    (by rwa [Rat.num_intCast]) (range (2 * k + 2)) (exponent k) fun i _ => by
      rw [exponent]
      split_ifs
      · exact isPIntegral_zero
      · exact isPIntegral_half hp2 _
  convert h using 1
  · rfl
  unfold transformValue
  simp only [Rat.cast_intCast]
  congr 1
  refine sum_congr rfl fun x _ => congrArg _ ?_
  rw [prod_range_succ _ (2 * k + 1), mul_comm]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [exponent, if_neg (by have := mem_range.1 hi; omega), cast_half hp2, brace]
  · simp [exponent, brace]

/-- The series of `{k}_k / ({1} {2k+1}_{2k+1})` times `(ζ - 1) ^ (k + 2)`. -/
def basisSeries (k : ℕ) : PowerSeries ℚ :=
  (∏ j ∈ range k, braceSeries (k - j)) *
    ((braceSeries 1)⁻¹ * ∏ j ∈ range (2 * k + 1), (braceSeries (2 * k + 1 - j))⁻¹)

/-- The surgery term of the `k`-th basis element, times `ζ - 1` and divided by the Gauss sum. -/
def termValue (f : ℤ) (k : ℕ) : ℂ :=
  character hζ ((-(f : ℚ) / 4 : ℚ) : ZMod p) * transformValue hζ f k *
    qBraceProd (halfRoot hζ) k k /
      (qBrace (halfRoot hζ) 1 * qBraceProd (halfRoot hζ) (2 * k + 1 : ℕ) (2 * k + 1)) * (ζ - 1)

/-- The series of `termValue`. -/
def termSeries (f : ℤ) (k : ℕ) : PowerSeries ℚ :=
  qPow (-(f : ℚ) / 4) * reducedTransform f k * basisSeries k

theorem qBraceProd_natCast (a : ℕ) (n : ℕ) (h : n ≤ a) :
    qBraceProd (halfRoot hζ) a n = ∏ j ∈ range n, qBrace (halfRoot hζ) ((a - j : ℕ) : ℤ) :=
  prod_congr rfl fun j hj => by
    rw [Nat.cast_sub (le_trans (mem_range.1 hj).le h)]

theorem isPIntegral_neg_div_four (hp2 : p ≠ 2) (f : ℤ) : IsPIntegral p (-(f : ℚ) / 4) := by
  have h := (isPIntegral_half hp2 (-f)).mul (isPIntegral_half hp2 1)
  rwa [show (((-f : ℤ) : ℚ) / 2) * (((1 : ℤ) : ℚ) / 2) = -(f : ℚ) / 4 by push_cast; ring] at h

theorem isCongr_termValue (hp2 : p ≠ 2) {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) {k : ℕ}
    (hk : 2 * k + 1 < p) :
    IsCongr p ζ (p - 2 - k) (termSeries f k) (termValue hζ f k) := by
  have hne := root_sub_one_ne_zero hζ
  have hQ : IsCongr p ζ (p - 2 - k) (reducedTransform f k)
      (transformValue hζ f k / (ζ - 1) ^ (k + 1)) := by
    rw [← isCongr_X_pow_mul_iff hne (m := k + 1), X_pow_mul_reducedTransform,
      mul_div_cancel₀ _ (pow_ne_zero _ hne), show p - 2 - k + (k + 1) = p - 1 by omega]
    exact isCongr_transformValue hζ hp2 hf k
  have hN := isCongr_prod (range k) _ _ fun j _ => (isCongr_brace hζ hp2 (k - j)).mono
    (M := p - 2 - k) (by omega)
  have hD := isCongr_prod (range (2 * k + 1)) _ _ fun j hj =>
    (isCongr_inv_brace hζ hp2 (j := 2 * k + 1 - j) (by have := mem_range.1 hj; omega)
      (by omega)).mono (M := p - 2 - k) (by omega)
  have h1 := (isCongr_inv_brace hζ hp2 (j := 1) one_pos hp.out.one_lt).mono
    (M := p - 2 - k) (by omega)
  convert (((isCongr_addChar hζ (isPIntegral_neg_div_four hp2 f)).mono (by omega)).mul hQ).mul
    (hN.mul (h1.mul hD)) using 1
  · rfl
  rw [termValue, qBraceProd_natCast hζ k k le_rfl, qBraceProd_natCast hζ _ _ le_rfl,
    prod_div_distrib, prod_div_distrib, prod_const, prod_const, card_range, card_range]
  simp only [Nat.cast_one]
  rw [show (ζ - 1) ^ (2 * k + 1) = (ζ - 1) ^ (k + 1) * (ζ - 1) ^ k by
    rw [← pow_add]; congr 1; omega]
  field_simp

theorem constantCoeff_termSeries_zero (f : ℤ) :
    PowerSeries.constantCoeff (termSeries f 0) = -2 / (f : ℚ) := by
  have hl : laplace f (factorSeries 0) = 2 * qPow (-1 / (f : ℚ)) - 2 := by
    have hP : factorSeries 0 = C 1 * T 2 - C 2 * T 0 + C 1 * T (-2) := by
      have hq : qPow 0 = 1 := PowerSeries.binomialSeries_zero
      have h0 : ∀ i, exponent 0 i = if i = 1 then 0 else (((0 : ℤ) - i : ℤ) : ℚ) / 2 := fun i => by
        simp [exponent]
      rw [factorSeries, prod_range_succ, prod_range_succ, prod_range_zero, h0, h0]
      simp only [reduceIte, zero_ne_one, Nat.cast_zero, sub_self, Int.cast_zero, zero_div, neg_zero,
        hq, map_one, one_mul, T_zero, mul_one]
      rw [show (2 : ℤ) = 1 + 1 by norm_num, neg_add, T_add, T_add, map_ofNat]
      have : (T 1 * T (-1) : LaurentPolynomial (PowerSeries ℚ)) = 1 := by rw [← T_add]; simp
      linear_combination -2 * this
    rw [hP, map_add, map_sub, laplace, substExp_C_mul_T, substExp_C_mul_T, substExp_C_mul_T]
    simp [qPow, neg_div, show (2 : ℚ) ^ 2 / (4 * (f : ℚ)) = 1 / f by ring]
    ring
  have hQ : PowerSeries.constantCoeff (reducedTransform f 0) = -2 / (f : ℚ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, reducedTransform, PowerSeries.coeff_mk,
      hl, two_mul, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat _ 2).symm]
    simp
    ring
  simp [termSeries, basisSeries, constantCoeff_braceSeries, hQ, qPow]

theorem isCongr_inv_termValue_zero (hp2 : p ≠ 2) {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) :
    IsCongr p ζ (p - 2) (termSeries f 0)⁻¹ (termValue hζ f 0)⁻¹ := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have hf0 : (f : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp3 : 1 < p := hp.out.one_lt
  set b := brace hζ ((2 : ZMod p)⁻¹) with hb
  set a : ZMod p := -(1 / (f : ZMod p)) with ha
  have hG := sum_addChar_sq_ne_zero hζ hp2 hf0
  have hT : transformValue hζ f 0 = 2 * (character hζ a - 1) := by
    rw [transformValue, div_eq_iff hG]
    have hterm : ∀ x : ZMod p, character hζ ((f : ZMod p) * x ^ 2) *
        (brace hζ x * ∏ i ∈ range (2 * 0 + 1), brace hζ (x + (((0 : ℕ) : ℤ) - i : ℤ) * 2⁻¹)) =
        character hζ ((f : ZMod p) * x ^ 2 + 2 * x) - 2 * character hζ ((f : ZMod p) * x ^ 2) +
          character hζ ((f : ZMod p) * x ^ 2 + -2 * x) := fun x => by
      have h1 : character hζ x * character hζ (-x) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      simp only [mul_zero, zero_add, prod_range_one, Nat.cast_zero, sub_self, Int.cast_zero,
        zero_mul, brace, AddChar.map_add_eq_mul, two_mul, neg_mul, neg_add, neg_zero,
        AddChar.map_zero_eq_one, mul_one]
      linear_combination (-2 * character hζ ((f : ZMod p) * x ^ 2)) * h1
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_addChar_sq_add hζ hp2 hf0]
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [show -((2 : ZMod p) ^ 2) / (4 * (f : ZMod p)) = a by
      rw [ha]; field_simp; ring, show -((-2 : ZMod p) ^ 2) / (4 * (f : ZMod p)) = a by
      rw [ha]; field_simp; ring]
    ring
  have ha0 : a ≠ 0 := neg_ne_zero.2 (one_div_ne_zero hf0)
  have hh : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2
  have hval : termValue hζ f 0 = character hζ ((-(f : ℚ) / 4 : ℚ) : ZMod p) *
      (2 * (character hζ a - 1)) / (b * b) * (ζ - 1) := by
    rw [termValue, hT, qBrace_halfRoot, qBraceProd_natCast hζ _ _ le_rfl]
    simp [qBraceProd, qBrace_halfRoot, b]
  have hb0 := brace_ne_zero hζ hp2 hh
  refine (by simpa using isCongr_termValue hζ hp2 hf (k := 0) (by omega) :
    IsCongr p ζ (p - 2) (termSeries f 0) (termValue hζ f 0)).inv ?_ ?_ ?_
  · rw [constantCoeff_termSeries_zero,
      show (-2 : ℚ) / f = ((-2 : ℤ) : ℚ) / ((f : ℤ) : ℚ) by norm_num]
    intro hd
    rw [← Rat.divInt_eq_div] at hd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
      (hd.trans (Rat.num_dvd (-2) (fun h0 : f = 0 => hf (h0 ▸ dvd_zero _))))
    push_cast at h
    exact h2 (neg_eq_zero.1 h)
  · rw [hval]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hp.out.ne_zero))
      (mul_ne_zero two_ne_zero (character_sub_one_ne_zero hζ ha0))) (mul_ne_zero hb0 hb0))
      (root_sub_one_ne_zero hζ)
  · rw [hval, show (character hζ ((-(f : ℚ) / 4 : ℚ) : ZMod p) * (2 * (character hζ a - 1)) /
        (b * b) * (ζ - 1))⁻¹ = (((1 : ℤ) : ℚ) / 2 : ℚ) *
          character hζ (-((-(f : ℚ) / 4 : ℚ) : ZMod p)) *
            ((b / (ζ - 1)) * (b / (ζ - 1))) * ((ζ - 1) / (character hζ a - 1)) by
      rw [AddChar.map_neg_eq_inv (character hζ) ((-(f : ℚ) / 4 : ℚ) : ZMod p)]
      have := root_sub_one_ne_zero hζ
      have := character_sub_one_ne_zero hζ ha0
      push_cast
      field_simp]
    have hbm : b / (ζ - 1) ∈ localAdjoin p ζ := by
      simpa [qBrace_halfRoot, b] using (isCongr_brace hζ hp2 1).mem
    exact mul_mem (mul_mem (mul_mem (ratCast_mem (isPIntegral_half hp2 1))
      (adjoin_le_localAdjoin (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ))
        _))) (mul_mem hbm hbm)) (sub_one_div_mem hζ ha0)

end OhtsukiGauss
