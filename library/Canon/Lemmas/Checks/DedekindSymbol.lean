import Canon.Lemmas.NumberTheory.DedekindInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Dedekind symbol and the cotangent formula

Bar-Natan and Lawrence define the Dedekind symbol of a reduced rational number in three ways: by
a parity, a period and a reciprocity law, by the sawtooth sum, and by a sum of products of
cotangents. Here the three are shown to agree for the sawtooth sum `dedekindSum`: the function
`x ↦ 12 s(p, q)` for `x = p / q` in lowest terms with `q > 0` is the only one with the three laws,
and for coprime arguments `dedekindSum` is the cotangent sum.
-/

namespace Checks.DedekindSymbol

open Finset Complex

open scoped Real

/-- The Dedekind symbol as the source normalises it: twelve times the Dedekind sum of the
numerator and the (positive) denominator. -/
def symbol (x : ℚ) : ℚ := 12 * dedekindSum x.num x.den

/-- The three laws by which the source defines the Dedekind symbol: it is odd, it has period one,
and it satisfies the reciprocity law for every fraction of coprime nonzero integers. -/
structure IsSymbol (S : ℚ → ℚ) : Prop where
  neg : ∀ x, S (-x) = -S x
  add_one : ∀ x, S (x + 1) = S x
  reciprocity : ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → IsCoprime p q →
    S (p / q) + S (q / p) = (p : ℚ) / q + (q : ℚ) / p + 1 / ((p : ℚ) * q) -
      3 * (Int.sign (p * q) : ℚ)

/-- The symbol of a fraction of coprime integers, with either sign of the denominator. -/
theorem symbol_div {p q : ℤ} (hq : q ≠ 0) (hpq : IsCoprime p q) :
    symbol (p / q) = 12 * dedekindSum (Int.sign q * p) q.natAbs := by
  have hpos : 0 < (q.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.2 hq
  have hco : Nat.Coprime (Int.sign q * p).natAbs ((q.natAbs : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hq, one_mul, Int.natAbs_natCast]
    exact Int.isCoprime_iff_gcd_eq_one.1 hpq
  have hx : (p : ℚ) / q = ((Int.sign q * p : ℤ) : ℚ) / ((q.natAbs : ℤ) : ℚ) := by
    have h : (q : ℚ) = (Int.sign q : ℚ) * ((q.natAbs : ℤ) : ℚ) := by
      exact_mod_cast (Int.sign_mul_natAbs q).symm
    have hs : (Int.sign q : ℚ) * (Int.sign q : ℚ) = 1 := by
      rcases hq.lt_or_gt with h | h <;>
        simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
    have hn : ((q.natAbs : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs0 : (Int.sign q : ℚ) ≠ 0 := fun h0 => by simp [h0] at hs
    rw [h]
    push_cast
    field_simp
    linear_combination (-(p : ℚ)) * hs
  have h1 := Rat.num_div_eq_of_coprime hpos hco
  have h2 := Rat.den_div_eq_of_coprime hpos hco
  rw [symbol, hx, h1]
  congr 2
  exact_mod_cast h2

/-- Twelve times the Dedekind sum has the three laws of the source. -/
theorem isSymbol_symbol : IsSymbol symbol where
  neg x := by
    rw [symbol, symbol, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, dedekindSum_neg]
    ring
  add_one x := by
    have hx : x + 1 = ((x.num + 1 * x.den : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
      have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      push_cast
      rw [add_div, Rat.num_div_den, one_mul, div_self hd]
    have hco : IsCoprime (x.num + 1 * x.den) (x.den : ℤ) :=
      (IsCoprime.add_mul_right_left_iff (z := 1)).2 (Int.isCoprime_iff_gcd_eq_one.2 x.reduced)
    rw [hx, symbol_div (by exact_mod_cast x.den_ne_zero) hco, symbol,
      Int.sign_eq_one_of_pos (by exact_mod_cast x.den_pos), one_mul, Int.natAbs_natCast,
      dedekindSum_add_intCast_mul]
  reciprocity p q hp hq hpq := by
    rw [symbol_div hq hpq, symbol_div hp hpq.symm]
    exact dedekindSum_sign_reciprocity hp hq hpq

/-- **The three laws determine the Dedekind symbol.** -/
theorem IsSymbol.eq_symbol {S : ℚ → ℚ} (hS : IsSymbol S) : S = symbol := by
  have hT := isSymbol_symbol
  have hint : ∀ {T : ℚ → ℚ}, IsSymbol T → ∀ (x : ℚ) (n : ℤ), T (x + n) = T x := by
    intro T hT x n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := hT.add_one (x + (n : ℤ))
      rw [ih, add_assoc] at this
      exact_mod_cast this
    | pred n ih =>
      have := hT.add_one (x + ((-(n : ℤ) - 1 : ℤ) : ℚ))
      rw [← this, ← ih]
      push_cast
      ring_nf
  suffices h : ∀ (k : ℕ), 0 < k → ∀ h : ℤ, IsCoprime h (k : ℤ) →
      S ((h : ℚ) / k) = symbol ((h : ℚ) / k) by
    funext x
    have := h x.den x.den_pos x.num (Int.isCoprime_iff_gcd_eq_one.2 x.reduced)
    rwa [Rat.num_div_den] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk h hco
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hred : (h : ℚ) / k = ((h % k : ℤ) : ℚ) / k + ((h / k : ℤ) : ℚ) := by
      have := Int.emod_add_mul_ediv h k
      have h' : (h : ℚ) = ((h % k : ℤ) : ℚ) + (k : ℚ) * ((h / k : ℤ) : ℚ) := by
        exact_mod_cast this.symm
      rw [div_add' _ _ _ hk0, div_left_inj' hk0, h']
      ring
    have hr0 : 0 ≤ h % k := Int.emod_nonneg h (by exact_mod_cast hk.ne')
    have hr1 : h % k < k := Int.emod_lt_of_pos h (by exact_mod_cast hk)
    have hrco : IsCoprime (h % k) (k : ℤ) := by
      have := Int.emod_add_mul_ediv h k
      rw [← this] at hco
      exact (IsCoprime.add_mul_left_left_iff).1 hco
    rw [hred, hint hS, hint hT]
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [hr] at hr1 hrco ⊢
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have h0 : ∀ {T : ℚ → ℚ}, IsSymbol T → T 0 = 0 := fun hT => by
        have := hT.neg 0
        rw [neg_zero] at this
        linarith
      simp [h0 hS, h0 hT]
    · have hlt : r < k := by exact_mod_cast hr1
      have e1 := hS.reciprocity r k (by exact_mod_cast hrpos.ne') (by exact_mod_cast hk.ne') hrco
      have e2 := hT.reciprocity r k (by exact_mod_cast hrpos.ne') (by exact_mod_cast hk.ne') hrco
      have e3 := ih r hlt hrpos k hrco.symm
      push_cast at e1 e2 e3 ⊢
      linarith

/-- **The Dedekind symbol of the source is twelve times the Dedekind sum**: a function has the
three laws if and only if it is this one. -/
theorem isSymbol_iff (S : ℚ → ℚ) : IsSymbol S ↔ S = symbol :=
  ⟨IsSymbol.eq_symbol, fun h => h ▸ isSymbol_symbol⟩

/-! ### The cotangent formula -/

/-- The value of the sawtooth at `r / k` for a residue `r < k`. -/
theorem sawtooth_natCast_div {k r : ℕ} (hr : r < k) :
    Int.sawtooth ((r : ℚ) / k) = r / k - 1 / 2 + if r = 0 then 1 / 2 else 0 := by
  have hk : (0 : ℚ) < k := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have hf : Int.fract ((r : ℚ) / k) = r / k :=
    Int.fract_eq_self.2 ⟨by positivity, (div_lt_one hk).2 (by exact_mod_cast hr)⟩
  rw [Int.sawtooth, hf]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [if_neg (div_ne_zero (by exact_mod_cast h0) hk.ne'), if_neg h0, add_zero]

/-- The finite Fourier sum of the sawtooth at a root of unity other than one. -/
theorem sum_sawtooth_mul_pow {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) (hz1 : z ≠ 1) :
    ∑ r ∈ range k, ((Int.sawtooth ((r : ℚ) / k) : ℚ) : ℂ) * z ^ r = (z + 1) / (2 * (z - 1)) := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hgeom : ∑ r ∈ range k, z ^ r = 0 := by
    rw [geom_sum_eq hz1, hz, sub_self, zero_div]
  have hlin : (∑ r ∈ range k, (r : ℂ) * z ^ r) * (z - 1) = k := by
    have h : ∀ n : ℕ, (∑ r ∈ range n, (r : ℂ) * z ^ r) * (z - 1) =
        n * z ^ n - z * ∑ r ∈ range n, z ^ r := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, add_mul, ih, sum_range_succ]
        push_cast
        ring
    rw [h k, hgeom, hz]
    ring
  have hterm : ∀ r ∈ range k, ((Int.sawtooth ((r : ℚ) / k) : ℚ) : ℂ) * z ^ r =
      (1 / k) * (r * z ^ r) - 1 / 2 * z ^ r + if r = 0 then 1 / 2 else 0 := by
    intro r hr
    rw [sawtooth_natCast_div (mem_range.1 hr)]
    by_cases h0 : r = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      push_cast
      ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hgeom,
    sum_ite_eq' (range k) 0, if_pos (mem_range.2 hk), eq_div_of_mul_eq hsub hlin]
  field_simp
  ring

/-- The sawtooth sums to zero over the residues. -/
theorem sum_sawtooth (k : ℕ) : ∑ r ∈ range k, Int.sawtooth ((r : ℚ) / k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h : ((∑ r ∈ range k, r : ℕ) : ℚ) * 2 = k * (k - 1) := by
    have := sum_range_id_mul_two k
    have hk1 : ((k - 1 : ℕ) : ℚ) = k - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [← hk1]
    exact_mod_cast this
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [sum_congr rfl fun r hr => sawtooth_natCast_div (mem_range.1 hr), sum_add_distrib,
    sum_sub_distrib, ← sum_div, sum_ite_eq' (range k) 0, if_pos (mem_range.2 hk), sum_const,
    card_range]
  push_cast at h
  rw [nsmul_eq_mul, eq_div_of_mul_eq two_ne_zero h]
  field_simp
  ring

/-- The cotangent at a multiple of `π / k` is the finite Fourier sum of the sawtooth. -/
theorem cot_eq_sum {k : ℕ} (hk : 0 < k) {n : ℤ} (hn : ¬ (k : ℤ) ∣ n) :
    Complex.cot (n * π / k) = 2 * I * ∑ r ∈ range k,
      ((Int.sawtooth ((r : ℚ) / k) : ℚ) : ℂ) * (exp (2 * π * I / k) ^ n) ^ r := by
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  have hz1 : exp (2 * π * I / k) ^ n ≠ 1 := fun h => hn ((hζ.zpow_eq_one_iff_dvd n).1 h)
  have hzk : (exp (2 * π * I / k) ^ n) ^ k = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hexp : exp (2 * I * (n * π / k)) = exp (2 * π * I / k) ^ n := by
    rw [← Complex.exp_int_mul]
    ring_nf
  rw [sum_sawtooth_mul_pow hk hzk hz1, Complex.cot_eq_exp_ratio, hexp]
  have h1 := sub_ne_zero.2 hz1
  have h2 := sub_ne_zero.2 hz1.symm
  field_simp
  linear_combination
    ((exp (2 * π * I / k) ^ n + 1) * (exp (2 * π * I / k) ^ n - 1)) * I_sq

/-- **The cotangent formula for the Dedekind sum** of coprime arguments. -/
theorem dedekindSum_eq_sum_cot {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h (k : ℤ)) :
    (dedekindSum h k : ℝ) =
      1 / (4 * k) * ∑ r ∈ Ico 1 k, Real.cot (r * π / k) * Real.cot (r * h * π / k) := by
  set ζ : ℂ := exp (2 * π * I / k) with hζdef
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set a : ℕ → ℂ := fun r => ((Int.sawtooth ((r : ℚ) / k) : ℚ) : ℂ) with ha
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcot : ∀ n ∈ Ico 1 k,
      ((Real.cot (n * π / k) * Real.cot (n * h * π / k) : ℝ) : ℂ) =
        -4 * ((∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
          ∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) := by
    intro n hn
    obtain ⟨hn1, hnk⟩ := mem_Ico.1 hn
    have hd : ¬ (k : ℤ) ∣ n := fun hd => by
      have := Int.le_of_dvd (by exact_mod_cast hn1) hd
      omega
    have hd' : ¬ (k : ℤ) ∣ n * h := fun h' => hd (hhk.symm.dvd_of_dvd_mul_right h')
    have e1 := cot_eq_sum hk hd
    have e2 := cot_eq_sum hk hd'
    push_cast at e1 e2 ⊢
    rw [e1, e2]
    linear_combination (4 * (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
      ∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) * I_sq
  have horth : ∀ m : ℤ, ∑ n ∈ range k, (ζ ^ m) ^ n = if (k : ℤ) ∣ m then (k : ℂ) else 0 := by
    intro m
    split_ifs with hm
    · simp [(hζ.zpow_eq_one_iff_dvd m).2 hm]
    · have h1 : ζ ^ m ≠ 1 := fun h1 => hm ((hζ.zpow_eq_one_iff_dvd m).1 h1)
      rw [geom_sum_eq h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow, sub_self, zero_div]
  have hzero : ∑ r ∈ range k, a r = 0 := by
    have := sum_sawtooth k
    rw [ha, ← Rat.cast_sum, this, Rat.cast_zero]
  have hfull : ∑ n ∈ range k, (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
      ∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s = -(k * (dedekindSum h k : ℂ)) := by
    have hre : ∀ n ∈ range k, (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
        ∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s =
        ∑ s ∈ range k, ∑ r ∈ range k, a s * a r * (ζ ^ ((r : ℤ) + h * s)) ^ n := by
      intro n _
      rw [sum_mul_sum, sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
      have : (ζ ^ ((r : ℤ) + h * s)) ^ n = (ζ ^ (n : ℤ)) ^ r * (ζ ^ ((n : ℤ) * h)) ^ s := by
        simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1
        ring
      rw [this]
      ring
    rw [sum_congr rfl hre, sum_comm]
    have hs : ∀ s ∈ range k, ∑ n ∈ range k, ∑ r ∈ range k,
        a s * a r * (ζ ^ ((r : ℤ) + h * s)) ^ n =
        k * ((Int.sawtooth (((s : ℤ) : ℚ) / k) * Int.sawtooth (((-h * s : ℤ) : ℚ) / k) : ℚ) :
          ℂ) := by
      intro s _
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, (r₀ : ℤ) = -(h * s) % k :=
        ⟨(-(h * s) % k).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
      have hlt : r₀ < k := by
        have := Int.emod_lt_of_pos (-(h * s)) (show (0 : ℤ) < k by exact_mod_cast hk)
        omega
      have hmod : (r₀ : ℤ) ≡ -(h * s) [ZMOD k] := by rw [hr₀]; exact Int.mod_modEq _ _
      have hdvd : ∀ r ∈ range k, ((k : ℤ) ∣ r + h * s ↔ r = r₀) := by
        intro r hr
        have hrk := mem_range.1 hr
        constructor
        · intro hd
          have h1 : (r : ℤ) ≡ r₀ [ZMOD k] := by
            refine Int.ModEq.trans ?_ hmod.symm
            exact (Int.modEq_iff_dvd.2 (by
              have : r - -(h * s) = r + h * s := by ring
              rw [this]; exact hd)).symm
          have := Int.ModEq.eq h1
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
            at this
          exact_mod_cast this
        · rintro rfl
          have := hmod.symm.dvd
          rwa [show (r : ℤ) - -(h * s) = r + h * s by ring] at this
      have hsaw : Int.sawtooth ((r₀ : ℚ) / k) = Int.sawtooth (((-h * s : ℤ) : ℚ) / k) := by
        rw [← Int.sawtooth_intCast_div_eq_of_modEq hk.ne' (neg_mul h s ▸ hmod), Int.cast_natCast]
      rw [sum_comm, sum_eq_single_of_mem r₀ (mem_range.2 hlt)]
      · rw [← mul_sum, horth, if_pos ((hdvd r₀ (mem_range.2 hlt)).2 rfl), ha]
        simp only [hsaw]
        push_cast
        ring
      · intro r hr hne
        rw [← mul_sum, horth, if_neg (fun hd => hne ((hdvd r hr).1 hd)), mul_zero]
    have hneg : (dedekindSum h k : ℂ) = -(dedekindSum (-h) k : ℂ) := by
      rw [dedekindSum_neg, Rat.cast_neg, neg_neg]
    rw [sum_congr rfl hs, hneg, dedekindSum_eq_sum_range_residues, ← mul_sum, mul_neg, neg_neg,
      Rat.cast_sum]
  rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hk, Nat.Ico_zero_eq_range] at hfull
  simp only [Nat.cast_zero, zpow_zero, one_pow, mul_one, hzero, zero_mul, zero_add] at hfull
  have hsum : ((∑ r ∈ Ico 1 k, Real.cot (r * π / k) * Real.cot (r * h * π / k) : ℝ) : ℂ) =
      4 * (k * (dedekindSum h k : ℂ)) := by
    rw [Complex.ofReal_sum, sum_congr rfl hcot, ← mul_sum, hfull]
    ring
  have hfin : ((dedekindSum h k : ℝ) : ℂ) = ((1 / (4 * k) *
      ∑ r ∈ Ico 1 k, Real.cot (r * π / k) * Real.cot (r * h * π / k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, hsum]
    push_cast
    field_simp
  exact_mod_cast hfin

end Checks.DedekindSymbol
