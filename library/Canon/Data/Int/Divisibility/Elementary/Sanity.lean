import Canon.Data.Int.Divisibility.Elementary
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

namespace Int

/-- `2 ∣ 4`, `2 ∤ 5`, `2 ∣ 6`, `-3 ∣ 15` and `3 ∤ 7`; and the divisors of `6` in `ℤ`
are exactly `±1, ±2, ±3, ±6` (negative divisors count, `0` and `±4, ±5` do not divide `6`).
Against the module's `Int.IsCommonDivisor`: the divisors of `6` are exactly the common divisors of
`12` and `18`; and `d ∣ a` is the case `b = 0` of a common divisor, since every integer
divides `0`. -/
theorem dvd_test_two_four_neg_three :
    (2 : ℤ) ∣ 4 ∧ ¬(2 : ℤ) ∣ 5 ∧ (2 : ℤ) ∣ 6 ∧ (-3 : ℤ) ∣ 15 ∧ ¬(3 : ℤ) ∣ 7 ∧
      (∀ d : ℤ, d ∣ 6 ↔
        d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6) ∧
      (∀ d : ℤ, d ∣ 6 ↔ IsCommonDivisor d 12 18) ∧
      ∀ d a : ℤ, d ∣ a ↔ IsCommonDivisor d a 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun d => ⟨fun h => ?_, ?_⟩,
    fun d => ⟨fun h => ⟨Dvd.dvd.trans h (by decide), Dvd.dvd.trans h (by decide)⟩, fun h => ?_⟩,
    fun d a => ⟨fun h => ⟨h, dvd_zero d⟩, fun h => h.1⟩⟩
  · have hle : d ≤ 6 := Int.le_of_dvd (by norm_num) h
    have hge : -d ≤ 6 := Int.le_of_dvd (by norm_num) (neg_dvd.2 h)
    have hge' : -6 ≤ d := by omega
    interval_cases d <;> first | omega | exact absurd h (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · have h6 := dvd_sub h.2 h.1
    rwa [show (18 : ℤ) - 12 = 6 by norm_num] at h6

/-- Agreement for `nt-def-divisibility-of-integers`: `Dvd.dvd` on `ℤ`, with core's instance
`Int.instDvd`, is the source's relation: `a` divides `b` when `az = b` for some `z ∈ ℤ`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.1, unnumbered
(definition of divides).
Catalogue: nt-def-divisibility-of-integers. -/
theorem dvd_agreement (a b : ℤ) : @Dvd.dvd ℤ Int.instDvd a b ↔ ∃ z : ℤ, a * z = b :=
  ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

/-- `-3` is a common divisor of `6` and `15`: negative divisors count. And the common divisors
of `6` and `15` are exactly `±1, ±3`: `2` divides `6` alone and `5` divides `15` alone. -/
theorem isCommonDivisor_neg_three_six_fifteen :
    IsCommonDivisor (-3) 6 15 ∧
      ∀ d : ℤ, IsCommonDivisor d 6 15 ↔ d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3 := by
  refine ⟨⟨⟨-2, by norm_num⟩, ⟨-5, by norm_num⟩⟩, fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨h6, h15⟩
    have h3 : d ∣ 3 := by
      have h := dvd_sub h15 (Dvd.dvd.mul_left h6 2)
      rwa [show (15 : ℤ) - 2 * 6 = 3 by norm_num] at h
    have hle : d ≤ 3 := Int.le_of_dvd (by norm_num) h3
    have hge : -d ≤ 3 := Int.le_of_dvd (by norm_num) (neg_dvd.2 h3)
    have hge' : -3 ≤ d := by omega
    interval_cases d <;> first | omega | exact absurd h3 (by decide)
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩

/-- `4` divides `8` but not `6`, so it is not a common divisor of `8` and `6`. -/
theorem not_isCommonDivisor_four_eight_six : ¬IsCommonDivisor 4 8 6 := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- `4` divides `8` but not `6`, so it is not a common divisor of `6` and `8`: the first
condition `d ∣ a` fails while the second holds. -/
theorem not_isCommonDivisor_four_six_eight : ¬IsCommonDivisor 4 6 8 := by
  unfold Int.IsCommonDivisor; decide

/-- Every integer, `0` included, is a common divisor of `0` and `0`. -/
theorem isCommonDivisor_zero_zero (d : ℤ) : IsCommonDivisor d 0 0 :=
  ⟨dvd_zero d, dvd_zero d⟩

/-- `gcd(0, 0) = 0`, `gcd(6, 4) = 2`, `gcd(6, 27) = 3`, and `gcd(0, a) = |a|` (so
`gcd(0, a) = a` holds for `a ≥ 0` only; `gcd(0, -3) = 3`). And the integers of the
form `6x + 4y` are exactly the multiples of `gcd(6, 4)`.
Against the module's `Int.IsCommonDivisor` and `Int.IsInLowestTerms`: the common divisors of `6`
and `4` are exactly the divisors of `gcd(6, 4)`; and dividing `a` and `b ≠ 0` by `gcd(a, b)`
gives a fraction in lowest terms. -/
theorem gcd_test_six_four_six_twentySeven :
    Int.gcd 0 0 = 0 ∧ Int.gcd 6 4 = 2 ∧ Int.gcd 6 27 = 3 ∧ Int.gcd 0 (-3) = 3 ∧
      (∀ a : ℤ, (Int.gcd 0 a : ℤ) = |a|) ∧
      (∀ n : ℤ, (∃ x y : ℤ, 6 * x + 4 * y = n) ↔ (Int.gcd 6 4 : ℤ) ∣ n) ∧
      (∀ d : ℤ, IsCommonDivisor d 6 4 ↔ d ∣ (Int.gcd 6 4 : ℤ)) ∧
      ∀ a b : ℤ, b ≠ 0 →
        IsInLowestTerms (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun a => ?_, fun n => ?_,
    fun d => ⟨fun h => Int.dvd_coe_gcd h.1 h.2, fun h => ⟨Dvd.dvd.trans h (Int.gcd_dvd_left 6 4),
      Dvd.dvd.trans h (Int.gcd_dvd_right 6 4)⟩⟩, fun a b hb => ?_⟩
  · rw [Int.gcd_zero_left, Int.natCast_natAbs]
  · have hg : ((Int.gcd 6 4 : ℕ) : ℤ) = 2 := by norm_num
    rw [hg]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ⟨3 * x + 2 * y, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, -k, by omega⟩
  · have hg : 0 < Int.gcd a b :=
      Nat.pos_of_ne_zero fun h0 => hb (Int.gcd_eq_zero_iff.mp h0).2
    refine ⟨fun h0 => hb ?_, Int.gcd_div_gcd_div_gcd hg⟩
    have hmul := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
    rw [h0, zero_mul] at hmul
    exact hmul.symm

/-- Agreement for `nt-def-greatest-common-divisor`: an integer `d` is a greatest common divisor
of `a` and `b` in the source's sense (`d` is non-negative, a common divisor of `a` and `b`, and
every common divisor of `a` and `b` divides `d`) exactly when `d = Int.gcd a b`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.2, unnumbered
(definition of greatest common divisor).
Catalogue: nt-def-greatest-common-divisor. -/
theorem gcd_agreement (a b d : ℤ) :
    (0 ≤ d ∧ IsCommonDivisor d a b ∧ ∀ e : ℤ, IsCommonDivisor e a b → e ∣ d) ↔
      d = (Int.gcd a b : ℤ) := by
  constructor
  · rintro ⟨h0, ⟨hda, hdb⟩, hmax⟩
    exact Int.dvd_antisymm h0 (Int.natCast_nonneg _) (Int.dvd_coe_gcd hda hdb)
      (hmax _ ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩)
  · rintro rfl
    exact ⟨Int.natCast_nonneg _, ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩,
      fun e he => Int.dvd_coe_gcd he.1 he.2⟩

/-- `gcd(8, 15) = 1`, so `8` and `15` are relatively prime. And every integer is an
integer combination `x · 8 + y · 15` (which fails for a pair that is not relatively prime).
Against the module's `Int.IsCommonDivisor` and `Int.IsInLowestTerms`: the common divisors of `8`
and `15` are exactly `±1`; and for `b ≠ 0`, `a` and `b` are relatively prime exactly when `a / b`
is in lowest terms. -/
theorem isCoprime_eight_fifteen :
    Int.gcd 8 15 = 1 ∧ IsCoprime (8 : ℤ) 15 ∧ (∀ n : ℤ, ∃ x y : ℤ, x * 8 + y * 15 = n) ∧
      (∀ d : ℤ, IsCommonDivisor d 8 15 ↔ d = 1 ∨ d = -1) ∧
      ∀ a b : ℤ, b ≠ 0 → (IsCoprime a b ↔ IsInLowestTerms a b) := by
  have h : IsCoprime (8 : ℤ) 15 := ⟨2, -1, by norm_num⟩
  refine ⟨by norm_num, h, fun n => ⟨2 * n, -n, by omega⟩, fun d => ⟨fun hd => ?_, ?_⟩,
    fun a b hb => ⟨fun hab => ⟨hb, Int.isCoprime_iff_gcd_eq_one.mp hab⟩,
      fun hab => Int.isCoprime_iff_gcd_eq_one.mpr hab.2⟩⟩
  · exact Int.isUnit_iff.mp (IsCoprime.isUnit_of_dvd' h hd.1 hd.2)
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩

/-- Agreement for `nt-def-relatively-prime`: `IsCoprime a b` on `ℤ` (Bézout form) is the source's
`gcd(a, b) = 1`, and is equivalent to the only common divisors of `a` and `b` being `±1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.2, unnumbered
(definition of relatively prime).
Catalogue: nt-def-relatively-prime. -/
theorem isCoprime_agreement (a b : ℤ) :
    (IsCoprime a b ↔ Int.gcd a b = 1) ∧
      (IsCoprime a b ↔ ∀ d : ℤ, IsCommonDivisor d a b → d = 1 ∨ d = -1) := by
  refine ⟨Int.isCoprime_iff_gcd_eq_one, fun h d hd => ?_, fun h => ?_⟩
  · exact Int.isUnit_iff.mp (h.isUnit_of_dvd' hd.1 hd.2)
  · have h1 := h (Int.gcd a b) ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by omega)

/-- `gcd(4, 6, 10) = 2`. And the divisors of `gcd(4, 6, 10)` are exactly the common
divisors of `4`, `6` and `10`.
Against the module's `Int.IsCommonDivisor`: an integer is a common divisor of `4` and `6` and a
common divisor of `6` and `10` exactly when it divides `gcd(4, 6, 10)`. -/
theorem finsetGcd_four_six_ten :
    (Finset.univ : Finset (Fin 3)).gcd ![(4 : ℤ), 6, 10] = 2 ∧
      (∀ d : ℤ, d ∣ (Finset.univ : Finset (Fin 3)).gcd ![(4 : ℤ), 6, 10] ↔
        d ∣ 4 ∧ d ∣ 6 ∧ d ∣ 10) ∧
      ∀ d : ℤ, (IsCommonDivisor d 4 6 ∧ IsCommonDivisor d 6 10) ↔
        d ∣ (Finset.univ : Finset (Fin 3)).gcd ![(4 : ℤ), 6, 10] := by
  have hdiv : ∀ d : ℤ, d ∣ (Finset.univ : Finset (Fin 3)).gcd ![(4 : ℤ), 6, 10] ↔
      d ∣ 4 ∧ d ∣ 6 ∧ d ∣ 10 := by
    intro d
    rw [Finset.dvd_gcd_iff]
    constructor
    · intro h
      exact ⟨h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _), h 2 (Finset.mem_univ _)⟩
    · rintro ⟨h4, h6, h10⟩ i -
      fin_cases i
      · exact h4
      · exact h6
      · exact h10
  refine ⟨by decide +kernel, hdiv, fun d => ⟨fun h => (hdiv d).2 ⟨h.1.1, h.1.2, h.2.2⟩,
    fun h => ?_⟩⟩
  obtain ⟨h4, h6, h10⟩ := (hdiv d).1 h
  exact ⟨⟨h4, h6⟩, ⟨h6, h10⟩⟩

/-- Agreement for `nt-def-greatest-common-divisor-of-several-integers`: for integers
`a_1, …, a_k`, an integer `d` is the greatest common divisor in the source's sense (`d` is
non-negative, `d ∣ a_i` for every `i`, and every common divisor of the `a_i` divides `d`) exactly
when `d = Finset.gcd Finset.univ a`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.3, unnumbered
(generalizing gcd to many integers).
Catalogue: nt-def-greatest-common-divisor-of-several-integers. -/
theorem finsetGcd_agreement {k : ℕ} (a : Fin k → ℤ) (d : ℤ) :
    (0 ≤ d ∧ (∀ i, d ∣ a i) ∧ ∀ e : ℤ, (∀ i, e ∣ a i) → e ∣ d) ↔
      d = Finset.gcd Finset.univ a := by
  have hnn : (0 : ℤ) ≤ Finset.gcd Finset.univ a :=
    Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  constructor
  · rintro ⟨h0, hd, hmax⟩
    exact Int.dvd_antisymm h0 hnn (Finset.dvd_gcd fun i _ => hd i)
      (hmax _ fun i => Finset.gcd_dvd (Finset.mem_univ i))
  · rintro rfl
    exact ⟨hnn, fun i => Finset.gcd_dvd (Finset.mem_univ i),
      fun e he => Finset.dvd_gcd fun i _ => he i⟩

/-- `2, 3, 5` are pairwise relatively prime; `6, 10, 15` are not, although their
joint gcd is `1`.
Against the module's `Int.IsCommonDivisor`: each two of `6, 10, 15` have a common divisor greater
than `1` (`2`, `3` and `5`), while an integer that is a common divisor of `6` and `10` and of
`10` and `15` is `±1`; and two distinct entries of `2, 3, 5` have no common divisor but `±1`. -/
theorem pairwise_isCoprime_two_three_five :
    Pairwise (Function.onFun IsCoprime ![(2 : ℤ), 3, 5]) ∧
      ¬Pairwise (Function.onFun IsCoprime ![(6 : ℤ), 10, 15]) ∧
      (IsCommonDivisor 2 6 10 ∧ IsCommonDivisor 3 6 15 ∧ IsCommonDivisor 5 10 15) ∧
      (∀ d : ℤ, IsCommonDivisor d 6 10 → IsCommonDivisor d 10 15 → d = 1 ∨ d = -1) ∧
      ∀ (d : ℤ) (i j : Fin 3), i ≠ j →
        IsCommonDivisor d (![(2 : ℤ), 3, 5] i) (![(2 : ℤ), 3, 5] j) → d = 1 ∨ d = -1 := by
  have hpw : Pairwise (Function.onFun IsCoprime ![(2 : ℤ), 3, 5]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Function.onFun, Int.isCoprime_iff_gcd_eq_one] <;> norm_num
  refine ⟨hpw, fun h => ?_,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
    fun d h1 h2 => ?_, fun d i j hij hd => ?_⟩
  · have h01 := h (i := 0) (j := 1) (by decide)
    simp only [Function.onFun, Int.isCoprime_iff_gcd_eq_one] at h01
    norm_num at h01
  · have hd1 : d ∣ 1 := by
      have hsum := dvd_sub (dvd_add h1.1 h1.2) h2.2
      rwa [show (6 : ℤ) + 10 - 15 = 1 by norm_num] at hsum
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd1)
  · have hc : IsCoprime (![(2 : ℤ), 3, 5] i) (![(2 : ℤ), 3, 5] j) := hpw hij
    exact Int.isUnit_iff.mp (IsCoprime.isUnit_of_dvd' hc hd.1 hd.2)

/-- Agreement for `nt-def-pairwise-relatively-prime`: a family `a` of integers satisfies
`Pairwise (Function.onFun IsCoprime a)` exactly when it is pairwise relatively prime in the
source's sense: `gcd(a_i, a_j) = 1` for all indices `i, j` with `i ≠ j`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.3, unnumbered
(definition of pairwise relatively prime).
Catalogue: nt-def-pairwise-relatively-prime. -/
theorem pairwise_isCoprime_agreement {ι : Type*} (a : ι → ℤ) :
    Pairwise (Function.onFun IsCoprime a) ↔ ∀ i j, i ≠ j → Int.gcd (a i) (a j) = 1 :=
  ⟨fun h _ _ hij => Int.isCoprime_iff_gcd_eq_one.mp (h hij),
    fun h _ _ hij => Int.isCoprime_iff_gcd_eq_one.mpr (h _ _ hij)⟩

/-- `6/8` is not in lowest terms, `3/4` is, and they are the same rational number. -/
theorem isInLowestTerms_three_four :
    IsInLowestTerms 3 4 ∧ ¬IsInLowestTerms 6 8 ∧ ((6 : ℚ) / 8 = 3 / 4) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun h => ?_, by norm_num⟩
  have h2 := h.2
  norm_num at h2

/-- `1 / 0` is not a fraction, so it is not in lowest terms, although `gcd(1, 0) = 1`. -/
theorem not_isInLowestTerms_one_zero : ¬IsInLowestTerms 1 0 :=
  fun h => h.1 rfl

/-- No sign is imposed on the denominator: `(-3)/(-4)` is in lowest terms, and `a / b` is in
lowest terms exactly when `a / (-b)` is. -/
theorem isInLowestTerms_neg_three_neg_four :
    IsInLowestTerms (-3) (-4) ∧ ∀ a b : ℤ, IsInLowestTerms a b ↔ IsInLowestTerms a (-b) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun a b => ?_⟩
  simp only [Int.IsInLowestTerms, Int.gcd_neg, neg_ne_zero]

/-- Agreement with Mathlib's `ℚ`: every rational's numerator and denominator are in lowest terms. -/
theorem isInLowestTerms_num_den (q : ℚ) : IsInLowestTerms q.num q.den :=
  ⟨Int.natCast_ne_zero.2 q.den_nz, q.reduced⟩

end Int

namespace Nat

/-- `2, 3, 5, 7, 11, 13, 17` are prime and `1` is not. And the primes that divide
`30` are exactly `2, 3, 5`.
Against the module's `Nat.eratosthenesSieve` and `Nat.IsComposite`: these seven primes
are exactly the output of the sieve with bound `17`; and a natural number `n > 1` is prime
exactly when it is not composite. -/
theorem prime_test_two_to_seventeen :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧
      Nat.Prime 17 ∧ ¬Nat.Prime 1 ∧
      (∀ p : ℕ, Nat.Prime p → (p ∣ 30 ↔ p = 2 ∨ p = 3 ∨ p = 5)) ∧
      eratosthenesSieve 17 = {2, 3, 5, 7, 11, 13, 17} ∧
      ∀ n : ℕ, 1 < n → (Nat.Prime n ↔ ¬IsComposite n) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun p hp => ⟨fun h => ?_, ?_⟩, by decide +kernel,
    fun n hn => ⟨fun hp hc => hc.2 hp, fun h => Classical.byContradiction fun hp => h ⟨hn, hp⟩⟩⟩
  · have hle : p ≤ 30 := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | exact absurd hp (by norm_num)
  · rintro (rfl | rfl | rfl) <;> decide

/-- Agreement for `nt-def-prime-number`: `Nat.Prime n` is the source's definition: `n > 1` and no
positive integers besides `1` and `n` divide `n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.1, unnumbered
('Primes and composites').
See more: Stein, Elementary Number Theory, §1.1, Definition 1.1.3 (Prime and Composite).
Catalogue: nt-def-prime-number. -/
theorem prime_agreement (n : ℕ) :
    Nat.Prime n ↔ 1 < n ∧ ∀ m : ℕ, 0 < m → m ∣ n → m = 1 ∨ m = n :=
  Nat.prime_def.trans
    ⟨fun ⟨h, H⟩ => ⟨h, fun m _ hm => H m hm⟩,
      fun ⟨h, H⟩ => ⟨h, fun m hm => H m (Nat.pos_of_dvd_of_pos hm (by omega)) hm⟩⟩

/-- `4, 6, 8, 9, 10` are composite. And `n` is composite exactly when `n = a b`
with `1 < a` and `1 < b` (so `0`, `1` and the primes are not). -/
theorem isComposite_four_six_eight_nine_ten :
    IsComposite 4 ∧ IsComposite 6 ∧ IsComposite 8 ∧ IsComposite 9 ∧ IsComposite 10 ∧
      ∀ n : ℕ, IsComposite n ↔ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b := by
  have hfive :
      IsComposite 4 ∧ IsComposite 6 ∧ IsComposite 8 ∧ IsComposite 9 ∧ IsComposite 10 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
  refine ⟨hfive.1, hfive.2.1, hfive.2.2.1, hfive.2.2.2.1, hfive.2.2.2.2, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, hp⟩
    obtain ⟨m, ⟨c, rfl⟩, hm2, hmn⟩ := (Nat.not_prime_iff_exists_dvd_lt h1).1 hp
    refine ⟨m, c, hm2, ?_, rfl⟩
    by_contra hc
    have hc1 : c ≤ 1 := by omega
    have hle : m * c ≤ m * 1 := Nat.mul_le_mul_left m hc1
    omega
  · rintro ⟨a, b, ha, hb, rfl⟩
    have h4 : 2 * 2 ≤ a * b := Nat.mul_le_mul ha hb
    exact ⟨by omega, Nat.not_prime_mul (by omega) (by omega)⟩

/-- `1` is neither prime nor composite. -/
theorem not_isComposite_one : ¬IsComposite 1 ∧ ¬Nat.Prime 1 :=
  ⟨fun h => absurd h.1 (lt_irrefl 1), Nat.not_prime_one⟩

/-- `0` is not composite: the word is reserved for positive integers. -/
theorem not_isComposite_zero : ¬IsComposite 0 :=
  fun h => absurd h.1 (by decide)

/-- A prime, `7`, is not composite. -/
theorem not_isComposite_seven : ¬IsComposite 7 :=
  fun h => h.2 (by norm_num)

/-- With bound `30` the sieve returns exactly the primes `p ≤ 30`. -/
theorem eratosthenesSieve_thirty :
    eratosthenesSieve 30 = (Finset.Icc 2 30).filter Nat.Prime := by
  decide +kernel

/-- With the square bound `49 = 7²` the loop must reach `k = ⌊√49⌋ = 7`: the output is the primes
`p ≤ 49`, without `49`. -/
theorem eratosthenesSieve_fortyNine :
    eratosthenesSieve 49 = (Finset.Icc 2 49).filter Nat.Prime := by
  decide +kernel

/-- Degenerate bounds: nothing for `n = 0, 1`, and `{2}` for `n = 2` (empty loop). -/
theorem eratosthenesSieve_zero_one_two :
    eratosthenesSieve 0 = ∅ ∧ eratosthenesSieve 1 = ∅ ∧ eratosthenesSieve 2 = {2} := by
  decide +kernel

/-- A step at an index that is no longer in the set changes nothing: `4 ∉ {2, 3, 8}`, so the
step with bound `10` at `k = 4` keeps `8 = 2 · 4` in the set. And this is the law of the guard
`A[k] = 1`: for every bound, a step at an index outside the set returns the set. -/
theorem eratosthenesStep_ten_two_three_eight_four :
    Nat.eratosthenesStep 10 {2, 3, 8} 4 = {2, 3, 8} ∧
      ∀ (n : ℕ) (A : Finset ℕ) (k : ℕ), k ∉ A → Nat.eratosthenesStep n A k = A := by
  refine ⟨by decide, fun n A k hk => ?_⟩
  simp [Nat.eratosthenesStep, hk]

end Nat

namespace DivisibilityElementaryFallback

/-- On the guard `k = 2 ≠ 0`, one pass with bound `10` removes `4, 6, 8, 10` from `{2, …, 10}`,
so the value differs from the fallback `A`. And from the full array `{2, …, n}` the value differs
from the fallback at every index `k ≥ 2` with `2k ≤ n`: the pass removes `2k`. -/
theorem eratosthenesStep_ten_two :
    Nat.eratosthenesStep 10 (Finset.Icc 2 10) 2 = {2, 3, 5, 7, 9} ∧
      Nat.eratosthenesStep 10 (Finset.Icc 2 10) 2 ≠ Finset.Icc 2 10 ∧
      ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
        Nat.eratosthenesStep n (Finset.Icc 2 n) k ≠ Finset.Icc 2 n := by
  have hten : Nat.eratosthenesStep 10 (Finset.Icc 2 10) 2 = {2, 3, 5, 7, 9} ∧
      Nat.eratosthenesStep 10 (Finset.Icc 2 10) 2 ≠ Finset.Icc 2 10 := by
    decide +kernel
  refine ⟨hten.1, hten.2, fun n k hk hn h => ?_⟩
  have hkmem : k ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨hk, by omega⟩
  have h2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).2 hn
  have hnot : 2 * k ∉ Nat.eratosthenesStep n (Finset.Icc 2 n) k := by
    simp only [Nat.eratosthenesStep, if_pos hkmem]
    intro hm
    exact (Finset.mem_sdiff.1 hm).2
      (Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by omega, h2⟩, rfl⟩)
  rw [h] at hnot
  exact hnot (Finset.mem_Icc.2 ⟨by omega, hn⟩)

/-- On the guard `1 ≤ Nat.sqrt 4 = 2`, the sieve with bound `4` returns `{2, 3}`, which differs
from the fallback `Finset.Icc 2 4 = {2, 3, 4}`. -/
theorem eratosthenesSieve_four :
    Nat.eratosthenesSieve 4 = {2, 3} ∧ Nat.eratosthenesSieve 4 ≠ Finset.Icc 2 4 := by
  decide +kernel

end DivisibilityElementaryFallback

