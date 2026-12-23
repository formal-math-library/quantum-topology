import Canon.Lemmas.CyclicExpansion.Lipschitz
import Mathlib.Analysis.Complex.Basic

/-!
# The sums over the integers of a cyclic expansion at a complex number of modulus one

For a Lipschitz map `f : ℝ → ℝ` vanishing outside a bounded interval, a complex number `z` of
modulus one and integers `p ≥ 1`, `N ≥ 0`, summation by parts gives

`(1 - z ^ N) ∑_{n ∈ ℤ} f(n/p) z ^ n = ∑_{n ∈ ℤ} (f(n/p) - f((n - N)/p)) z ^ n`,

a sum of at most `2Rp + N + 1` terms of size at most `L N / p`.  So the sum
`(1/p) ∑_{n ∈ ℤ} f(n/p) z ^ n` of a cyclic expansion is of size `O(1/p)` after multiplication by
`1 - z ^ N`, uniformly in `z`: this is the computation in the proof of Proposition 1.4 of Marché
and Santharoubane, with `N = 1`.
-/

namespace CyclicExpansion

open Finset

/-- Summation by parts over the integers: for a family `a` of reals with finite support and a
non-zero complex number `z`, `(1 - z ^ N) ∑ a_n z ^ n = ∑ (a_n - a_{n - N}) z ^ n`. -/
theorem one_sub_zpow_mul_finsum (a : ℤ → ℝ) (ha : (Function.support a).Finite) {z : ℂ}
    (hz : z ≠ 0) (N : ℤ) :
    (1 - z ^ N) * ∑ᶠ n : ℤ, a n • z ^ n = ∑ᶠ n : ℤ, (a n - a (n - N)) • z ^ n := by
  have h1 : (Function.support fun n : ℤ => a n • z ^ n).Finite :=
    ha.subset fun n hn => by
      rw [Function.mem_support] at hn ⊢
      exact fun h => hn (by rw [h, zero_smul])
  have h2 : (Function.support fun n : ℤ => a (n - N) • z ^ n).Finite := by
    refine (ha.image fun n => n + N).subset fun n hn => ?_
    rw [Function.mem_support] at hn
    refine ⟨n - N, ?_, sub_add_cancel n N⟩
    rw [Function.mem_support]
    exact fun h => hn (by rw [h, zero_smul])
  have h3 : z ^ N * ∑ᶠ n : ℤ, a n • z ^ n = ∑ᶠ n : ℤ, a (n - N) • z ^ n := by
    calc z ^ N * ∑ᶠ n : ℤ, a n • z ^ n = ∑ᶠ n : ℤ, z ^ N * a n • z ^ n := mul_finsum _ _
      _ = ∑ᶠ n : ℤ, (fun k : ℤ => a (k - N) • z ^ k) (Equiv.addRight N n) :=
        finsum_congr fun n => by
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          rw [zpow_add₀ hz, mul_smul_comm, mul_comm]
      _ = ∑ᶠ n : ℤ, a (n - N) • z ^ n :=
        finsum_comp_equiv (Equiv.addRight N) (f := fun k : ℤ => a (k - N) • z ^ k)
  rw [sub_mul, one_mul, h3, ← finsum_sub_distrib h1 h2]
  exact finsum_congr fun n => (sub_smul _ _ _).symm

/-- A sum over the integers of real multiples of powers of a complex number of modulus one is
bounded by the sum of the absolute values of the multipliers. -/
theorem norm_finsum_smul_zpow_le (b : ℤ → ℝ) (J : Finset ℤ) (hJ : ∀ n, n ∉ J → b n = 0) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖∑ᶠ n : ℤ, b n • z ^ n‖ ≤ ∑ n ∈ J, |b n| := by
  rw [finsum_eq_sum_of_support_subset (s := J)]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_smul, norm_zpow, hz, one_zpow, mul_one, Real.norm_eq_abs]
  · intro n hn
    rw [Function.mem_support] at hn
    by_contra h
    exact hn (by rw [hJ n h, zero_smul])

/-- For an `L`-Lipschitz map `f` vanishing outside `[-R, R]`, a complex number `z` of modulus
one and `p ≠ 0`, the sum `∑_{n ∈ ℤ} f(n/p) z ^ n` times `1 - z ^ N` is of norm at most
`(2Rp + N + 1) L N / p`. -/
theorem norm_one_sub_zpow_mul_finsum_le {f : ℝ → ℝ} {L : ℝ} {R : ℕ}
    (hL : ∀ s t : ℝ, |f s - f t| ≤ L * |s - t|) (hR : ∀ t : ℝ, (R : ℝ) < |t| → f t = 0)
    (p : ℕ) (hp : p ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖(1 - z ^ (N : ℤ)) * ∑ᶠ n : ℤ, f (n / p) • z ^ n‖ ≤
      (2 * R * p + N + 1 : ℕ) * (L * N / p) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hzero : ∀ n : ℤ, (n < -((R : ℤ) * p) ∨ (R : ℤ) * p < n) → f (n / p) = 0 := by
    intro n hn
    refine hR _ ?_
    rw [abs_div, abs_of_pos hpR, lt_div_iff₀ hpR]
    have : (R : ℤ) * p < |n| := by
      rcases hn with h | h
      · have := neg_le_abs n
        omega
      · have := le_abs_self n
        omega
    exact_mod_cast this
  have hsupp : (Function.support fun n : ℤ => f (n / p)).Finite := by
    refine (Finset.Icc (-((R : ℤ) * p)) ((R : ℤ) * p)).finite_toSet.subset fun n hn => ?_
    rw [Function.mem_support] at hn
    rw [Finset.coe_Icc, Set.mem_Icc]
    by_contra h
    exact hn (hzero n (by omega))
  rw [one_sub_zpow_mul_finsum _ hsupp hz0]
  set J : Finset ℤ := Finset.Icc (-((R : ℤ) * p)) ((R : ℤ) * p + N) with hJ
  have hJ0 : ∀ n : ℤ, n ∉ J → f (n / p) - f ((n - (N : ℤ) : ℤ) / p) = 0 := by
    intro n hn
    rw [hJ, Finset.mem_Icc] at hn
    rw [hzero n (by omega), hzero (n - N) (by omega), sub_zero]
  refine (norm_finsum_smul_zpow_le (fun n : ℤ => f (n / p) - f ((n - (N : ℤ) : ℤ) / p)) J hJ0
    hz).trans ?_
  have hterm : ∀ n ∈ J, |f (n / p) - f ((n - (N : ℤ) : ℤ) / p)| ≤ L * N / p := by
    intro n _
    refine (hL _ _).trans (le_of_eq ?_)
    have : ((n : ℝ) / p - ((n - (N : ℤ) : ℤ) : ℝ) / p) = N / p := by
      push_cast
      ring
    rw [this, abs_of_nonneg (by positivity), mul_div_assoc]
  have hcard : J.card = 2 * R * p + N + 1 := by
    rw [hJ, Int.card_Icc]
    have : (R : ℤ) * p + N + 1 - -((R : ℤ) * p) = ((2 * R * p + N + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, hcard]

/-- The sums over `ℤ` of a cyclic expansion, evaluated at a complex number `ζ` of modulus one,
are of size `O(1/p)` after multiplication by `1 - ζ ^ (m N)`: for maps `f j` that are continuous,
have compact support and are piecewise polynomial, integers `m`, `a j` and `N ≥ 0` there is a
constant `C` with

`‖(1 - ζ ^ (m N)) (1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) ζ ^ (m n + a_j)‖ ≤ C / p`

for every `p ≠ 0` and every `ζ` of modulus one. -/
theorem exists_norm_one_sub_zpow_mul_sum_finsum_le {J : Type*} [Fintype J] (m : ℤ) (a : J → ℤ)
    (f : J → ℝ → ℝ)
    (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : Polynomial ℝ, ∀ t ∈ Set.Ioo a b, f j t = q.eval t) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p ≠ 0 → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖(1 - ζ ^ (m * (N : ℤ))) * ((1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ,
        f j (n / p) • ζ ^ (m * n + a j))‖ ≤ C / p := by
  choose B R _ _ hfR using fun j => exists_bound_of_hasCompactSupport (hf j).1 (hf j).2.1
  choose L hL0 hL using fun j => exists_lipschitz_of_piecewise_eval (hf j).1 (hf j).2.1 (hf j).2.2
  refine ⟨∑ j, (2 * R j + N + 1 : ℕ) * (L j * N),
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hL0 j) (Nat.cast_nonneg _)),
    fun p hp ζ hζ => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  have hz : ‖ζ ^ m‖ = 1 := by rw [norm_zpow, hζ, one_zpow]
  have hinner : ∀ j, ∑ᶠ n : ℤ, f j (n / p) • ζ ^ (m * n + a j) =
      ζ ^ a j * ∑ᶠ n : ℤ, f j (n / p) • (ζ ^ m) ^ n := by
    intro j
    rw [mul_finsum]
    refine finsum_congr fun n => ?_
    rw [zpow_add₀ hζ0, zpow_mul, mul_smul_comm, mul_comm]
  have hterm : ∀ j, ‖(1 - ζ ^ (m * (N : ℤ))) * ∑ᶠ n : ℤ, f j (n / p) • ζ ^ (m * n + a j)‖ ≤
      (2 * R j * p + N + 1 : ℕ) * (L j * N / p) := by
    intro j
    rw [hinner j, mul_left_comm, norm_mul, norm_zpow, hζ, one_zpow, one_mul, zpow_mul]
    exact norm_one_sub_zpow_mul_finsum_le (hL j) (hfR j) p hp hz N
  rw [mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_sum,
    one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) hpR.le
  refine (hterm j).trans ?_
  have h1 : ((2 * R j * p + N + 1 : ℕ) : ℝ) ≤ (2 * R j + N + 1 : ℕ) * p := by
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have : 2 * R j * p + N + 1 ≤ (2 * R j + N + 1) * p := by nlinarith
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ L j * N / p :=
    div_nonneg (mul_nonneg (hL0 j) (Nat.cast_nonneg _)) hpR.le
  calc ((2 * R j * p + N + 1 : ℕ) : ℝ) * (L j * N / p)
      ≤ ((2 * R j + N + 1 : ℕ) * p) * (L j * N / p) := mul_le_mul_of_nonneg_right h1 h2
    _ = (2 * R j + N + 1 : ℕ) * (L j * N) := by field_simp

end CyclicExpansion
