import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A sum over the integers that is not small

For a map `f ≥ 0` which vanishes outside `(-1/8, 1/8)` and is at least `1/2` on `[0, 1/16]`, the
sum `(1/p) ∑_{n ∈ ℤ} f(n/p) ζ ^ (2n)` at the primitive `2p`-th root of unity `ζ = exp(iπ/p)` has
real part at least `1/64`, for every `p ≠ 0`: it is a Riemann sum of `f(t) cos(2πt)`.  So the sums
over `ℤ` of a cyclic expansion need not tend to `0` at the roots of unity near `1`.
-/

namespace CyclicExpansion

open Finset

/-- For `f ≥ 0` vanishing outside `(-1/8, 1/8)` and at least `1/2` on `[0, 1/16]`, and `p ≠ 0`,
the real part of `(1/p) ∑_{n ∈ ℤ} f(n/p) ζ ^ (2n)` at `ζ = exp(2πi/(2p))` is at least `1/64`. -/
theorem one_div_le_re_finsum_smul_exp {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hfs : ∀ t, 1 / 8 ≤ |t| → f t = 0) (hfh : ∀ t, 0 ≤ t → t ≤ 1 / 16 → 1 / 2 ≤ f t) (p : ℕ)
    (hp : p ≠ 0) :
    1 / 64 ≤ ((1 / (p : ℝ)) • ∑ᶠ n : ℤ,
      f (n / p) • Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^ (2 * n)).re := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hcos : ∀ x : ℝ, |x| ≤ Real.pi / 4 → 1 / 2 ≤ Real.cos x := fun x hx => by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hpow : ∀ n : ℤ, (Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^ (2 * n)).re =
      Real.cos (2 * Real.pi * (n / p)) := by
    intro n
    rw [← Complex.exp_int_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    field_simp
  set J : Finset ℤ := Finset.Icc (-(p : ℤ)) p with hJ
  have hsupp : (Function.support fun n : ℤ =>
      f (n / p) • Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^ (2 * n)) ⊆ J := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hnJ
    apply hn
    have hbig : (1 : ℝ) / 8 ≤ |(n : ℝ) / p| := by
      rw [abs_div, abs_of_pos hpR, le_div_iff₀ hpR]
      have h1 : (p : ℤ) < |n| := by
        rw [hJ, Finset.coe_Icc, Set.mem_Icc, not_and_or] at hnJ
        rcases hnJ with h | h
        · have := neg_le_abs n
          omega
        · have := le_abs_self n
          omega
      have h2 : (p : ℝ) < |(n : ℝ)| := by exact_mod_cast h1
      linarith
    rw [hfs _ hbig, zero_smul]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.re_sum]
  have hterm : ∀ n : ℤ, (f (n / p) • Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^
      (2 * n)).re = f (n / p) * Real.cos (2 * Real.pi * (n / p)) := by
    intro n
    rw [Complex.real_smul, Complex.re_ofReal_mul, hpow]
  rw [sum_congr rfl fun n _ => hterm n]
  have hnonneg : ∀ n : ℤ, 0 ≤ f (n / p) * Real.cos (2 * Real.pi * (n / p)) := by
    intro n
    by_cases hbig : (1 : ℝ) / 8 ≤ |(n : ℝ) / p|
    · rw [hfs _ hbig, zero_mul]
    · rw [not_le] at hbig
      refine mul_nonneg (hf0 _) (le_trans (by norm_num) (hcos _ ?_))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
  set J₀ : Finset ℤ := Finset.Icc 0 ((p / 16 : ℕ) : ℤ) with hJ₀
  have hsub : J₀ ⊆ J := by
    intro n hn
    rw [hJ₀, Finset.mem_Icc] at hn
    rw [hJ, Finset.mem_Icc]
    have := Nat.div_le_self p 16
    omega
  have hquarter : ∀ n ∈ J₀, (1 : ℝ) / 4 ≤ f (n / p) * Real.cos (2 * Real.pi * (n / p)) := by
    intro n hn
    rw [hJ₀, Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn16 : (n : ℝ) / p ≤ 1 / 16 := by
      rw [div_le_iff₀ hpR]
      have h1 : 16 * n ≤ (p : ℤ) := by
        have := Nat.div_mul_le_self p 16
        omega
      have h2 : (16 : ℝ) * n ≤ p := by exact_mod_cast h1
      linarith
    have h0 : (0 : ℝ) ≤ n / p := div_nonneg hn0 hpR.le
    have hc : 1 / 2 ≤ Real.cos (2 * Real.pi * (n / p)) := by
      refine hcos _ ?_
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.pi_pos]
    have hfn := hfh _ h0 hn16
    nlinarith
  have hcard : (J₀.card : ℝ) = (p / 16 : ℕ) + 1 := by
    rw [hJ₀, Int.card_Icc]
    have : ((p / 16 : ℕ) : ℤ) + 1 - 0 = ((p / 16 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    push_cast
    ring
  have hdiv : (p : ℝ) / 16 ≤ (p / 16 : ℕ) + 1 := by
    have h1 : p < 16 * (p / 16 + 1) := by
      have := Nat.lt_div_mul_add (a := p) (b := 16) (by norm_num)
      omega
    have h2 : (p : ℝ) < 16 * ((p / 16 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hsum : (p : ℝ) / 64 ≤ ∑ n ∈ J, f (n / p) * Real.cos (2 * Real.pi * (n / p)) := by
    calc (p : ℝ) / 64 ≤ J₀.card * (1 / 4) := by rw [hcard]; linarith
      _ = ∑ n ∈ J₀, (1 : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ J₀, f (n / p) * Real.cos (2 * Real.pi * (n / p)) := sum_le_sum hquarter
      _ ≤ ∑ n ∈ J, f (n / p) * Real.cos (2 * Real.pi * (n / p)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnonneg n
  calc (1 : ℝ) / 64 = 1 / (p : ℝ) * ((p : ℝ) / 64) := by field_simp
    _ ≤ 1 / (p : ℝ) * ∑ n ∈ J, f (n / p) * Real.cos (2 * Real.pi * (n / p)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

/-- A sum over two indices whose second family of coefficients vanishes reduces to the first
index: `∑_{α < 2} ∑_{n ∈ ℤ} c_α(n) w_α(n)` with `c_1 = 0` is `∑_{n ∈ ℤ} c_0(n) w_0(n)`. -/
theorem sum_fin_two_ite_finsum {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : ℤ → ℝ)
    (w : Fin (2 * 1) → ℤ → M) :
    ∑ α : Fin (2 * 1), ∑ᶠ n : ℤ, (if (α : ℕ) = 0 then g n else 0) • w α n =
      ∑ᶠ n : ℤ, g n • w ⟨0, by norm_num⟩ n := by
  rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 * 1))]
  · simp
  · intro b _ hb
    have hb0 : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [hb0]
  · intro h
    exact absurd (Finset.mem_univ _) h

end CyclicExpansion
