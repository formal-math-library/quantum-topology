/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.BullettMacdonald
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.LinearCombination

/-!
# Relations between the Adem relations

The Adem relations in one degree are the coefficients of a symmetric binary form. The six ways to
reorder a product of three total squares give a relation between them, the hexagon. Its solutions
of degree `18 · 2 ^ i` are spanned by two forms.

## Main results

* `ComplementaryLemmas.Steenrod.hexagon_eq_zero`: the hexagon.
* `ComplementaryLemmas.Steenrod.exists_eq_of_hexagon`: the solutions.
-/

namespace ComplementaryLemmas.Steenrod

theorem two_eq_zero (K : Type*) [CommRing K] [Algebra (ZMod 2) K] : (2 : K) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) K) 2]
  exact map_zero _

theorem add_pow_two_pow {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (x y : K) (i : ℕ) :
    (x + y) ^ 2 ^ i = x ^ 2 ^ i + y ^ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    linear_combination x ^ 2 ^ i * y ^ 2 ^ i * two_eq_zero K

section Hexagon

variable {K : Type*} [CommRing K]

/-- The sum over the six ways to exchange two neighbours among three total squares. -/
def hexagon (D : K → K → K) (p q r : K) : K :=
  D (p * (p + r)) (q * (q + r)) + D (p ^ 2) (r ^ 2) + D (q * (q + p)) (r * (r + p)) +
    D (q ^ 2) (p ^ 2) + D (r * (r + q)) (p * (p + q)) + D (r ^ 2) (q ^ 2)

/-- A function of three total squares whose change under the exchange of neighbours is given by `B`
gives a hexagon. -/
theorem hexagon_eq_zero [Algebra (ZMod 2) K] {Λ : K → K → K → K} {B : K → K → K}
    (h₁ : ∀ x y z, Λ (x ^ 2 + x * y) (y ^ 2) z - Λ (y ^ 2 + x * y) (x ^ 2) z =
      B (x ^ 2 + x * y) (y ^ 2) - B (y ^ 2 + x * y) (x ^ 2))
    (h₂ : ∀ x y z, Λ z (x ^ 2 + x * y) (y ^ 2) - Λ z (y ^ 2 + x * y) (x ^ 2) =
      B (x ^ 2 + x * y) (y ^ 2) - B (y ^ 2 + x * y) (x ^ 2)) (p q r : K) :
    hexagon (fun x y => B (x ^ 2 + x * y) (y ^ 2) - B (y ^ 2 + x * y) (x ^ 2)) p q r = 0 := by
  have h := two_eq_zero K
  let W (p q r : K) : K := Λ (p * (p + q) * (p + r) * (p + q + r)) (q ^ 2 * (q + r) ^ 2) (r ^ 4)
  have e₁ (p q r : K) : B ((p * (p + r)) ^ 2 + p * (p + r) * (q * (q + r))) ((q * (q + r)) ^ 2) -
      B ((q * (q + r)) ^ 2 + p * (p + r) * (q * (q + r))) ((p * (p + r)) ^ 2) =
        W p q r - W q p r := by
    rw [← h₁ (p * (p + r)) (q * (q + r)) (r ^ 4)]
    congr 2
    · linear_combination -p ^ 2 * q * (p + r) * h
    · ring
    · linear_combination -q ^ 2 * p * (q + r) * h
    · ring
  have e₂ (p q r : K) : B ((q ^ 2) ^ 2 + q ^ 2 * r ^ 2) ((r ^ 2) ^ 2) -
      B ((r ^ 2) ^ 2 + q ^ 2 * r ^ 2) ((q ^ 2) ^ 2) = W p q r - W p r q := by
    rw [← h₂ (q ^ 2) (r ^ 2) (p * (p + q) * (p + r) * (p + q + r))]
    congr 2
    · linear_combination -q ^ 3 * r * h
    · ring
    · ring
    · linear_combination -r ^ 3 * q * h
    · ring
  simp only [hexagon]
  rw [e₁ p q r, e₂ q p r, e₁ q r p, e₂ r q p, e₁ r p q, e₂ p r q]
  ring

/-- The binary form with given coefficients. -/
def binaryForm [Algebra (ZMod 2) K] (N : ℕ) (d : ℕ → ZMod 2) (x y : K) : K :=
  ∑ k ∈ Finset.range (N + 1), d k • (x ^ k * y ^ (N - k))

theorem binaryForm_swap [Algebra (ZMod 2) K] (N : ℕ) (d : ℕ → ZMod 2) (x y : K) :
    binaryForm N d y x = binaryForm N (fun k => d (N - k)) x y := by
  rw [binaryForm, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega), mul_comm]

theorem binaryForm_sub [Algebra (ZMod 2) K] (N : ℕ) (d d' : ℕ → ZMod 2) (x y : K) :
    binaryForm N (fun k => d k - d' k) x y = binaryForm N d x y - binaryForm N d' x y := by
  simp [binaryForm, sub_smul, Finset.sum_sub_distrib]

end Hexagon

/-- The difference that measures the failure of the Adem relations is a symmetric binary form. -/
theorem exists_binaryForm (n : ℕ) (g : ℕ → ZMod 2) : ∃ d : ℕ → ZMod 2,
    (∀ k ≤ 2 * n, d (2 * n - k) = d k) ∧
      ∀ (K : Type) [CommRing K] [Algebra (ZMod 2) K] (x y : K),
        ademForm n g (x ^ 2 + x * y) (y ^ 2) - ademForm n g (y ^ 2 + x * y) (x ^ 2) =
          binaryForm (2 * n) d x y := by
  let e (k : ℕ) : ZMod 2 := ∑ b ∈ Finset.range (n + 1),
    g b * if n - b ≤ k then ((n - b).choose (k - (n - b)) : ZMod 2) else 0
  have he (K : Type) [CommRing K] [Algebra (ZMod 2) K] (x y : K) :
      ademForm n g (x ^ 2 + x * y) (y ^ 2) = binaryForm (2 * n) e x y := by
    simp only [ademForm, binaryForm, e, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [← Finset.smul_sum]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 hb)
    rw [Nat.add_sub_cancel, show 2 * (m + b) + 1 = m + ((m + 1) + 2 * b) by omega,
      Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range (2 * b)), add_zero,
      show x ^ 2 + x * y = x * (x + y) by ring, mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega), Nat.add_sub_cancel_left, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
        show 2 * (m + b) - (m + j) = m - j + 2 * b by omega]
      ring
    · intro j _
      rw [Nat.add_sub_cancel_left, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, ite_self,
        zero_smul]
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), zero_smul]
  refine ⟨fun k => e k - e (2 * n - k), fun k hk => ?_, fun K _ _ x y => ?_⟩
  · simp only
    rw [Nat.sub_sub_self hk, ← neg_sub, ZMod.neg_eq_self_mod_two]
  · rw [he K x y, mul_comm x y, he K y x, binaryForm_swap _ _ x y, ← binaryForm_sub]

open Polynomial

/-- The terms of first order of a binary form. -/
theorem eval_derivative_binaryForm {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (N : ℕ)
    (d : ℕ → ZMod 2) {f g : A[X]} {f₀ f₁ g₀ g₁ : A} (hf₀ : f.eval 0 = f₀)
    (hf₁ : (derivative f).eval 0 = f₁) (hg₀ : g.eval 0 = g₀) (hg₁ : (derivative g).eval 0 = g₁) :
    (derivative (binaryForm N d f g)).eval 0 = ∑ k ∈ Finset.range (N + 1), d k •
      ((k : A) * f₀ ^ (k - 1) * f₁ * g₀ ^ (N - k) +
        f₀ ^ k * ((N - k : ℕ) * g₀ ^ (N - k - 1) * g₁)) := by
  subst hf₀ hf₁ hg₀ hg₁
  simp [binaryForm, eval_finsetSum, derivative_pow]

/-- The terms of first order of a hexagon. -/
theorem sum_eq_zero_of_hexagon {N : ℕ} (hN : 2 < N) {d : ℕ → ZMod 2}
    (h : hexagon (binaryForm N d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) :
    ∑ k ∈ Finset.range (N + 1), d k • ((k : (ZMod 2)[X]) * (X ^ 2) ^ (k - 1) * X +
      (X ^ 2) ^ k * ((N - k : ℕ) : (ZMod 2)[X])) + d (N - 1) • ((1 + X) ^ (N - 1) * X) +
        d 1 • (X ^ 2 + X) ^ (N - 1) = 0 := by
  have h₁ := congrArg (fun f => (derivative f).eval 0) h
  simp only [hexagon, derivative_add, eval_add] at h₁
  rw [eval_derivative_binaryForm N d (f₀ := X ^ 2) (f₁ := X) (g₀ := 1) (g₁ := 1) (by simp [sq])
      (by simp) (by simp) (by simp),
    eval_derivative_binaryForm N d (f₀ := X ^ 2) (f₁ := 0) (g₀ := 0) (g₁ := 0) (by simp)
      (by simp [derivative_pow]) (by simp) (by simp),
    eval_derivative_binaryForm N d (f₀ := 1 + X) (f₁ := 0) (g₀ := 0) (g₁ := X) (by simp)
      (by simp) (by simp) (by simp),
    eval_derivative_binaryForm N d (f₀ := 1) (f₁ := 0) (g₀ := X ^ 2) (g₁ := 0) (by simp)
      (by simp) (by simp) (by simp [derivative_pow]),
    eval_derivative_binaryForm N d (f₀ := 0) (f₁ := 1) (g₀ := X ^ 2 + X) (g₁ := 0) (by simp)
      (by simp) (by simp; ring) (by simp),
    eval_derivative_binaryForm N d (f₀ := 0) (f₁ := 0) (g₀ := 1) (g₁ := 0) (by simp)
      (by simp) (by simp) (by simp)] at h₁
  simp only [mul_zero, zero_mul, add_zero, smul_zero, Finset.sum_const_zero, mul_one, one_pow,
    zero_add, derivative_zero, eval_zero] at h₁
  have h₂ : ∑ k ∈ Finset.range (N + 1), d k • ((1 + X) ^ k *
      (((N - k : ℕ) : (ZMod 2)[X]) * 0 ^ (N - k - 1) * X)) =
        d (N - 1) • ((1 + X) ^ (N - 1) * X) := by
    rw [Finset.sum_eq_single (N - 1)]
    · rw [Nat.sub_sub_self (by omega)]
      simp
    · intro k hk hk'
      rw [Finset.mem_range] at hk
      rcases eq_or_ne k N with rfl | hk''
      · simp
      · rw [zero_pow (by omega)]
        simp
    · intro hk
      exact absurd (Finset.mem_range.2 (by omega)) hk
  have h₃ : ∑ k ∈ Finset.range (N + 1), d k • ((k : (ZMod 2)[X]) * 0 ^ (k - 1) *
      (X ^ 2 + X) ^ (N - k)) = d 1 • (X ^ 2 + X) ^ (N - 1) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk'
      rcases eq_or_ne k 0 with rfl | hk''
      · simp
      · rw [zero_pow (by omega)]
        simp
    · intro hk
      exact absurd (Finset.mem_range.2 (by omega)) hk
  rwa [h₂, h₃] at h₁

theorem coeff_firstOrder (N k m : ℕ) : ((k : (ZMod 2)[X]) * (X ^ 2) ^ (k - 1) * X +
    (X ^ 2) ^ k * ((N - k : ℕ) : (ZMod 2)[X])).coeff m =
      (if m = 2 * (k - 1) + 1 then (k : ZMod 2) else 0) +
        if m = 2 * k then ((N - k : ℕ) : ZMod 2) else 0 := by
  rw [mul_assoc, ← pow_mul, ← pow_succ, ← pow_mul, ← C_eq_natCast, ← C_eq_natCast, coeff_add,
    coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_X_pow, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]

theorem coeff_odd {N j : ℕ} (hj : j < N) (d : ℕ → ZMod 2) :
    (∑ k ∈ Finset.range (N + 1), d k • ((k : (ZMod 2)[X]) * (X ^ 2) ^ (k - 1) * X +
      (X ^ 2) ^ k * ((N - k : ℕ) : (ZMod 2)[X]))).coeff (2 * j + 1) = d (j + 1) * (j + 1) := by
  rw [finsetSum_coeff, Finset.sum_eq_single (j + 1)]
  · rw [coeff_smul, coeff_firstOrder, if_pos (by omega), if_neg (by omega)]
    simp
  · intro k _ hk
    rw [coeff_smul, coeff_firstOrder, if_neg (by omega : ¬ _ = 2 * k)]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    · rw [if_neg (by omega)]
      simp
  · intro hk
    exact absurd (Finset.mem_range.2 (by omega)) hk

theorem coeff_even {N j : ℕ} (hj : j ≤ N) (d : ℕ → ZMod 2) :
    (∑ k ∈ Finset.range (N + 1), d k • ((k : (ZMod 2)[X]) * (X ^ 2) ^ (k - 1) * X +
      (X ^ 2) ^ k * ((N - k : ℕ) : (ZMod 2)[X]))).coeff (2 * j) = d j * (N - j : ℕ) := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_smul, coeff_firstOrder, if_neg (by omega), if_pos rfl, zero_add, smul_eq_mul]
  · intro k _ hk
    rw [coeff_smul, coeff_firstOrder, if_neg (by omega), if_neg (by omega), zero_add, smul_zero]
  · intro hk
    exact absurd (Finset.mem_range.2 (by omega)) hk

/-- A hexagon without terms of odd extreme degree. -/
theorem mul_eq_zero_of_hexagon {N : ℕ} (hN : 2 < N) {d : ℕ → ZMod 2} (h₁ : d 1 = 0)
    (h₂ : d (N - 1) = 0) (h : hexagon (binaryForm N d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) {k : ℕ}
    (hk : k ≤ N) : d k * k = 0 ∧ d k * (N - k : ℕ) = 0 := by
  have h₃ := sum_eq_zero_of_hexagon hN h
  rw [h₁, h₂, zero_smul, zero_smul, add_zero, add_zero] at h₃
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
      rw [Nat.cast_succ, ← coeff_odd hk d, h₃, coeff_zero]
  · rw [← coeff_even hk d, h₃, coeff_zero]

/-- In degrees divisible by four a hexagon has no terms of odd extreme degree. -/
theorem eq_zero_of_hexagon_four {m : ℕ} (hm : 1 < m) {d : ℕ → ZMod 2}
    (h : hexagon (binaryForm (4 * m) d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) : d (4 * m - 1) = 0 := by
  have h₁ := congrArg (coeff · (2 * 1 + 1)) (sum_eq_zero_of_hexagon (by omega) h)
  simp only [coeff_add, coeff_smul] at h₁
  rw [coeff_odd (by omega), coeff_mul_X, coeff_one_add_X_pow,
    show (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) by ring, mul_pow, coeff_X_pow_mul',
    if_neg (by omega), smul_zero, add_zero] at h₁
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have h₂ : (4 * (1 + n + 1) - 1).choose (2 * 1) = 2 * (4 * n ^ 2 + 13 * n + 10) + 1 := by
    rw [mul_one, Nat.choose_two_right, show 4 * (1 + n + 1) - 1 = 4 * n + 7 by omega,
      show 4 * n + 7 - 1 = 4 * n + 6 by omega]
    refine Nat.div_eq_of_eq_mul_right two_pos ?_
    ring
  have h₃ : (2 : ZMod 2) = 0 := rfl
  rw [h₂] at h₁
  simpa [one_add_one_eq_two, h₃] using h₁

theorem sum_range_two_mul_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), f k =
      ∑ k ∈ Finset.range (N + 1), f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ _ (2 * N + 1), ih,
      Finset.sum_range_succ (fun k => f (2 * k)) (N + 1),
      Finset.sum_range_succ (fun k => f (2 * k + 1)) N, mul_add 2 N 1, mul_one]
    abel

/-- A binary form in the squares of the variables is a square. -/
theorem binaryForm_eq_sq {K : Type*} [CommRing K] [Algebra (ZMod 2) K] {N : ℕ} {d : ℕ → ZMod 2}
    (h : ∀ k ≤ 2 * N, d k * k = 0) (x y : K) :
    binaryForm (2 * N) d x y = binaryForm N (fun k => d (2 * k)) x y ^ 2 := by
  have hs (m : ℕ) (F : ℕ → K) :
      (∑ k ∈ Finset.range m, F k) ^ 2 = ∑ k ∈ Finset.range m, F k ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      linear_combination (∑ k ∈ Finset.range m, F k) * F m * two_eq_zero K
  rw [binaryForm, sum_range_two_mul_succ, binaryForm, hs, Finset.sum_eq_zero
    (s := Finset.range N), add_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h₃ (r : ZMod 2) : r ^ 2 = r := by
      fin_cases r <;> rfl
    rw [smul_pow, h₃, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm (N - k), Nat.mul_sub]
  · intro k hk
    rw [Finset.mem_range] at hk
    have h₃ := h (2 * k + 1) (by omega)
    have h₄ : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_succ, Nat.cast_mul]
      exact (congrArg (· + 1) (zero_mul _)).trans (zero_add 1)
    rw [h₄, mul_one] at h₃
    rw [h₃, zero_smul]

section Solutions

variable {K : Type*} [CommRing K]

/-- The form that belongs to the square of degree nine. -/
def formT (x y : K) : K :=
  (x ^ 2 + x * y) ^ 9 + (y ^ 2) ^ 9 - ((y ^ 2 + x * y) ^ 9 + (x ^ 2) ^ 9)

/-- The form that belongs to the product of the Adams elements of degrees one and eight. -/
def formU (x y : K) : K :=
  (x ^ 2 + x * y) * (y ^ 2) ^ 8 - (y ^ 2 + x * y) * (x ^ 2) ^ 8

variable [Algebra (ZMod 2) K]

theorem formT_eq (x y : K) : formT x y = binaryForm 18
    (fun k => if k = 1 ∨ k = 8 ∨ k = 10 ∨ k = 17 then 1 else 0) x y := by
  simp only [formT, binaryForm, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linear_combination (-5 * x ^ 1 * y ^ 17 - 18 * x ^ 2 * y ^ 16 - 42 * x ^ 3 * y ^ 15
    - 63 * x ^ 4 * y ^ 14 - 63 * x ^ 5 * y ^ 13 - 42 * x ^ 6 * y ^ 12 - 18 * x ^ 7 * y ^ 11
    - 5 * x ^ 8 * y ^ 10 + 4 * x ^ 10 * y ^ 8 + 18 * x ^ 11 * y ^ 7 + 42 * x ^ 12 * y ^ 6
    + 63 * x ^ 13 * y ^ 5 + 63 * x ^ 14 * y ^ 4 + 42 * x ^ 15 * y ^ 3 + 18 * x ^ 16 * y ^ 2
    + 4 * x ^ 17 * y) * two_eq_zero K

theorem formU_eq (x y : K) : formU x y = binaryForm 18
    (fun k => if k = 1 ∨ k = 2 ∨ k = 16 ∨ k = 17 then 1 else 0) x y := by
  simp only [formU, binaryForm, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linear_combination (-x ^ 16 * y ^ 2 - x ^ 17 * y) * two_eq_zero K

theorem hexagon_formT (p q r : K) : hexagon formT p q r = 0 :=
  hexagon_eq_zero (Λ := fun a b c => a ^ 9 + b ^ 9 + c ^ 9) (B := fun a b => a ^ 9 + b ^ 9)
    (fun _ _ _ => by ring) (fun _ _ _ => by ring) p q r

theorem hexagon_formU (p q r : K) : hexagon formU p q r = 0 := by
  have h (x y : K) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := add_pow_two_pow x y 3
  refine hexagon_eq_zero (Λ := fun a b c => a * b ^ 8 + a * c ^ 8 + b * c ^ 8)
    (B := fun a b => a * b ^ 8) (fun _ _ _ => by ring) (fun x y z => ?_) p q r
  have h₁ : (x ^ 2 + x * y) ^ 8 + (y ^ 2) ^ 8 = (y ^ 2 + x * y) ^ 8 + (x ^ 2) ^ 8 := by
    rw [← h, ← h]
    ring
  linear_combination z * h₁

omit [Algebra (ZMod 2) K] in
theorem hexagon_sub (D D' : K → K → K) (p q r : K) :
    hexagon (fun x y => D x y - D' x y) p q r = hexagon D p q r - hexagon D' p q r := by
  simp only [hexagon]
  ring

theorem hexagon_smul (c : ZMod 2) (D : K → K → K) (p q r : K) :
    hexagon (fun x y => c • D x y) p q r = c • hexagon D p q r := by
  simp only [hexagon, smul_add]

theorem hexagon_sq (D : K → K → K) (p q r : K) :
    hexagon (fun x y => D x y ^ 2) p q r = hexagon D p q r ^ 2 := by
  have h (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_two_pow x y 1
  simp only [hexagon, h]

theorem binaryForm_smul (N : ℕ) (c : ZMod 2) (d : ℕ → ZMod 2) (x y : K) :
    binaryForm N (fun k => c * d k) x y = c • binaryForm N d x y := by
  simp [binaryForm, mul_smul, Finset.smul_sum]

end Solutions

/-- A hexagon of degree nine without terms of odd extreme degree vanishes. -/
theorem eq_zero_of_hexagon_nine {d : ℕ → ZMod 2} (h₁ : d 1 = 0) (h₂ : d 8 = 0)
    (h : hexagon (binaryForm 9 d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) {k : ℕ} (hk : k ≤ 9) :
    d k = 0 := by
  obtain ⟨h₃, h₄⟩ := mul_eq_zero_of_hexagon (by norm_num) h₁ h₂ h hk
  have h₅ : (k : ZMod 2) + (9 - k : ℕ) = 1 := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hk]
    rfl
  rw [← mul_one (d k), ← h₅, mul_add, h₃, h₄, add_zero]

/-- The square root of a hexagon. -/
theorem hexagon_sqrt {N : ℕ} {d : ℕ → ZMod 2} (hd : ∀ k ≤ 2 * N, d k * k = 0)
    (h : hexagon (binaryForm (2 * N) d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) :
    hexagon (binaryForm N fun k => d (2 * k)) (C X) 1 (X : (ZMod 2)[X][X]) = 0 := by
  rw [funext₂ (binaryForm_eq_sq hd), hexagon_sq] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- The solutions of degree eighteen. -/
theorem exists_eq_of_hexagon_eighteen {d : ℕ → ZMod 2} (hd : ∀ k ≤ 18, d (18 - k) = d k)
    (h : hexagon (binaryForm 18 d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) : ∃ α β : ZMod 2,
      ∀ (K : Type) [CommRing K] [Algebra (ZMod 2) K] (x y : K),
        binaryForm 18 d x y = α • formT x y + β • formU x y := by
  obtain ⟨d', e, h₂, h₃, h₄, h₅⟩ : ∃ d' : ℕ → ZMod 2, (∀ (K : Type) [CommRing K]
      [Algebra (ZMod 2) K] (x y : K), binaryForm 18 d' x y =
        binaryForm 18 d x y - (d 1 - d 2) • formT x y - d 2 • formU x y) ∧
          d' 1 = 0 ∧ d' (2 * 1) = 0 ∧ d' 17 = 0 ∧ d' (2 * 8) = 0 := by
    refine ⟨fun k => d k - (d 1 - d 2) * (if k = 1 ∨ k = 8 ∨ k = 10 ∨ k = 17 then 1 else 0) -
      d 2 * (if k = 1 ∨ k = 2 ∨ k = 16 ∨ k = 17 then 1 else 0), fun K _ _ x y => ?_, by simp,
      by simp, by simp [← hd 1], by simp [← hd 2]⟩
    rw [formT_eq, formU_eq, ← binaryForm_smul, ← binaryForm_smul, ← binaryForm_sub,
      ← binaryForm_sub]
  have h₁ : hexagon (binaryForm 18 d') (C X) 1 (X : (ZMod 2)[X][X]) = 0 := by
    rw [funext₂ (e _), hexagon_sub, hexagon_sub, hexagon_smul, hexagon_smul, hexagon_formT,
      hexagon_formU, h, smul_zero, smul_zero, sub_zero, sub_zero]
  have h₆ (k : ℕ) (hk : k ≤ 2 * 9) : d' k * k = 0 :=
    (mul_eq_zero_of_hexagon (by norm_num) h₂ h₄ h₁ hk).1
  have h₇ {k : ℕ} (hk : k ≤ 9) : d' (2 * k) = 0 :=
    eq_zero_of_hexagon_nine (d := fun k => d' (2 * k)) h₃ h₅ (hexagon_sqrt h₆ h₁) hk
  refine ⟨d 1 - d 2, d 2, fun K _ _ x y => ?_⟩
  have h₈ : binaryForm 18 d' x y = 0 := by
    refine (binaryForm_eq_sq (N := 9) h₆ x y).trans ?_
    rw [binaryForm, Finset.sum_eq_zero, zero_pow two_ne_zero]
    intro k hk
    rw [h₇ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), zero_smul]
  rw [e, sub_sub, sub_eq_zero] at h₈
  exact h₈

/-- **The solutions of degree `18 · 2 ^ i`.** -/
theorem exists_eq_of_hexagon (i : ℕ) {d : ℕ → ZMod 2}
    (hd : ∀ k ≤ 18 * 2 ^ i, d (18 * 2 ^ i - k) = d k)
    (h : hexagon (binaryForm (18 * 2 ^ i) d) (C X) 1 (X : (ZMod 2)[X][X]) = 0) : ∃ α β : ZMod 2,
      ∀ (K : Type) [CommRing K] [Algebra (ZMod 2) K] (x y : K),
        binaryForm (18 * 2 ^ i) d x y = α • formT x y ^ 2 ^ i + β • formU x y ^ 2 ^ i := by
  induction i generalizing d with
  | zero => simpa using exists_eq_of_hexagon_eighteen hd h
  | succ i ih =>
    have hN : 18 * 2 ^ (i + 1) = 2 * (18 * 2 ^ i) := by rw [pow_succ]; ring
    have hN' : 18 * 2 ^ (i + 1) = 4 * (9 * 2 ^ i) := by rw [pow_succ]; ring
    have hi : 0 < 2 ^ i := by positivity
    have h₁ : d (18 * 2 ^ (i + 1) - 1) = 0 := by
      rw [hN'] at h ⊢
      exact eq_zero_of_hexagon_four (by omega) h
    have h₂ : d 1 = 0 := by rw [← hd 1 (by omega), h₁]
    have h₃ (k : ℕ) (hk : k ≤ 18 * 2 ^ (i + 1)) : d k * k = 0 :=
      (mul_eq_zero_of_hexagon (by omega) h₂ h₁ h hk).1
    rw [hN] at h h₃ hd
    obtain ⟨α, β, h₄⟩ := ih (d := fun k => d (2 * k))
      (fun k hk => by rw [Nat.mul_sub, hd (2 * k) (by omega)]) (hexagon_sqrt h₃ h)
    refine ⟨α, β, fun K _ _ x y => ?_⟩
    have h₅ (r : ZMod 2) : r ^ 2 = r := by
      fin_cases r <;> rfl
    have h₆ (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_two_pow x y 1
    rw [hN, binaryForm_eq_sq h₃, h₄, h₆, smul_pow, smul_pow, h₅, h₅, ← pow_mul, ← pow_mul,
      ← pow_succ]

end ComplementaryLemmas.Steenrod
