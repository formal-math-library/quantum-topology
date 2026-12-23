/-
Euler's two expansions of the infinite product attached to a power series.
-/
import Canon.ColoredJones.Tail.NahmSum

/-!
# Euler's expansions of `(x; q)_∞`

For a power series `x` in `q` over any commutative ring, the product `(x; q)_∞` is the sum of the
terms `(-1) ^ j * q ^ (j.choose 2) * x ^ j / (q; q)_j`, and when `x` has constant term `0` its
inverse is the sum of the terms `x ^ j / (q; q)_j`.  Both sums are compared with the product
coefficient by coefficient, through their partial sums.

## Main results

* `PowerSeries.coeff_qPochhammerInfty_eq_coeff_sum`: the expansion of the product.
* `PowerSeries.coeff_qPochhammerInfty_mul_sum`: the expansion of the inverse.
-/

open Finset

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- One factor of `(q; q)_{j + 1}` cancels against the inverse of the whole symbol. -/
theorem one_sub_X_pow_mul_invOfUnit_qPochhammerSelf (j : ℕ) :
    (1 - X ^ (j + 1)) * invOfUnit (qPochhammerSelf (X : PowerSeries R) (j + 1)) 1 =
      invOfUnit (qPochhammerSelf (X : PowerSeries R) j) 1 := by
  have inv : ∀ k, qPochhammerSelf (X : PowerSeries R) k *
      invOfUnit (qPochhammerSelf (X : PowerSeries R) k) 1 = 1 := fun k => by
    refine mul_invOfUnit _ _ ?_
    simp only [qPochhammerSelf, map_prod, map_sub, map_one, map_pow, constantCoeff_X,
      Units.val_one]
    exact prod_eq_one fun i hi => by
      rw [zero_pow (by have := mem_Icc.1 hi; omega), sub_zero]
  have h1 := inv (j + 1)
  have hs : qPochhammerSelf (X : PowerSeries R) (j + 1) =
      qPochhammerSelf X j * (1 - X ^ (j + 1)) := by
    rw [qPochhammerSelf, prod_Icc_succ_top (by omega), ← qPochhammerSelf]
  nth_rewrite 1 [hs] at h1
  linear_combination invOfUnit (qPochhammerSelf (X : PowerSeries R) j) 1 * h1 -
    (1 - X ^ (j + 1)) * invOfUnit (qPochhammerSelf (X : PowerSeries R) (j + 1)) 1 * inv j

/-- The inverse of the empty symbol is `1`. -/
theorem invOfUnit_qPochhammerSelf_zero :
    invOfUnit (qPochhammerSelf (X : PowerSeries R) 0) 1 = 1 := by
  have h := mul_invOfUnit (qPochhammerSelf (X : PowerSeries R) 0) 1 (by simp [qPochhammerSelf])
  simpa [qPochhammerSelf] using h

/-- From the degree `d + 1` on, the partial products have the coefficient of `q ^ d` of the
infinite product. -/
theorem coeff_qPochhammerInfty_eq_coeff_prod (x : PowerSeries R) {d m : ℕ} (h : d < m) :
    coeff d (qPochhammerInfty x) = coeff d (∏ i ∈ range m, (1 - x * X ^ i)) := by
  rw [qPochhammerInfty, coeff_mk]
  induction m, Nat.succ_le_of_lt h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prod_range_succ _ m, mul_sub, mul_one, map_sub, ← mul_assoc, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih (by omega)]

/-- If a function of `x` satisfies `G x ≡ (1 - x) * G (x * q)` modulo `q ^ N`, then it is
congruent to the partial product times its shift by any number of steps. -/
theorem X_pow_dvd_sub_prod_mul (G : PowerSeries R → PowerSeries R) (N : ℕ)
    (hG : ∀ y, (X : PowerSeries R) ^ N ∣ G y - (1 - y) * G (y * X)) (x : PowerSeries R) :
    ∀ m : ℕ, (X : PowerSeries R) ^ N ∣
      G x - (∏ i ∈ range m, (1 - x * X ^ i)) * G (x * X ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (hG (x * X ^ m)).mul_left (∏ i ∈ range m, (1 - x * X ^ i))
    convert ih.add h using 1
    rw [prod_range_succ, pow_succ, mul_assoc x]
    ring

/-- A sum whose terms after the first carry a power of `x * q ^ N` is its first term modulo
`q ^ N`. -/
theorem X_pow_dvd_sum_sub (x : PowerSeries R) (N M : ℕ) (u : ℕ → PowerSeries R) :
    (X : PowerSeries R) ^ N ∣ ∑ j ∈ range (M + 1), u j * (x * X ^ N) ^ j - u 0 := by
  rw [sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  exact dvd_sum fun j _ =>
    Dvd.dvd.mul_left ((dvd_mul_left _ x).trans (dvd_pow_self _ j.succ_ne_zero)) _

/-- Euler's expansion of the product: modulo `q ^ N` it is the sum of the terms
`(-1) ^ j * q ^ (j.choose 2) * x ^ j / (q; q)_j` over `j ≤ N`. -/
theorem coeff_qPochhammerInfty_eq_coeff_sum (x : PowerSeries R) {d N : ℕ} (h : d < N) :
    coeff d (qPochhammerInfty x) = coeff d (∑ j ∈ range (N + 1),
      (-1) ^ j * X ^ j.choose 2 * x ^ j *
        invOfUnit (qPochhammerSelf (X : PowerSeries R) j) 1) := by
  set e : ℕ → PowerSeries R := fun j => invOfUnit (qPochhammerSelf X j) 1 with he
  set u : ℕ → PowerSeries R := fun j => (-1) ^ j * X ^ j.choose 2 * e j with hu
  set S : PowerSeries R → ℕ → PowerSeries R := fun y M => ∑ j ∈ range (M + 1), u j * y ^ j
    with hS
  have step : ∀ y M, S y M - (1 - y) * S (y * X) M = y * (u M * (y * X) ^ M) := by
    intro y M
    induction M with
    | zero =>
      simp only [hS, hu, Nat.zero_add, range_one, sum_singleton, pow_zero]
      ring
    | succ M ih =>
      simp only [hS] at ih ⊢
      rw [sum_range_succ (fun j => u j * y ^ j), sum_range_succ (fun j => u j * (y * X) ^ j)]
      have hrec : u (M + 1) * (1 - X ^ (M + 1)) = -(u M * X ^ M) := by
        simp only [hu]
        rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_succ (-1 : PowerSeries R), pow_add]
        linear_combination (-1) * ((-1) ^ M * X ^ M * X ^ M.choose 2) *
          (one_sub_X_pow_mul_invOfUnit_qPochhammerSelf (R := R) M)
      linear_combination ih + y ^ (M + 1) * hrec
  have hdiv : ∀ y, (X : PowerSeries R) ^ N ∣ S y N - (1 - y) * S (y * X) N := fun y => by
    rw [step, mul_pow, ← mul_assoc, ← mul_assoc]
    exact dvd_mul_left _ _
  have h1 := X_pow_dvd_sub_prod_mul (fun y => S y N) N hdiv x N
  have h2 : (X : PowerSeries R) ^ N ∣ S (x * X ^ N) N - 1 := by
    have := X_pow_dvd_sum_sub x N N u
    simpa [hS, hu, he, invOfUnit_qPochhammerSelf_zero] using this
  have h3 : (X : PowerSeries R) ^ N ∣ S x N - ∏ i ∈ range N, (1 - x * X ^ i) := by
    convert h1.add (h2.mul_left (∏ i ∈ range N, (1 - x * X ^ i))) using 1
    ring
  rw [coeff_qPochhammerInfty_eq_coeff_prod x h]
  have h4 := (X_pow_dvd_iff.1 h3) d h
  rw [map_sub, sub_eq_zero] at h4
  rw [← h4]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  simp only [hu, he]
  ring

/-- Euler's expansion of the inverse: if `x` has constant term `0`, then modulo `q ^ N` the
product times the sum of the terms `x ^ j / (q; q)_j` over `j ≤ N` is `1`. -/
theorem coeff_qPochhammerInfty_mul_sum {x : PowerSeries R} (hx : constantCoeff x = 0) {d N : ℕ}
    (h : d < N) :
    coeff d (qPochhammerInfty x * ∑ j ∈ range (N + 1),
        x ^ j * invOfUnit (qPochhammerSelf (X : PowerSeries R) j) 1) =
      if d = 0 then 1 else 0 := by
  set e : ℕ → PowerSeries R := fun j => invOfUnit (qPochhammerSelf X j) 1 with he
  set S : PowerSeries R → ℕ → PowerSeries R := fun y M => ∑ j ∈ range (M + 1), e j * y ^ j
    with hS
  have step : ∀ y M, (1 - y) * S y M - S (y * X) M = -(y * (e M * y ^ M)) := by
    intro y M
    induction M with
    | zero =>
      simp only [hS, Nat.zero_add, range_one, sum_singleton, pow_zero]
      ring
    | succ M ih =>
      simp only [hS] at ih ⊢
      rw [sum_range_succ (fun j => e j * y ^ j), sum_range_succ (fun j => e j * (y * X) ^ j)]
      simp only [he] at ih ⊢
      linear_combination ih + y ^ (M + 1) * one_sub_X_pow_mul_invOfUnit_qPochhammerSelf (R := R) M
  have hX : (X : PowerSeries R) ∣ x := X_dvd_iff.2 hx
  have h1 : ∀ m, (X : PowerSeries R) ^ N ∣
      (∏ i ∈ range m, (1 - x * X ^ i)) * S x N - S (x * X ^ m) N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hy : (X : PowerSeries R) ^ N ∣
          (1 - x * X ^ m) * S (x * X ^ m) N - S (x * X ^ m * X) N := by
        rw [step, dvd_neg]
        exact ((pow_dvd_pow_of_dvd (hX.mul_right _) N).mul_left _).mul_left _
      convert (ih.mul_left (1 - x * X ^ m)).add hy using 1
      rw [prod_range_succ, pow_succ, mul_assoc x]
      ring
  have h2 : (X : PowerSeries R) ^ N ∣ S (x * X ^ N) N - 1 := by
    have := X_pow_dvd_sum_sub x N N e
    simpa [hS, he, invOfUnit_qPochhammerSelf_zero] using this
  have h3 : (X : PowerSeries R) ^ N ∣ qPochhammerInfty x * S x N - 1 := by
    have h4 : (X : PowerSeries R) ^ N ∣ qPochhammerInfty x - ∏ i ∈ range N, (1 - x * X ^ i) :=
      X_pow_dvd_iff.2 fun k hk => by
        rw [map_sub, coeff_qPochhammerInfty_eq_coeff_prod x hk, sub_self]
    convert ((h4.mul_right (S x N)).add (h1 N)).add h2 using 1
    ring
  have h5 := (X_pow_dvd_iff.1 h3) d h
  rw [map_sub, sub_eq_zero, coeff_one] at h5
  rw [← h5]
  refine congrArg _ (congrArg _ (sum_congr rfl fun j _ => ?_))
  simp only [he]
  ring

end PowerSeries
