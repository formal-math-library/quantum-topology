/-
The two-variable identity behind the strange identity of the Kontsevich series, and the finite
sums `∑ (ξ; ξ)_n` at a root of unity.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The Kontsevich series at a root of unity

For an element `q` of a commutative ring put `(x)_n = (1 - x) (1 - q x) ⋯ (1 - q^(n-1) x)`.
Zagier's identity `∑ (x)_(n+1) xⁿ = ∑ χ(n) x^((n-1)/2) q^((n²-1)/24)`, with `χ` the character
modulo `12`, is proved as an identity of formal power series in `x`.  At a root of unity `ξ` of
order `m` both sides are rational, and two derivatives at `x = 1` express `∑_{n<m} (ξ; ξ)_n` as a
finite sum of `χ(n) n² ξ^((n²-1)/24)`, that is as a value `L(-1)`.

* `EichlerIntegral.tailSeries_eq_thetaSeries`: the identity;
* `EichlerIntegral.sum_thetaCoeff_mul`: its consequences at a root of unity.
-/

open PowerSeries Finset

namespace EichlerIntegral

variable {R : Type*} [CommRing R] (q : R)

/-- The sign of the character modulo `12` at a natural number: `1` at `±1`, `-1` at `±5`. -/
def sign12 (n : ℕ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

/-- The sign changes under a shift by `6` at odd numbers. -/
theorem sign12_add_six (j : ℕ) : sign12 (2 * (j + 3) + 1) = -sign12 (2 * j + 1) := by
  simp only [sign12]
  split_ifs <;> omega

/-- The coefficient `χ(2j+1) q^(j(j+1)/6)` of the theta side. -/
def thetaCoeff (j : ℕ) : R := (sign12 (2 * j + 1) : R) * q ^ (j * (j + 1) / 6)

/-- The recursion of the coefficients of the theta side. -/
theorem thetaCoeff_add_three (j : ℕ) :
    thetaCoeff q (j + 3) = -(q ^ (j + 2) * thetaCoeff q j) := by
  have h : (j + 3) * (j + 3 + 1) / 6 = j * (j + 1) / 6 + (j + 2) := by
    rw [← Nat.add_mul_div_left _ _ (by norm_num : 0 < 6)]
    congr 1
    ring
  rw [thetaCoeff, thetaCoeff, sign12_add_six, h, pow_add]
  push_cast
  ring

/-- The product `(1 - x) (1 - q x) ⋯ (1 - q^(n-1) x)`. -/
noncomputable def qProd (n : ℕ) : R⟦X⟧ := ∏ i ∈ range n, (1 - C (q ^ i) * X)

/-- The first factor split off. -/
theorem qProd_succ' (n : ℕ) : qProd q (n + 1) = (1 - X) * rescale q (qProd q n) := by
  rw [qProd, qProd, prod_range_succ', map_prod, mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun i _ => ?_
    have hc : ∀ a : R, rescale q (C a) = C a := fun a => by
      ext k
      rw [coeff_rescale, coeff_C]
      split_ifs with h <;> simp [h]
    rw [map_sub, map_one, map_mul, rescale_X, hc, ← mul_assoc, ← map_mul, ← pow_succ]

/-- The partial sums `∑_{n<N} (x)_(n+1) xⁿ`. -/
noncomputable def tailSum (N : ℕ) : R⟦X⟧ := ∑ n ∈ range N, qProd q (n + 1) * X ^ n

/-- The functional equation of the partial sums. -/
theorem tailSum_add_two (M : ℕ) :
    tailSum q (M + 2) = 1 + X * tailSum q (M + 1) -
      X * (1 + C q * X * (1 - X) * (1 + C q * X * rescale q (tailSum q M))) := by
  have hA : ∀ N, ∑ n ∈ range (N + 1), qProd q n * X ^ n = 1 + X * tailSum q N := by
    intro N
    rw [sum_range_succ', tailSum, mul_sum, show qProd q 0 = 1 by simp [qProd]]
    rw [add_comm, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun n _ => by rw [pow_succ]; ring
  have hT : ∀ N, ∑ n ∈ range (N + 1), qProd q n * (C q * X) ^ n =
      1 + C q * X * (1 - X) * rescale q (∑ n ∈ range N, qProd q n * X ^ n) := by
    intro N
    rw [sum_range_succ', map_sum, mul_sum, show qProd q 0 = 1 by simp [qProd],
      add_comm, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun n _ => by
      rw [qProd_succ', map_mul, map_pow, rescale_X, pow_succ]; ring
  have hS : ∀ N, tailSum q N =
      ∑ n ∈ range N, qProd q n * X ^ n - X * ∑ n ∈ range N, qProd q n * (C q * X) ^ n := by
    intro N
    rw [tailSum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [qProd, qProd, prod_range_succ, mul_pow, map_pow]
    ring
  rw [hS (M + 2), hA, hT, hA, map_add, map_one, map_mul, rescale_X]

/-- The sum `∑ (x)_(n+1) xⁿ` as a power series. -/
noncomputable def tailSeries : R⟦X⟧ := mk fun j => coeff j (tailSum q (j + 1))

/-- The coefficients of the partial sums are stable. -/
theorem coeff_tailSum {j N : ℕ} (h : j < N) :
    coeff j (tailSum q N) = coeff j (tailSeries q) := by
  rw [tailSeries, coeff_mk, tailSum, tailSum, ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h),
    map_add, add_eq_left, map_sum]
  refine sum_eq_zero fun n hn => ?_
  rw [coeff_mul_X_pow', if_neg (by have := (mem_Ico.1 hn).1; omega)]

/-- The coefficient of degree `j` of a product depends on the coefficients up to `j`. -/
theorem coeff_mul_congr {A f g : R⟦X⟧} {j : ℕ} (h : ∀ i ≤ j, coeff i f = coeff i g) :
    coeff j (A * f) = coeff j (A * g) := by
  rw [coeff_mul, coeff_mul]
  exact sum_congr rfl fun p hp => by rw [h p.2 (by have := mem_antidiagonal.1 hp; omega)]

/-- The functional equation of the sum. -/
theorem tailSeries_eq :
    tailSeries q = 1 - C q * X ^ 2 - C (q ^ 2) * X ^ 3 * rescale q (tailSeries q) := by
  have hu : IsUnit (1 - X : R⟦X⟧) := isUnit_iff_constantCoeff.2 (by simp)
  refine hu.mul_left_cancel ?_
  ext j
  have h := congrArg (coeff j) (tailSum_add_two q (j + 1))
  have e1 : ∀ (A : R⟦X⟧) (N : ℕ), j < N →
      coeff j (A * tailSum q N) = coeff j (A * tailSeries q) :=
    fun A N hN => coeff_mul_congr fun i hi => coeff_tailSum q (by omega)
  have e2 : ∀ (A : R⟦X⟧),
      coeff j (A * rescale q (tailSum q (j + 1))) = coeff j (A * rescale q (tailSeries q)) :=
    fun A => coeff_mul_congr fun i hi => by
      rw [coeff_rescale, coeff_rescale, coeff_tailSum q (by omega)]
  have h0 : tailSum q (j + 1 + 2) = 1 * tailSum q (j + 1 + 2) := (one_mul _).symm
  rw [h0] at h
  simp only [mul_add, mul_one, map_add, map_sub, ← mul_assoc] at h
  rw [e1 _ _ (by omega), e1 _ _ (by omega), e2, one_mul] at h
  simp only [sub_mul, one_mul, mul_sub, mul_one, map_sub, ← mul_assoc]
  simp only [sub_mul, mul_sub, mul_one, map_sub] at h
  rw [h]
  have hc : ∀ f g : R⟦X⟧, f = g → coeff j f = coeff j g := fun f g e => congrArg _ e
  rw [hc (X * C q * X) (C q * X ^ 2) (by ring), hc (X * C q * X * X) (X * C q * X ^ 2) (by ring),
    hc (X * C q * X * C q * X * rescale q (tailSeries q))
      (C (q ^ 2) * X ^ 3 * rescale q (tailSeries q)) (by rw [map_pow]; ring),
    hc (X * C q * X * X * C q * X * rescale q (tailSeries q))
      (X * C (q ^ 2) * X ^ 3 * rescale q (tailSeries q)) (by rw [map_pow]; ring)]
  ring

/-- **Zagier's identity**: the coefficient of `xʲ` of `∑ (x)_(n+1) xⁿ` is `χ(2j+1) q^(j(j+1)/6)`. -/
theorem tailSeries_eq_thetaSeries (j : ℕ) : coeff j (tailSeries q) = thetaCoeff q j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [tailSeries_eq, map_sub, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow,
      coeff_X_pow_mul', coeff_one]
    match j with
    | 0 => simp [thetaCoeff, sign12]
    | 1 => simp [thetaCoeff, sign12]
    | 2 => simp [thetaCoeff, sign12]
    | j + 3 =>
      rw [coeff_rescale, Nat.add_sub_cancel, ih j (by omega), thetaCoeff_add_three]
      simp
      ring

section RootOfUnity

variable {ξ : ℂ} {m : ℕ}

/-- Over a full period the product is `1 - xᵐ`. -/
theorem qProd_period (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) :
    qProd ξ m = 1 - (X : ℂ⟦X⟧) ^ m := by
  have hC : IsPrimitiveRoot (C ξ : ℂ⟦X⟧) m := hξ.map_of_injective PowerSeries.C_injective
  have := congrArg (Polynomial.eval (1 : ℂ⟦X⟧))
    (X_pow_sub_C_eq_prod hC hm (α := (X : ℂ⟦X⟧)) (a := X ^ m) rfl)
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
    Polynomial.eval_prod] at this
  rw [this, qProd]
  refine prod_congr rfl fun i _ => ?_
  simp [map_pow]

/-- The sum at a root of unity satisfies `S = P + (1 - xᵐ) xᵐ S`. -/
theorem tailSeries_period (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) :
    tailSeries ξ = tailSum ξ m + (1 - X ^ m) * X ^ m * tailSeries ξ := by
  have hp : ∀ n, qProd ξ (m + n) = (1 - (X : ℂ⟦X⟧) ^ m) * qProd ξ n := by
    intro n
    rw [← qProd_period hξ hm, qProd, qProd, qProd, prod_range_add]
    congr 1
    exact prod_congr rfl fun i _ => by rw [pow_add, hξ.pow_eq_one, one_mul]
  have hN : ∀ N, tailSum ξ (m + N) = tailSum ξ m + (1 - X ^ m) * X ^ m * tailSum ξ N := by
    intro N
    rw [tailSum, tailSum, tailSum, sum_range_add, mul_sum]
    congr 1
    exact sum_congr rfl fun n _ => by rw [show m + n + 1 = m + (n + 1) by ring, hp, pow_add]; ring
  ext j
  rw [← coeff_tailSum ξ (show j < m + (j + 1) by omega), hN, map_add, map_add]
  congr 1
  exact coeff_mul_congr fun i hi => coeff_tailSum ξ (by omega)

/-- The coefficients of the theta side are periodic with period `12 m`. -/
theorem thetaCoeff_periodic (hξ : IsPrimitiveRoot ξ m) :
    Function.Periodic (thetaCoeff ξ) (12 * m) := by
  intro j
  have h1 : sign12 (2 * (j + 12 * m) + 1) = sign12 (2 * j + 1) := by
    rw [sign12, sign12, show 2 * (j + 12 * m) + 1 = 2 * j + 1 + 12 * (2 * m) by ring,
      Nat.add_mul_mod_self_left]
  have h2 : (j + 12 * m) * (j + 12 * m + 1) / 6 = j * (j + 1) / 6 + m * (4 * j + 24 * m + 2) := by
    rw [← Nat.add_mul_div_left _ _ (by norm_num : 0 < 6)]
    congr 1
    ring
  rw [thetaCoeff, thetaCoeff, h1, h2, pow_add, pow_mul, hξ.pow_eq_one, one_pow, mul_one]

/-- **The values at `x = 1`.**  Over a period the coefficients of the theta side have sum `0` and
first moment `0`, and their second moment is `24 m ∑_{n<m} (ξ; ξ)_n`. -/
theorem sum_thetaCoeff_mul (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) :
    (∑ j ∈ range (12 * m), thetaCoeff ξ j = 0) ∧
      (∑ j ∈ range (12 * m), (j : ℂ) * thetaCoeff ξ j = 0) ∧
      (∑ j ∈ range (12 * m), (j : ℂ) ^ 2 * thetaCoeff ξ j) =
        24 * m * ∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)) := by
  set L := 12 * m with hL
  let P : Polynomial ℂ := ∑ n ∈ range m,
    (∏ i ∈ range (n + 1), (1 - Polynomial.C (ξ ^ i) * Polynomial.X)) * Polynomial.X ^ n
  let Q : Polynomial ℂ := ∑ j ∈ range L, Polynomial.C (thetaCoeff ξ j) * Polynomial.X ^ j
  have hP : tailSum ξ m = (P : ℂ⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [P, tailSum, qProd, map_sum, map_mul, map_prod, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hQ : (1 - X ^ L) * tailSeries ξ = (Q : ℂ⟦X⟧) := by
    ext j
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, sub_mul, one_mul, map_sub,
      coeff_X_pow_mul', tailSeries_eq_thetaSeries]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
    rcases lt_or_ge j L with hj | hj
    · rw [if_neg (by omega), if_pos hj, sub_zero]
    · rw [if_pos hj, if_neg (by omega), tailSeries_eq_thetaSeries]
      have := thetaCoeff_periodic hξ (j - L)
      rw [← hL, Nat.sub_add_cancel hj] at this
      rw [this, sub_self]
  have key : (1 - Polynomial.X ^ L) * P =
      (1 - Polynomial.X ^ m + Polynomial.X ^ (2 * m)) * Q := by
    refine Polynomial.coe_injective ℂ ?_
    push_cast
    rw [← hP, ← hQ]
    have := tailSeries_period hξ hm
    rw [pow_mul']
    linear_combination (1 - (X : ℂ⟦X⟧) ^ L) * this.symm
  have hL0 : 1 ≤ L := by omega
  have hP1 : P.eval 1 = 0 := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod, prod_range_succ']
  have hP' : P.derivative.eval 1 = -∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)) := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod,
      prod_range_succ', Polynomial.derivative_mul]
  have h0 := congrArg (Polynomial.eval 1) key
  have h1 := congrArg (fun f => f.derivative.eval 1) key
  have h2 := congrArg (fun f => f.derivative.derivative.eval 1) key
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
    Polynomial.eval_C, Polynomial.eval_neg, Polynomial.derivative_C, one_pow, sub_self,
    zero_mul, one_mul, zero_sub, mul_one, mul_zero, add_zero, zero_add, hP1] at h0 h1 h2
  have hb0 : Q.eval 1 = ∑ j ∈ range L, thetaCoeff ξ j := by
    simp [Q, Polynomial.eval_finsetSum]
  have hb1 : Q.derivative.eval 1 = ∑ j ∈ range L, (j : ℂ) * thetaCoeff ξ j := by
    simp only [Q, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hb2 : Q.derivative.derivative.eval 1 =
      ∑ j ∈ range L, ((j : ℂ) ^ 2 - j) * thetaCoeff ξ j := by
    simp only [Q, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rcases j with _ | j
    · push_cast; ring
    · rw [Nat.add_sub_cancel]; push_cast; ring
  have q0 : Q.eval 1 = 0 := by linear_combination -h0
  have q1 : Q.derivative.eval 1 = 0 := by
    rw [q0] at h1
    linear_combination -h1
  refine ⟨hb0 ▸ q0, hb1 ▸ q1, ?_⟩
  rw [q0, q1] at h2
  have : (∑ j ∈ range L, (j : ℂ) ^ 2 * thetaCoeff ξ j) = Q.derivative.derivative.eval 1 := by
    simp only [hb2, sub_mul, sum_sub_distrib, ← hb1, q1, sub_zero]
  rw [this]
  have hLc : (L : ℂ) = 12 * m := by simp [hL]
  linear_combination -h2 + (-2 * (L : ℂ)) * hP' +
    (2 * ∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1))) * hLc

end RootOfUnity

end EichlerIntegral
