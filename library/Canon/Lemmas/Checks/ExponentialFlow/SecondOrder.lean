/-
Operators of second order and exponentials.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Algebra
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Operators of second order and exponentials

An operator `D` on a commutative algebra is of second order when its failure `{x, y}` to be a
derivation is a derivation in each argument.  It acts on power series by its action on the
coefficients, and `D (exp f) = exp f (D f + ½ {f, f})` for a series `f` without constant term.

## Main definitions

* `Checks.ExponentialFlow.failure`, `Checks.ExponentialFlow.IsSecondOrder`: the bracket and the
  operators of second order.
* `Checks.ExponentialFlow.onCoeff`: the action on the coefficients of a power series.
* `Checks.ExponentialFlow.expSeries`: the exponential of a power series without constant term.

## Main results

* `Checks.ExponentialFlow.IsSecondOrder.onCoeff`: the action on power series is of second order.
* `Checks.ExponentialFlow.IsSecondOrder.onCoeff_expSeries`: the value on an exponential.
-/

open Finset PowerSeries
open scoped Nat

noncomputable section

namespace Checks.ExponentialFlow

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The failure of an operator to be a derivation. -/
def failure (D : R →ₗ[ℝ] R) (x y : R) : R :=
  D (x * y) - D x * y - x * D y

/-- An operator is **of second order**: its failure to be a derivation, which is symmetric, is a
derivation in the first argument, so in each. -/
def IsSecondOrder (D : R →ₗ[ℝ] R) : Prop :=
  ∀ x y z, failure D (x * y) z = x * failure D y z + failure D x z * y

/-- An operator on an algebra acts on the power series over it by its action on coefficients. -/
def onCoeff (D : R →ₗ[ℝ] R) : R⟦X⟧ →ₗ[ℝ] R⟦X⟧ where
  toFun f := PowerSeries.mk fun r => D (coeff r f)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- The coefficients of the image. -/
@[simp]
theorem coeff_onCoeff (D : R →ₗ[ℝ] R) (f : R⟦X⟧) (r : ℕ) :
    coeff r (onCoeff D f) = D (coeff r f) := by
  simp [onCoeff]

/-- The failure to be a derivation is additive in the first argument. -/
theorem failure_sum_left {ι : Type*} (D : R →ₗ[ℝ] R) (s : Finset ι) (x : ι → R) (y : R) :
    failure D (∑ i ∈ s, x i) y = ∑ i ∈ s, failure D (x i) y := by
  simp only [failure, Finset.sum_mul, map_sum, Finset.sum_sub_distrib]

/-- The coefficients of the failure to be a derivation on power series. -/
theorem coeff_failure (D : R →ₗ[ℝ] R) (f g : R⟦X⟧) (r : ℕ) :
    coeff r (failure (onCoeff D) f g) =
      ∑ p ∈ antidiagonal r, failure D (coeff p.1 f) (coeff p.2 g) := by
  simp only [failure, map_sub, coeff_onCoeff, coeff_mul, map_sum, Finset.sum_sub_distrib]

namespace IsSecondOrder

variable {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D)
include hD

/-- The action on the coefficients of power series is of second order. -/
theorem onCoeff : IsSecondOrder (onCoeff D) := by
  intro f g h
  ext r
  simp only [coeff_failure, map_add, coeff_mul, failure_sum_left, hD _ _ _, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) (BVTheory.sum_antidiagonal_triple r fun a b c =>
    coeff a f * failure D (coeff b g) (coeff c h)) ?_
  rw [BVTheory.sum_antidiagonal_triple r fun a b c =>
      failure D (coeff a f) (coeff c h) * coeff b g,
    BVTheory.sum_antidiagonal_triple r fun a b c =>
      failure D (coeff a f) (coeff b h) * coeff c g]
  exact Finset.sum_congr rfl fun p _ => (Finset.Nat.sum_antidiagonal_swap (n := p.2)
    (f := fun q => failure D (coeff p.1 f) (coeff q.1 h) * coeff q.2 g))

/-- An operator of second order vanishes on the unit. -/
theorem map_one : D 1 = 0 := by
  have h := hD 1 1 1
  simp only [failure, mul_one, one_mul] at h
  linear_combination h

/-- An operator of second order vanishes on constants. -/
theorem map_algebraMap (c : ℝ) : D (algebraMap ℝ R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hD.map_one, smul_zero]

/-- A constant summand does not change the failure to be a derivation. -/
theorem failure_add_algebraMap (x y : R) (c d : ℝ) :
    failure D (x + algebraMap ℝ R c) (y + algebraMap ℝ R d) = failure D x y := by
  have h (z : R) (c : ℝ) : D (z * algebraMap ℝ R c) = D z * algebraMap ℝ R c := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_comm]
  have h' : D (algebraMap ℝ R c * y) = D y * algebraMap ℝ R c := by rw [mul_comm, h]
  simp only [failure, add_mul, mul_add, map_add, h, h', hD.map_algebraMap]
  ring

/-- The failure to be a derivation on a power. -/
theorem failure_pow (x : R) (n : ℕ) :
    failure D (x ^ (n + 1)) x = (n + 1) * x ^ n * failure D x x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD, ih]
    push_cast
    ring

/-- Twice the value on a power. -/
theorem two_mul_map_pow (x : R) (n : ℕ) : 2 * D (x ^ (n + 2)) =
    2 * (n + 2) * x ^ (n + 1) * D x + (n + 2) * (n + 1) * x ^ n * failure D x x := by
  have step (k : ℕ) : D (x ^ (k + 2)) =
      D (x ^ (k + 1)) * x + x ^ (k + 1) * D x + (k + 1) * x ^ k * failure D x x := by
    rw [← hD.failure_pow, failure, ← pow_succ]
    ring
  induction n with
  | zero => linear_combination 2 * step 0 + 2 * x * congrArg D (pow_one x)
  | succ n ih =>
    have h := step (n + 1)
    push_cast at h ⊢
    linear_combination 2 * h + x * ih

/-- The value on a divided power. -/
theorem map_divided_pow (x : R) (n : ℕ) : D (((n + 2)! : ℝ)⁻¹ • x ^ (n + 2)) =
    ((n + 1)! : ℝ)⁻¹ • x ^ (n + 1) * D x + (1 / 2 : ℝ) • ((n ! : ℝ)⁻¹ • x ^ n * failure D x x) := by
  have h : (2 : ℝ) • D (x ^ (n + 2)) = (2 * (n + 2) : ℝ) • (x ^ (n + 1) * D x) +
      ((n + 2) * (n + 1) : ℝ) • (x ^ n * failure D x x) := by
    have h := hD.two_mul_map_pow x n
    simp only [Algebra.smul_def, _root_.map_mul, map_add, map_natCast, map_ofNat, _root_.map_one]
    linear_combination h
  have h₁ : ((n + 2)! : ℝ)⁻¹ * (n + 2) = ((n + 1)! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring
  have h₂ : ((n + 1)! : ℝ)⁻¹ * (n + 1) = (n ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ n]
    push_cast
    field_simp
  have h₃ : D (((n + 2)! : ℝ)⁻¹ • x ^ (n + 2)) =
      (1 / 2 * ((n + 2)! : ℝ)⁻¹) • ((2 : ℝ) • D (x ^ (n + 2))) := by
    rw [map_smul, smul_smul]
    ring_nf
  rw [h₃, h, smul_add, smul_smul, smul_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, ← h₂, ← h₁]
  congr 2 <;> ring

end IsSecondOrder

/-- The exponential sum up to a power. -/
def expSum (x : R) (N : ℕ) : R :=
  ∑ n ∈ range N, (n ! : ℝ)⁻¹ • x ^ n

/-- An operator of second order on an exponential sum. -/
theorem IsSecondOrder.map_expSum {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D) (x : R) (N : ℕ) :
    D (expSum x (N + 2)) = expSum x (N + 1) * D x + (1 / 2 : ℝ) • (expSum x N * failure D x x) := by
  rw [expSum, map_sum, Finset.sum_range_succ', Finset.sum_range_succ', expSum,
    Finset.sum_range_succ', expSum]
  simp only [hD.map_divided_pow, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.smul_sum,
    pow_zero, pow_one, hD.map_one, add_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, one_mul]
  abel

/-- The exponential of a power series without constant term. -/
def expSeries (f : R⟦X⟧) : R⟦X⟧ :=
  (PowerSeries.exp ℝ).subst f

/-- The coefficients of the exponential are those of a long enough exponential sum. -/
theorem coeff_expSeries {f : R⟦X⟧} (hf : constantCoeff f = 0) {r N : ℕ} (h : r < N) :
    coeff r (expSeries f) = coeff r (expSum f N) := by
  rw [expSeries, coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_sum_of_support_subset (s := range N) _ fun n hn => ?_]
  · simp [expSum, coeff_exp]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hN
    refine hn ?_
    have hr : coeff r (f ^ n) = 0 := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) n) r
      (by omega)
    simp [hr]

/-- The coefficients of a multiple of the exponential. -/
theorem coeff_expSeries_mul {f : R⟦X⟧} (hf : constantCoeff f = 0) (g : R⟦X⟧) {r N : ℕ} (h : r < N) :
    coeff r (expSeries f * g) = coeff r (expSum f N * g) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_expSeries hf (N := N) (by have := Finset.mem_antidiagonal.mp hp; omega)]

/-- **An operator of second order on an exponential**: `D (exp f) = exp f (D f + ½ {f, f})`. -/
theorem IsSecondOrder.onCoeff_expSeries {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : ExponentialFlow.onCoeff D (expSeries f) = expSeries f *
      (ExponentialFlow.onCoeff D f + (1 / 2 : ℝ) • failure (ExponentialFlow.onCoeff D) f f) := by
  ext r
  rw [coeff_onCoeff, coeff_expSeries hf (N := r + 1 + 2) (by omega), ← coeff_onCoeff,
    hD.onCoeff.map_expSum, mul_add, map_add, map_add,
    coeff_expSeries_mul hf _ (N := r + 1 + 1) (by omega), mul_smul_comm, coeff_smul, coeff_smul,
    coeff_expSeries_mul hf _ (N := r + 1) (by omega)]

/-- A homomorphism takes exponentials to exponentials. -/
theorem map_expSeries {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) :
    PowerSeries.map (φ : R →+* S) (expSeries f) = expSeries (PowerSeries.map (φ : R →+* S) f) := by
  have hf' : constantCoeff (PowerSeries.map (φ : R →+* S) f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      _root_.map_zero]
  ext r
  rw [coeff_map, coeff_expSeries hf r.lt_succ_self, coeff_expSeries hf' r.lt_succ_self]
  simp [expSum, ← map_pow]

end Checks.ExponentialFlow
