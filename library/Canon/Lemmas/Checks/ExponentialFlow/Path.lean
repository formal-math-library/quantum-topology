/-
Exponentials along polynomial paths.
-/
import Canon.Lemmas.Checks.ExponentialFlow.SecondOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exponentials along polynomial paths

Let `D` be an operator of second order on a commutative real algebra.  When a power series without
constant term, whose coefficients are polynomials in the time, satisfies `f' = D f + ½ {f, f}`, then
its exponential satisfies the linear equation with the operator `D`, and so `exp D` takes the
exponential of the value at time zero to that of the value at time one.

## Main results

* `Checks.ExponentialFlow.eventually_sum_eq`: the linear equation.
* `Checks.ExponentialFlow.eventually_sum_coeff_expSeries_eq`: the exponentials.
-/

open Finset PowerSeries Filter
open scoped Nat

noncomputable section

namespace Checks.ExponentialFlow

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The value of a polynomial at a real number. -/
def valueAt (t : ℝ) : Polynomial R →ₐ[ℝ] R :=
  (Polynomial.aeval (algebraMap ℝ R t) : Polynomial R →ₐ[R] R).restrictScalars ℝ

/-- The value as a sum over a long enough range. -/
theorem valueAt_eq_sum {p : Polynomial R} {N : ℕ} (h : p.natDegree < N) (t : ℝ) :
    valueAt t p = ∑ k ∈ range N, t ^ k • p.coeff k := by
  have h₁ : valueAt t p = p.eval (algebraMap ℝ R t) := by simp [valueAt]
  rw [h₁, Polynomial.eval_eq_sum_range' h]
  exact Finset.sum_congr rfl fun k _ => by rw [← map_pow, Algebra.smul_def, mul_comm]

/-- The value of a constant polynomial. -/
theorem valueAt_C (x : R) (t : ℝ) : valueAt t (Polynomial.C x) = x := by
  simp [valueAt]

/-- The value of a real polynomial. -/
theorem valueAt_map_algebraMap (q : Polynomial ℝ) (t : ℝ) :
    valueAt t (q.map (algebraMap ℝ R)) = algebraMap ℝ R (q.eval t) := by
  simp [valueAt, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- A linear map on the coefficients of a polynomial. -/
def mapCoeff {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₗ[ℝ] S) (p : Polynomial R) :
    Polynomial S :=
  ∑ k ∈ range (p.natDegree + 1), Polynomial.monomial k (φ (p.coeff k))

/-- Its coefficients. -/
theorem coeff_mapCoeff {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₗ[ℝ] S) (p : Polynomial R)
    (k : ℕ) : (mapCoeff φ p).coeff k = φ (p.coeff k) := by
  rw [mapCoeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left_iff]
  intro h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- Its values. -/
theorem valueAt_mapCoeff {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₗ[ℝ] S) (p : Polynomial R)
    (t : ℝ) : valueAt t (mapCoeff φ p) = φ (valueAt t p) := by
  rw [valueAt_eq_sum (N := max (mapCoeff φ p).natDegree p.natDegree + 1) (by omega),
    valueAt_eq_sum (N := max (mapCoeff φ p).natDegree p.natDegree + 1) (by omega), map_sum]
  simp only [map_smul, coeff_mapCoeff]

/-- Coefficients of a combination of powers that vanishes for all real numbers are zero. -/
theorem eq_zero_of_sum_pow_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} {a : ℕ → V}
    (h : ∀ t : ℝ, ∑ k ∈ range N, t ^ k • a k = 0) {k : ℕ} (hk : k < N) : a k = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  have hq : ∑ k ∈ range N, Polynomial.monomial k (φ (a k)) = 0 := Polynomial.funext fun t => by
    have := congrArg φ (h t)
    simpa [Polynomial.eval_finsetSum, mul_comm] using this
  have := congrArg (Polynomial.coeff · k) hq
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk] using this

/-- **The exponential of an operator along a polynomial path**: when the derivative of a polynomial
is its image under `D`, the value at one is the exponential of `D` on the value at zero, with only
finitely many terms. -/
theorem eventually_sum_eq (D : R →ₗ[ℝ] R) {p : Polynomial R}
    (h : ∀ t : ℝ, valueAt t p.derivative = D (valueAt t p)) :
    ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (D ^ k) (valueAt 0 p) = valueAt 1 p := by
  have step (k : ℕ) : D (p.coeff k) = ((k : ℝ) + 1) • p.coeff (k + 1) := by
    refine (sub_eq_zero.mp (eq_zero_of_sum_pow_smul (N := max p.natDegree k + 1)
      (a := fun k => ((k : ℝ) + 1) • p.coeff (k + 1) - D (p.coeff k)) (fun t => ?_)
      (Nat.lt_succ_of_le (le_max_right _ _)))).symm
    have h₁ := h t
    rw [valueAt_eq_sum (N := max p.natDegree k + 1) ((Polynomial.natDegree_derivative_le p).trans_lt
      (by omega)), valueAt_eq_sum (N := max p.natDegree k + 1) (by omega), map_sum] at h₁
    simp only [map_smul] at h₁
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa [Polynomial.coeff_derivative, Algebra.smul_def, mul_comm] using h₁
  have hpow (k : ℕ) : (D ^ k) (p.coeff 0) = (k ! : ℝ) • p.coeff k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, step, smul_smul, Nat.factorial_succ]
      push_cast
      rw [mul_comm]
  filter_upwards [eventually_gt_atTop p.natDegree] with N hN
  have h₀ : valueAt 0 p = p.coeff 0 := by
    rw [valueAt_eq_sum (Nat.lt_succ_self _), Finset.sum_range_succ']
    simp
  rw [h₀, valueAt_eq_sum hN]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, one_pow, one_smul]

/-- The derivative in the time. -/
def timeDerivative : Polynomial R →ₗ[ℝ] Polynomial R :=
  (Polynomial.derivative (R := R)).restrictScalars ℝ

/-- The derivative in the time is a derivation. -/
theorem failure_timeDerivative (p q : Polynomial R) : failure timeDerivative p q = 0 := by
  simp [failure, timeDerivative, Polynomial.derivative_mul]

/-- The derivative of a linear function of the value. -/
theorem hasDerivAt_valueAt (φ : R →ₗ[ℝ] ℝ) (p : Polynomial R) (t : ℝ) :
    HasDerivAt (fun s => φ (valueAt s p)) (φ (valueAt t (timeDerivative p))) t := by
  have h (q : Polynomial R) (s : ℝ) : φ (valueAt s q) = (mapCoeff φ q).eval s := by
    rw [← valueAt_mapCoeff]
    simp [valueAt]
  have hd : mapCoeff φ (timeDerivative p) = (mapCoeff φ p).derivative := by
    ext k
    have e : p.coeff (k + 1) * ((k : R) + 1) = ((k : ℝ) + 1) • p.coeff (k + 1) := by
      simp [Algebra.smul_def, mul_comm]
    rw [coeff_mapCoeff, Polynomial.coeff_derivative, coeff_mapCoeff, timeDerivative,
      LinearMap.restrictScalars_apply, Polynomial.coeff_derivative, e, map_smul, smul_eq_mul,
      mul_comm]
  simp only [h, hd]
  exact (mapCoeff φ p).hasDerivAt t

/-- The value at a real number of a power series with polynomials in the time as coefficients. -/
def seriesAt (t : ℝ) : (Polynomial R)⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (valueAt t : Polynomial R →ₐ[ℝ] R).toRingHom

/-- Its coefficients. -/
theorem coeff_seriesAt (t : ℝ) (F : (Polynomial R)⟦X⟧) (r : ℕ) :
    coeff r (seriesAt t F) = valueAt t (coeff r F) :=
  coeff_map _ _ _

/-- The velocity of a second order flow is a polynomial in the time. -/
theorem exists_valueAt_eq (D : R →ₗ[ℝ] R) (F : (Polynomial R)⟦X⟧) (r : ℕ) :
    ∃ q : Polynomial R, ∀ t : ℝ, valueAt t q = coeff r (onCoeff D (seriesAt t F) +
      (1 / 2 : ℝ) • failure (onCoeff D) (seriesAt t F) (seriesAt t F)) := by
  refine ⟨mapCoeff D (coeff r F) + (1 / 2 : ℝ) • ∑ c ∈ antidiagonal r,
    (mapCoeff D (coeff c.1 F * coeff c.2 F) - mapCoeff D (coeff c.1 F) * coeff c.2 F -
      coeff c.1 F * mapCoeff D (coeff c.2 F)), fun t => ?_⟩
  simp only [map_add, coeff_smul, coeff_failure, coeff_onCoeff, coeff_seriesAt]
  simp only [map_smul, map_sum, map_sub, map_mul, valueAt_mapCoeff, failure]

/-- **Exponentials of second order flows**: when a power series without constant term, with
polynomials in the time as coefficients, solves `f' = D f + ½ {f, f}`, the exponential of `D` takes
each coefficient of the exponential of the value at zero to that of the value at one. -/
theorem eventually_sum_coeff_expSeries_eq {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D)
    {F : (Polynomial R)⟦X⟧} (hF : constantCoeff F = 0)
    (h : ∀ t : ℝ, seriesAt t (onCoeff timeDerivative F) =
      onCoeff D (seriesAt t F) + (1 / 2 : ℝ) • failure (onCoeff D) (seriesAt t F) (seriesAt t F))
    (r : ℕ) : ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ •
      (D ^ k) (coeff r (expSeries (seriesAt 0 F))) = coeff r (expSeries (seriesAt 1 F)) := by
  have hF' (t : ℝ) : constantCoeff (seriesAt t F) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesAt, coeff_zero_eq_constantCoeff_apply, hF,
      map_zero]
  have hexp (t : ℝ) : expSeries (seriesAt t F) = seriesAt t (expSeries F) :=
    (map_expSeries (valueAt t) hF).symm
  have hder : onCoeff timeDerivative (expSeries F) = expSeries F * onCoeff timeDerivative F := by
    have h₂ : IsSecondOrder (timeDerivative (R := R)) := fun x y z => by
      simp [failure_timeDerivative]
    have h₃ : failure (onCoeff (timeDerivative (R := R))) F F = 0 := by
      ext r
      simp [coeff_failure, failure_timeDerivative]
    rw [h₂.onCoeff_expSeries hF, h₃, smul_zero, add_zero]
  have key := eventually_sum_eq D (p := coeff r (expSeries F)) fun t => ?_
  · simpa only [hexp, coeff_seriesAt] using key
  · have h₄ := congrArg (fun G => coeff r (seriesAt t G)) hder
    simp only [map_mul, ← hexp, h t, ← hD.onCoeff_expSeries (hF' t)] at h₄
    rw [coeff_seriesAt, coeff_onCoeff, coeff_onCoeff, hexp, coeff_seriesAt] at h₄
    exact h₄

end Checks.ExponentialFlow
