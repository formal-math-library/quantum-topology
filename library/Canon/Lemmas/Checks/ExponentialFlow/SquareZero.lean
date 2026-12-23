/-
Operators of second order on a module and exponentials with a part of square zero.
-/
import Canon.Lemmas.Checks.ExponentialFlow.SecondOrder
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Operators of second order on a module

Let `D` be an operator of second order on a commutative algebra and `D'` an operator on a module
over it such that `{x, v} = D' (x v) - (D x) v - x D' v` is a derivation in `x` and compatible with
the bracket of `D` in `v`.  Then the two operators together are of second order on the algebra
extended by the module, whose elements have products zero.  The exponential of `f + g` with
`g² = 0` is `exp f + exp f g`.

## Main results

* `Checks.ExponentialFlow.isSecondOrder_extended`: the operator on the extended algebra.
* `Checks.ExponentialFlow.expSeries_add_of_mul_self`: the exponential with a part of square zero.
-/

open Finset PowerSeries
open scoped Nat

noncomputable section

namespace Checks.ExponentialFlow

section Module

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module ℝ V]

/-- The operator on the algebra extended by a module with products zero. -/
def extended (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) : TrivSqZeroExt R V →ₗ[ℝ] TrivSqZeroExt R V where
  toFun x := TrivSqZeroExt.inl (D x.fst) + TrivSqZeroExt.inr (D' x.snd)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- The part in the algebra of the image. -/
@[simp]
theorem fst_extended (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (x : TrivSqZeroExt R V) :
    (extended D D' x).fst = D x.fst := by
  simp [extended]

/-- The part in the module of the image. -/
@[simp]
theorem snd_extended (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (x : TrivSqZeroExt R V) :
    (extended D D' x).snd = D' x.snd := by
  simp [extended]

/-- The part in the algebra of an image under a power. -/
theorem fst_extended_pow (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (k : ℕ) (x : TrivSqZeroExt R V) :
    ((extended D D' ^ k) x).fst = (D ^ k) x.fst := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, fst_extended, ih, pow_succ',
      Module.End.mul_apply]

/-- The part in the module of an image under a power. -/
theorem snd_extended_pow (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (k : ℕ) (x : TrivSqZeroExt R V) :
    ((extended D D' ^ k) x).snd = (D' ^ k) x.snd := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, snd_extended, ih, pow_succ',
      Module.End.mul_apply]

variable [Module R V]

/-- The failure of an operator on a module to be a derivation. -/
def moduleFailure (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (x : R) (v : V) : V :=
  D' (x • v) - D x • v - x • D' v

variable [IsScalarTower ℝ R V]

/-- A constant summand does not change the failure to be a derivation. -/
theorem moduleFailure_add_algebraMap {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D) (D' : V →ₗ[ℝ] V) (x : R)
    (c : ℝ) (v : V) : moduleFailure D D' (x + algebraMap ℝ R c) v = moduleFailure D D' x v := by
  simp only [moduleFailure, add_smul, map_add, hD.map_algebraMap, algebraMap_smul, map_smul,
    add_zero]
  abel

variable [Module Rᵐᵒᵖ V] [IsCentralScalar R V]

/-- The part in the algebra of the failure to be a derivation. -/
theorem fst_failure_extended (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (x y : TrivSqZeroExt R V) :
    (failure (extended D D') x y).fst = failure D x.fst y.fst := by
  simp [failure]

/-- The part in the module of the failure to be a derivation. -/
theorem snd_failure_extended (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (x y : TrivSqZeroExt R V) :
    (failure (extended D D') x y).snd =
      moduleFailure D D' x.fst y.snd + moduleFailure D D' y.fst x.snd := by
  simp only [failure, moduleFailure, TrivSqZeroExt.snd_sub, snd_extended, TrivSqZeroExt.snd_mul,
    fst_extended, op_smul_eq_smul, map_add]
  abel

/-- **The operator on the extended algebra is of second order.** -/
theorem isSecondOrder_extended {D : R →ₗ[ℝ] R} (hD : IsSecondOrder D) {D' : V →ₗ[ℝ] V}
    (h₁ : ∀ x y v, moduleFailure D D' (x * y) v =
      x • moduleFailure D D' y v + y • moduleFailure D D' x v)
    (h₂ : ∀ x y v, moduleFailure D D' x (y • v) =
      failure D x y • v + y • moduleFailure D D' x v) : IsSecondOrder (extended D D') := by
  have hadd : ∀ x v w, moduleFailure D D' x (v + w) =
      moduleFailure D D' x v + moduleFailure D D' x w := fun x v w => by
    simp only [moduleFailure, smul_add, map_add]
    abel
  have hsymm : ∀ x y, failure D x y = failure D y x := fun x y => by
    simp only [failure, mul_comm x]
    ring
  intro x y z
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, fst_failure_extended]
    exact hD _ _ _
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      snd_failure_extended, fst_failure_extended, op_smul_eq_smul, hadd, h₁, h₂, smul_add,
      hsymm z.fst]
    abel

end Module

section Exponential

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The exponential of a power series with a part of square zero. -/
theorem expSeries_add_of_mul_self {f g : R⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (h : g * g = 0) :
    expSeries (f + g) = expSeries f + expSeries f * g := by
  have hpow : ∀ n : ℕ, (f + g) ^ (n + 1) = f ^ (n + 1) + (n + 1) * f ^ n * g := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination ((n + 1) * f ^ n) * h
  have hsum : ∀ N, expSum (f + g) (N + 1) = expSum f (N + 1) + expSum f N * g := fun N => by
    simp only [expSum, Finset.sum_range_succ', hpow, smul_add, Finset.sum_add_distrib, pow_zero,
      Finset.sum_mul]
    rw [add_right_comm]
    refine congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : ((n + 1)! : ℝ)⁻¹ * (n + 1) = (n ! : ℝ)⁻¹ := by
      rw [Nat.factorial_succ n]
      push_cast
      field_simp
    rw [← e, mul_assoc, mul_smul, smul_mul_assoc]
    congr 1
    simp [Algebra.smul_def, mul_assoc]
  have hfg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  ext r
  rw [coeff_expSeries hfg (N := r + 1 + 1) (by omega), hsum, map_add, map_add,
    coeff_expSeries hf (N := r + 1 + 1) (by omega),
    coeff_expSeries_mul hf _ (N := r + 1) (by omega)]

end Exponential

/-- The constant term of an exponential. -/
theorem coeff_zero_expSeries {R : Type*} [CommRing R] [Algebra ℝ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : coeff 0 (expSeries f) = 1 := by
  rw [coeff_expSeries hf zero_lt_one]
  simp [expSum]

section Series

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module ℝ V] [Module R V]
  [Module Rᵐᵒᵖ V] [IsCentralScalar R V] [IsScalarTower ℝ R V]

variable (R V) in
/-- The inclusion of the algebra into its extension by the module. -/
def inclusion : R →ₐ[ℝ] TrivSqZeroExt R V :=
  TrivSqZeroExt.inlAlgHom ℝ R V

variable (R) in
/-- The power series with coefficients `g r` in the module, moved up by one. -/
def moduleSeries (g : ℕ → V) : (TrivSqZeroExt R V)⟦X⟧ :=
  X * PowerSeries.mk fun r => TrivSqZeroExt.inr (g r)

omit [Algebra ℝ R] [Module ℝ V] [IsScalarTower ℝ R V] in
/-- A power series with coefficients in the module has no constant term. -/
theorem constantCoeff_moduleSeries (g : ℕ → V) : constantCoeff (moduleSeries R g) = 0 := by
  simp [moduleSeries]

/-- **The exponential of a power series with a part in the module.** -/
theorem expSeries_add_moduleSeries {f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℕ → V) :
    expSeries (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f + moduleSeries R g) =
      PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) (expSeries f) +
        PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) (expSeries f) *
          moduleSeries R g := by
  have hf' : constantCoeff (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      map_zero]
  have hg : moduleSeries R g * moduleSeries R g = 0 := by
    have h : (PowerSeries.mk fun r => (TrivSqZeroExt.inr (g r) : TrivSqZeroExt R V)) *
        (PowerSeries.mk fun r => TrivSqZeroExt.inr (g r)) = 0 := by
      ext r
      · simp [coeff_mul]
      · simp [coeff_mul]
    rw [moduleSeries, mul_mul_mul_comm, h, mul_zero]
  rw [expSeries_add_of_mul_self hf' (constantCoeff_moduleSeries g) hg, map_expSeries _ hf]

/-- The part of the exponential in the algebra. -/
theorem fst_coeff_expSeries {f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℕ → V) (r : ℕ) :
    (coeff r (expSeries (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f +
      moduleSeries R g))).fst = coeff r (expSeries f) := by
  rw [expSeries_add_moduleSeries hf, map_add, coeff_map]
  rcases r with _ | r
  · simp [moduleSeries, inclusion]
  · rw [moduleSeries, mul_left_comm, coeff_succ_X_mul, coeff_mul]
    simp [inclusion, TrivSqZeroExt.fst_sum]

/-- The part of the exponential in the module. -/
theorem snd_coeff_expSeries {f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℕ → V) (r : ℕ) :
    (coeff (r + 1) (expSeries (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f +
      moduleSeries R g))).snd = ∑ p ∈ antidiagonal r, coeff p.1 (expSeries f) • g p.2 := by
  rw [expSeries_add_moduleSeries hf, map_add, coeff_map, moduleSeries, mul_left_comm,
    coeff_succ_X_mul, coeff_mul]
  simp [inclusion, TrivSqZeroExt.snd_sum]

omit [Algebra ℝ R] [Module ℝ V] [IsScalarTower ℝ R V] in
/-- The parts of the coefficients of a power series with a part in the module. -/
theorem fst_coeff_moduleSeries (g : ℕ → V) (r : ℕ) : (coeff r (moduleSeries R g)).fst = 0 := by
  rcases r with _ | r
  · simp [moduleSeries]
  · simp [moduleSeries, coeff_succ_X_mul]

omit [Algebra ℝ R] [Module ℝ V] [IsScalarTower ℝ R V] in
/-- The coefficients in the module. -/
theorem snd_coeff_moduleSeries (g : ℕ → V) (r : ℕ) :
    (coeff (r + 1) (moduleSeries R g)).snd = g r := by
  simp [moduleSeries, coeff_succ_X_mul]

/-- **The velocity of the second order flow on the extended algebra.** -/
theorem velocity_add_moduleSeries (D : R →ₗ[ℝ] R) (D' : V →ₗ[ℝ] V) (f : R⟦X⟧) (g : ℕ → V) :
    onCoeff (extended D D')
        (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f + moduleSeries R g) +
      (1 / 2 : ℝ) • failure (onCoeff (extended D D'))
        (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f + moduleSeries R g)
        (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f + moduleSeries R g) =
    PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V)
        (onCoeff D f + (1 / 2 : ℝ) • failure (onCoeff D) f f) +
      moduleSeries R fun r => D' (g r) +
        ∑ p ∈ antidiagonal r, moduleFailure D D' (coeff p.1 f) (g p.2) := by
  have hfst : ∀ r, (coeff r (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f +
      moduleSeries R g)).fst = coeff r f := fun r => by
    rw [map_add, coeff_map, TrivSqZeroExt.fst_add, fst_coeff_moduleSeries, add_zero]
    rfl
  have hsnd0 : (coeff 0 (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f +
      moduleSeries R g)).snd = 0 := by
    rw [map_add, coeff_map, coeff_zero_eq_constantCoeff_apply (moduleSeries R g),
      constantCoeff_moduleSeries, add_zero]
    rfl
  have hsnd : ∀ r, (coeff (r + 1) (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f +
      moduleSeries R g)).snd = g r := fun r => by
    rw [map_add, coeff_map, TrivSqZeroExt.snd_add, snd_coeff_moduleSeries]
    exact zero_add _
  have hzero : ∀ x, moduleFailure D D' x 0 = 0 := fun x => by simp [moduleFailure]
  generalize PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f + moduleSeries R g = G at *
  refine PowerSeries.ext fun r => TrivSqZeroExt.ext ?_ ?_
  · rw [map_add, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, fst_coeff_moduleSeries,
      add_zero, coeff_map, coeff_onCoeff, fst_extended, hfst, coeff_smul, TrivSqZeroExt.fst_smul,
      coeff_failure, TrivSqZeroExt.fst_sum]
    simp only [fst_failure_extended, hfst]
    rw [← coeff_failure, ← coeff_onCoeff, ← coeff_smul, ← map_add]
    rfl
  have hsymm : ∑ p ∈ antidiagonal r, moduleFailure D D' (coeff p.2 f) (coeff p.1 G).snd =
      ∑ p ∈ antidiagonal r, moduleFailure D D' (coeff p.1 f) (coeff p.2 G).snd :=
    Finset.Nat.sum_antidiagonal_swap
      (f := fun p => moduleFailure D D' (coeff p.1 f) (coeff p.2 G).snd)
  rw [map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, coeff_map, coeff_onCoeff,
    snd_extended, coeff_smul, TrivSqZeroExt.snd_smul, coeff_failure, TrivSqZeroExt.snd_sum]
  simp only [snd_failure_extended, hfst, Finset.sum_add_distrib, hsymm]
  rw [← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  rcases r with _ | r
  · rw [hsnd0, map_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hsnd0, hzero,
      coeff_zero_eq_constantCoeff_apply (moduleSeries R _), constantCoeff_moduleSeries]
    rfl
  · rw [snd_coeff_moduleSeries, hsnd, Finset.Nat.sum_antidiagonal_succ', hsnd0, hzero]
    simp [hsnd, inclusion]

omit [Algebra ℝ R] [Module ℝ V] [IsScalarTower ℝ R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V] in
/-- A series with constant term one can be cancelled. -/
theorem eq_of_sum_smul_eq {u : R⟦X⟧} (hu : coeff 0 u = 1) {g g' : ℕ → V}
    (h : ∀ r, ∑ p ∈ antidiagonal r, coeff p.1 u • g p.2 =
      ∑ p ∈ antidiagonal r, coeff p.1 u • g' p.2) (r : ℕ) : g r = g' r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have h₀ : (0, r) ∈ antidiagonal r := by simp
    have h₁ : ∑ p ∈ (antidiagonal r).erase (0, r), coeff p.1 u • g p.2 =
        ∑ p ∈ (antidiagonal r).erase (0, r), coeff p.1 u • g' p.2 :=
      Finset.sum_congr rfl fun p hp => by
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        rw [ih p.2 (lt_of_le_of_ne (by omega) fun e => hp.1 (Prod.ext (by simp only; omega) e))]
    have h₂ := h r
    rw [← Finset.add_sum_erase _ _ h₀, ← Finset.add_sum_erase _ _ h₀, h₁, hu, one_smul,
      one_smul] at h₂
    exact add_right_cancel h₂

end Series

end Checks.ExponentialFlow
