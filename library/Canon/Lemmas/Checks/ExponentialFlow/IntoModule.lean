/-
Operators of second order from an algebra to a module and exponentials.
-/
import Canon.Lemmas.Checks.ExponentialFlow.SquareZero

/-!
# Operators of second order from an algebra to a module

Let `D` be an operator from a commutative algebra to a module over it whose failure
`{x, y} = D (x y) - x D y - y D x` to be a derivation is a derivation in each argument.  Then
`D (exp f) = exp f (D f + ½ {f, f})` for a power series `f` without constant term, so that `D` takes
the exponential to zero exactly if `D f + ½ {f, f} = 0`.

## Main results

* `Checks.ExponentialFlow.apply_coeff_expSeries`: the value on an exponential.
* `Checks.ExponentialFlow.forall_apply_coeff_expSeries_eq_zero_iff`: when it is zero.
-/

open Finset PowerSeries

noncomputable section

namespace Checks.ExponentialFlow

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module ℝ V] [Module R V]

/-- The failure of an operator from an algebra to a module to be a derivation. -/
def operatorFailure (D : R →ₗ[ℝ] V) (x y : R) : V :=
  D (x * y) - x • D y - y • D x

/-- The coefficients of `D f + ½ {f, f}`. -/
def operatorVelocity (D : R →ₗ[ℝ] V) (f : R⟦X⟧) (r : ℕ) : V :=
  D (coeff r f) + (1 / 2 : ℝ) • ∑ p ∈ antidiagonal r, operatorFailure D (coeff p.1 f) (coeff p.2 f)

variable [IsScalarTower ℝ R V] {D : R →ₗ[ℝ] V}
  (hD : ∀ x y z, operatorFailure D (x * y) z =
    x • operatorFailure D y z + y • operatorFailure D x z)
include hD

/-- **An operator of second order on an exponential**: `D (exp f) = exp f (D f + ½ {f, f})`. -/
theorem apply_coeff_expSeries {f : R⟦X⟧} (hf : constantCoeff f = 0) (r : ℕ) :
    D (coeff r (expSeries f)) =
      ∑ p ∈ antidiagonal r, coeff p.1 (expSeries f) • operatorVelocity D f p.2 := by
  let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
  let D' : TrivSqZeroExt R V →ₗ[ℝ] TrivSqZeroExt R V :=
    { toFun := fun x => TrivSqZeroExt.inr (D x.fst)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hD' : ∀ x, D' x = TrivSqZeroExt.inr (D x.fst) := fun _ => rfl
  have hfail : ∀ x y, failure D' x y = TrivSqZeroExt.inr (operatorFailure D x.fst y.fst) :=
    fun x y => by
      ext
      · simp [failure, hD']
      · simp only [failure, hD', operatorFailure, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul,
          op_smul_eq_smul, MulOpposite.op_zero, add_zero, zero_add]
        abel
  have h2 : IsSecondOrder D' := fun x y z => by
    rw [hfail, hfail, hfail, TrivSqZeroExt.fst_mul, hD]
    ext <;> simp [op_smul_eq_smul]
  have hf' : constantCoeff (PowerSeries.map (inclusion R V : R →+* TrivSqZeroExt R V) f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      map_zero]
  have key := congrArg (fun g => (coeff r g).snd) (h2.onCoeff_expSeries hf')
  have hc : ∀ (g : R⟦X⟧) (p : ℕ), coeff p (PowerSeries.map
      (inclusion R V : R →+* TrivSqZeroExt R V) g) = TrivSqZeroExt.inl (coeff p g) := fun g p => by
    rw [coeff_map]
    rfl
  rw [← map_expSeries _ hf] at key
  simp only [coeff_onCoeff, hc, hD', TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, coeff_mul,
    TrivSqZeroExt.snd_sum, map_add, coeff_smul, coeff_failure, hfail] at key
  rw [key]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [operatorVelocity, TrivSqZeroExt.snd_sum]

/-- **An exponential is taken to zero** exactly if `D f + ½ {f, f} = 0`. -/
theorem forall_apply_coeff_expSeries_eq_zero_iff {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (∀ r, D (coeff r (expSeries f)) = 0) ↔ ∀ r, operatorVelocity D f r = 0 := by
  refine ⟨fun h => eq_of_sum_smul_eq (coeff_zero_expSeries hf) fun r => ?_, fun h r => ?_⟩
  · rw [← apply_coeff_expSeries hD hf, h]
    simp
  · rw [apply_coeff_expSeries hD hf]
    simp [h]

end Checks.ExponentialFlow
