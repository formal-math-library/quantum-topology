import Canon.Lemmas.Crystal.UqRootOfUnity
import Canon.QuantumGroup.DividedPower

/-!
# When a quantum divided power vanishes

Over a field the quantum factorial in the divided power `x^(n) = x^n / [n]_v!` is inverted by `0`
exactly when it vanishes, and then `v` is a root of unity.  So for `x^n ≠ 0` the divided power is
zero exactly when the quantum factorial vanishes.

## Main results

* `Checks.DividedPower.dividedPowerB_eq_zero_iff`
* `Checks.DividedPower.exists_pow_eq_one_of_dividedPowerB_eq_zero`
-/

namespace Checks.DividedPower

open QuantumGroup

variable {k U : Type*} [Field k] [Semiring U] [Algebra k U] (v : kˣ) {x : U} {n : ℕ}

/-- **The divided power of an element with `x^n ≠ 0` is zero exactly when the quantum factorial
vanishes.** -/
theorem dividedPowerB_eq_zero_iff (hx : x ^ n ≠ 0) :
    dividedPowerB v x n = 0 ↔ qFactorial v n = 0 := by
  rw [dividedPowerB, Ring.inverse_eq_inv', smul_eq_zero_iff_left hx, inv_eq_zero]

/-- If the divided power of an element with `x^n ≠ 0` is zero, then `v` is a root of unity. -/
theorem exists_pow_eq_one_of_dividedPowerB_eq_zero (hx : x ^ n ≠ 0)
    (h : dividedPowerB v x n = 0) : ∃ N : ℕ, 0 < N ∧ (v : k) ^ N = 1 :=
  exists_pow_eq_one_of_qFactorial_eq_zero v ((dividedPowerB_eq_zero_iff v hx).1 h)

end Checks.DividedPower
