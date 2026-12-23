/-
The parameter of `SU(N)` at level `K` is a primitive root of unity.
-/
import Canon.Skein.Hecke.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The parameter of `SU(N)` at level `K`

* `ComplementaryLemmas.isPrimitiveRoot_parameter`: `q ^ (1 / 2N)` is a primitive root of unity of order
  `2N(N + K)`.
-/

namespace ComplementaryLemmas

open HeckeAlgebra

/-- The parameter `q ^ (1 / 2N)` is a primitive root of unity of order `2N(N + K)`. -/
theorem isPrimitiveRoot_parameter {N : ℕ} (hN : N ≠ 0) (K : ℕ) :
    IsPrimitiveRoot (andersenUenoParameter N K) (2 * N * (N + K)) := by
  refine IsPrimitiveRoot.coe_units_iff.1 ?_
  have h := Complex.isPrimitiveRoot_exp (2 * N * (N + K)) (by positivity)
  push_cast at h
  rwa [add_comm (N : ℂ) K] at h

/-- The number `q + 1` is not zero for `N ≥ 2` and `K ≥ 1`. -/
theorem parameter_pow_add_one_ne_zero {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    (andersenUenoParameter N K : ℂ) ^ (2 * N) + 1 ≠ 0 := by
  intro h
  have h1 : (andersenUenoParameter N K : ℂ) ^ (2 * N * 2) = 1 := by
    rw [pow_mul, eq_neg_of_add_eq_zero_left h]
    norm_num
  have h2 := (IsPrimitiveRoot.coe_units_iff.2
    (isPrimitiveRoot_parameter (N := N) (by omega) K)).dvd_of_pow_eq_one _ h1
  have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left (by omega) h2)
  omega

end ComplementaryLemmas
