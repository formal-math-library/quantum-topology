/-
The periodic product of the matrix quantum dilogarithms, for every natural argument.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic

/-!
# The periodic product of the matrix quantum dilogarithms

The function `QuantumHyperbolic.omega N x y z` has residues modulo `N` as its last argument and is
computed from their representatives in `[0, N)`.  The source takes the product of the first `n`
factors `(y / z) / (1 - (x / z) ζ ^ j)` for every natural number `n`, as a rational function on the
projective curve `x ^ N + y ^ N = z ^ N`, and says that it has the period `N`.  Here the two are
compared at all points of the curve where no factor has a zero or a pole.

## Main results

* `Checks.DilogarithmProduct.omega_natCast`: at the residue of any natural number `n` the value is
  the product of the first `n` factors.
* `Checks.DilogarithmProduct.prod_add_card`: this product has the period `N`, and not only for
  `n < N`.
* `Checks.DilogarithmProduct.omega_smul`: the value depends on the point of the projective plane.
-/

namespace Checks.DilogarithmProduct

open Finset QuantumHyperbolic

variable {N : ℕ} [NeZero N] {x y z : ℂ}

/-- On the curve the value at the residue of any natural number `n`, also of one that is not below
`N`, is the product of the first `n` factors, with `ζ = exp (2πi / N)`. -/
theorem omega_natCast (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    omega N x y z (n : ZMod N) =
      ∏ j ∈ Icc 1 n, (y / z) / (1 - x / z * Complex.exp (2 * Real.pi * Complex.I / N) ^ j) := by
  have hcurve : (x / z) ^ N + (y / z) ^ N = 1 := by
    rw [div_pow, div_pow, ← add_div, hc, div_self (pow_ne_zero N hz)]
  have hζ : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ j =
      (ZMod.stdAddChar : AddChar (ZMod N) ℂ) (j : ZMod N) := fun j => by
    rw [← Complex.exp_nat_mul]
    have := ZMod.stdAddChar_coe (N := N) (j : ℤ)
    rw [Int.cast_natCast] at this
    rw [this]
    congr 1
    push_cast
    ring
  induction n with
  | zero => rw [Nat.cast_zero, SpineCalculus.Dilogarithm.omega_zero, Icc_eq_empty_of_lt zero_lt_one,
      prod_empty]
  | succ n ih =>
    have h := SpineCalculus.Dilogarithm.omega_rec hcurve (div_ne_zero hy hz) ((n + 1 : ℕ) : ZMod N)
    have hne := SpineCalculus.Dilogarithm.one_sub_ne_zero
      (SpineCalculus.Dilogarithm.pow_ne_one hcurve (div_ne_zero hy hz)) ((n + 1 : ℕ) : ZMod N)
    rw [prod_Icc_succ_top (Nat.le_add_left 1 n), ← ih, hζ,
      SpineCalculus.Dilogarithm.omega_eq_ratio x y z (n : ZMod N),
      SpineCalculus.Dilogarithm.omega_eq_ratio x y z ((n + 1 : ℕ) : ZMod N), ← mul_div_assoc,
      eq_div_iff hne, h]
    push_cast
    rw [add_sub_cancel_right]

/-- The product of the source has the period `N` in its integral argument. -/
theorem prod_add_card (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    ∏ j ∈ Icc 1 (n + N), (y / z) / (1 - x / z * Complex.exp (2 * Real.pi * Complex.I / N) ^ j) =
      ∏ j ∈ Icc 1 n, (y / z) / (1 - x / z * Complex.exp (2 * Real.pi * Complex.I / N) ^ j) := by
  rw [← omega_natCast hc hy hz, ← omega_natCast hc hy hz, Nat.cast_add, ZMod.natCast_self,
    add_zero]

/-- The value is the same for proportional homogeneous coordinates. -/
theorem omega_smul {l : ℂ} (hl : l ≠ 0) (n : ZMod N) :
    omega N (l * x) (l * y) (l * z) n = omega N x y z n := by
  simp only [omega, mul_div_mul_left _ _ hl]

end Checks.DilogarithmProduct
