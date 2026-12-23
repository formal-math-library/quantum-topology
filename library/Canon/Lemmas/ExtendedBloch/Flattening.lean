import Canon.Lemmas.ExtendedBloch.FiveTerm

/-!
# The log parameters of a flattening

A flattening `(z; p, q)` has the log parameters `Log z + p π i` and `-Log (1 - z) + q π i`, with
`p` and `q` of any parity.

## Main definitions

* `RogersSheets.flatFst`, `RogersSheets.flatSnd`.
-/

noncomputable section

open Complex
open scoped Real

namespace RogersSheets

/-- The first log parameter of `(z; p, q)`. -/
def flatFst (z : ℂ) (p : ℤ) : ℂ :=
  log z + p * π * I

/-- The second log parameter of `(z; p, q)`. -/
def flatSnd (z : ℂ) (q : ℤ) : ℂ :=
  -log (1 - z) + q * π * I

/-- A half period exponentiates to a sign. -/
theorem exp_int_mul_pi_mul_I (n : ℤ) : exp (n * π * I) = (-1) ^ n := by
  rw [mul_assoc, exp_int_mul, exp_pi_mul_I]

end RogersSheets

end
