/-
The number of encoded qubits of Haah's cubic code on tori of side at most 200: proof.
-/
import Canon.FurtherTheorems.CubicCode.Statements
import Canon.Quantum.CubicCode.Proofs.LogicalQubits

/-!
# The number of encoded qubits of Haah's cubic code: proof of the formula

The number of encoded qubits is twice the dimension of the quotient `R_L / I_L`, which is known for
sides up to 200.
-/

namespace FurtherTheorems.CubicCode

open Quantum.CubicCode

/-- The formula for the number of encoded qubits of the cubic code on tori of side at most 200.

Route: the source gives its formula empirically.  Here the code space has dimension `2 ^ (2 d)`, `d`
the dimension of the quotient of `𝔽₂[x, y, z] / (x ^ L - 1, y ^ L - 1, z ^ L - 1)` by the two
polynomials of the code (`Quantum.CubicCode.finrank_codeSpace`), and `2 d` is given by the formula
(`Quantum.CubicCode.two_mul_finrank_quotient_eq_formula`), by a greatest common divisor over the
field with four elements. -/
theorem encodedQubits_eq_proved (L : ℕ) [NeZero L] (hL : 2 ≤ L) (hL' : L ≤ 200) :
    ∃ k : ℕ, Module.finrank ℂ (codeSpace L) = 2 ^ k ∧
      (k : ℤ) = 2 * (1 - 2 * (if 2 ∣ L then 1 else 0) + 2 ^ (padicValNat 2 L + 1) *
        ((if 2 ∣ L then 1 else 0) + 12 * (if 15 ∣ L then 1 else 0) +
          60 * (if 63 ∣ L then 1 else 0))) :=
  ⟨_, finrank_codeSpace L, two_mul_finrank_quotient_eq_formula hL hL'⟩

end FurtherTheorems.CubicCode
