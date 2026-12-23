import Canon.Quantum.CubicCode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The number of encoded qubits of Haah's cubic code: statements

* `FurtherTheorems.CubicCode.encodedQubits_eq`: the formula for tori of side at most 200.
* `FurtherTheorems.CubicCode.encodedQubits_bounds`: the bounds for all tori, and the independent
  generators that give the upper one.
-/

namespace FurtherTheorems.CubicCode

open Quantum.CubicCode

/-- **The number of encoded qubits of Haah's cubic code.** For `2 ≤ L ≤ 200` the code space of the
cubic code (Code 1) on the periodic lattice of side `L` has dimension `2 ^ k` for
`k = 2 (1 - 2 q₂ + 2 ^ (r + 1) (q₂ + 12 q₁₅ + 60 q₆₃))`. Here `qₙ` is `1` if `n` divides `L` and
`0` otherwise, and `r` is the largest integer such that `2 ^ r` divides `L`.

Catalogue: qt-thm-w-part-haah-cubic-code-1

See more: haah-local-stabilizer-codes p.17 -/
theorem encodedQubits_eq (L : ℕ) [NeZero L] (hL : 2 ≤ L) (hL' : L ≤ 200) :
    ∃ k : ℕ, Module.finrank ℂ (codeSpace L) = 2 ^ k ∧
      (k : ℤ) = 2 * (1 - 2 * (if 2 ∣ L then 1 else 0) + 2 ^ (padicValNat 2 L + 1) *
        ((if 2 ∣ L then 1 else 0) + 12 * (if 15 ∣ L then 1 else 0) +
          60 * (if 63 ∣ L then 1 else 0))) :=
  sorry

/-- **Bounds on the number of encoded qubits of Haah's cubic code.** Let `L ≥ 2`. The code space of
the cubic code (Code 1) on the periodic lattice of side `L` has dimension `2 ^ k`, where `k` is the
number of independent relations of its `2 L³` generators: the dimension over `𝔽₂` of the space of
their combinations that are the identity. The product of all the generators of either type is such
a relation; `k` is even and `2 ≤ k ≤ 4 L`. For every straight tunnel of length `L` along an axis
with a rectangle of one by two cubes as its cross-section, there are `L³ - 2 L` generators of
`Z`-type outside the tunnel, and they are independent.

Catalogue: qt-thm-w-part-haah-cubic-code-2

See more: haah-local-stabilizer-codes p.17 ; haah-local-stabilizer-codes p.18 -/
theorem encodedQubits_bounds (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∃ k : ℕ, Module.finrank ℂ (codeSpace L) = 2 ^ k ∧ 2 ≤ k ∧ k ≤ 4 * L ∧ Even k ∧
      k = Module.finrank (ZMod 2) (LinearMap.ker (Fintype.linearCombination (ZMod 2)
        (Sum.elim (fun v => (xPattern v, 0)) (fun v => (0, zPattern v)) :
          (Fin 3 → ZMod L) ⊕ (Fin 3 → ZMod L) →
            (Qubit (ZMod L) →₀ ZMod 2) × (Qubit (ZMod L) →₀ ZMod 2))))) ∧
    ∑ v : Fin 3 → ZMod L, xPattern v = 0 ∧ ∑ v : Fin 3 → ZMod L, zPattern v = 0 ∧
    ∀ (p : Fin 3 → ZMod L) (d e : Fin 3), d ≠ e →
      let T := {v | ∃ t, v = p + Pi.single d t ∨ v = p + Pi.single d t + Pi.single e 1}
      Tᶜ.ncard = L ^ 3 - 2 * L ∧ LinearIndependent (ZMod 2) fun v : ↑Tᶜ => zPattern v.1 :=
  sorry

end FurtherTheorems.CubicCode
