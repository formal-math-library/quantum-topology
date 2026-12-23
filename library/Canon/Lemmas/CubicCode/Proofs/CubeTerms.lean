/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Quantum.Stabilizer.StringGroup
import Canon.Quantum.CubicCode.Proofs.StabilizerCode

/-!
# The cube terms of the cubic code as products of Pauli operators

## Main results

* `Quantum.CubicCode.xTerm_eq_mul`, `Quantum.CubicCode.zTerm_eq_mul`: the eight factors of a cube
  term.
* `Quantum.CubicCode.mem_stabilizerGroup_iff`: the elements of the stabilizer group.
-/

namespace Quantum.CubicCode

variable (L : ℕ) [NeZero L]

/-- **The `X`-type cube term** is the product of eight operators `σˣ`. -/
theorem xTerm_eq_mul (v : Fin 3 → ZMod L) :
    xTerm L v = pauliX (v, 0) * pauliX (v + ![1, 1, 0], 0) * pauliX (v + ![0, 1, 1], 0) *
      pauliX (v + ![1, 0, 1], 0) * pauliX (v, 1) * pauliX (v + ![1, 0, 0], 1) *
      pauliX (v + ![0, 1, 0], 1) * pauliX (v + ![0, 0, 1], 1) := by
  have h₁ : (Pi.single 0 1 : Fin 3 → ZMod L) = ![1, 0, 0] := by
    funext i; fin_cases i <;> simp
  have h₂ : (Pi.single 1 1 : Fin 3 → ZMod L) = ![0, 1, 0] := by
    funext i; fin_cases i <;> simp
  have h₃ : (Pi.single 2 1 : Fin 3 → ZMod L) = ![0, 0, 1] := by
    funext i; fin_cases i <;> simp
  simp only [pauliX_eq_pauliXString, pauliXString_mul, xTerm, xPattern, xOffsets, h₁, h₂, h₃]
  simp [Fin.sum_univ_two, Finsupp.single_eq_pi_single, add_assoc]

/-- **The `Z`-type cube term** is the product of eight operators `σᶻ`. -/
theorem zTerm_eq_mul (v : Fin 3 → ZMod L) :
    zTerm L v = pauliZ (v, 0) * pauliZ (v - ![1, 0, 0], 0) * pauliZ (v - ![0, 1, 0], 0) *
      pauliZ (v - ![0, 0, 1], 0) * pauliZ (v, 1) * pauliZ (v - ![1, 1, 0], 1) *
      pauliZ (v - ![0, 1, 1], 1) * pauliZ (v - ![1, 0, 1], 1) := by
  have h₁ : (Pi.single 0 1 : Fin 3 → ZMod L) = ![1, 0, 0] := by
    funext i; fin_cases i <;> simp
  have h₂ : (Pi.single 1 1 : Fin 3 → ZMod L) = ![0, 1, 0] := by
    funext i; fin_cases i <;> simp
  have h₃ : (Pi.single 2 1 : Fin 3 → ZMod L) = ![0, 0, 1] := by
    funext i; fin_cases i <;> simp
  simp only [pauliZ_eq_pauliZString, pauliZString_mul, zTerm, zPattern, zOffsets, h₁, h₂, h₃]
  simp [Fin.sum_univ_two, Finsupp.single_eq_pi_single, add_assoc, sub_eq_add_neg]

/-- **The stabilizer group of the cubic code** consists of the products of the `σˣ`-string of a sum
of patterns of the first type and the `σᶻ`-string of a sum of patterns of the second. -/
theorem mem_stabilizerGroup_iff
    (u : unitary (QubitSpace (Qubit (ZMod L)) →L[ℂ] QubitSpace (Qubit (ZMod L)))) :
    u ∈ stabilizerGroup L ↔
      ∃ a ∈ Submodule.span (ZMod 2) (Set.range fun v : Fin 3 → ZMod L => ⇑(xPattern v)),
        ∃ b ∈ Submodule.span (ZMod 2) (Set.range fun v : Fin 3 → ZMod L => ⇑(zPattern v)),
          (u : QubitSpace (Qubit (ZMod L)) →L[ℂ] QubitSpace (Qubit (ZMod L))) =
            pauliString a b :=
  mem_closure_strings_iff (fun v w => by
    rw [dotProduct_comm]; exact xPattern_dotProduct_zPattern v w) u

end Quantum.CubicCode
