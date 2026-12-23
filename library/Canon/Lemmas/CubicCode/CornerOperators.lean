/-
The generators of Haah's cubic code from the corner operators of the unit cube.
-/
import Canon.Quantum.CubicCode
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The corner operators of the cubic code

Haah lists his cubic codes by the operators at the corners `A`, `B`, `C`, `D` of a unit cube and
at the body-opposite corners `A'`, `B'`, `C'`, `D'`.  For Code 1 the `Z`-type operators are

`ZI`, `ZZ`, `IZ`, `ZI`, `IZ`, `II`, `ZI`, `IZ`,

and the `X`-type operator at a corner is the `Z`-type one at the opposite corner with the two
qubits exchanged.

## Main results

* `Quantum.CubicCode.zPattern_eq_sum_corner`, `Quantum.CubicCode.xPattern_eq_sum_corner`: these
  are the two generators.
-/

namespace Quantum

namespace CubicCode

variable {R : Type*} [Ring R]

/-- The corners `A`, `B`, `C`, `D`, `A'`, `B'`, `C'`, `D'` of the unit cube whose corner of
greatest coordinates is `B`, relative to `B`. -/
def corner : Fin 8 → Fin 3 → R :=
  ![![-1, 0, 0], ![0, 0, 0], ![-1, -1, 0], ![0, -1, 0],
    ![0, -1, -1], ![-1, -1, -1], ![0, 0, -1], ![-1, 0, -1]]

/-- The table of Code 1: the two bits of the `Z`-type operator at each of the corners
`A`, `B`, `C`, `D`, `A'`, `B'`, `C'`, `D'`. -/
def cornerOperator : Fin 8 → Fin 2 → ZMod 2 :=
  ![![1, 0], ![1, 1], ![0, 1], ![1, 0], ![0, 1], ![0, 0], ![1, 0], ![0, 1]]

/-- The corners `i` and `i + 4` are body-opposite. -/
theorem corner_add_corner (i : Fin 8) : corner i + corner (i + 4) = fun _ => (-1 : R) := by
  fin_cases i <;> (funext j; fin_cases j <;> simp [corner])

/-- **The `Z`-type generator from the table**: the pattern based at `v` is the sum of the `Z`-type
corner operators of Code 1 over the unit cube whose corner of greatest coordinates is `v`. -/
theorem zPattern_eq_sum_corner (v : Fin 3 → R) :
    zPattern v =
      ∑ i : Fin 8, ∑ j : Fin 2, Finsupp.single (v + corner i, j) (cornerOperator i j) := by
  have h₀ : (corner 0 : Fin 3 → R) = -Pi.single 0 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₁ : (corner 1 : Fin 3 → R) = 0 := by funext j; fin_cases j <;> simp [corner]
  have h₂ : (corner 2 : Fin 3 → R) = -Pi.single 0 1 - Pi.single 1 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₃ : (corner 3 : Fin 3 → R) = -Pi.single 1 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₄ : (corner 4 : Fin 3 → R) = -Pi.single 1 1 - Pi.single 2 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₆ : (corner 6 : Fin 3 → R) = -Pi.single 2 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₇ : (corner 7 : Fin 3 → R) = -Pi.single 2 1 - Pi.single 0 1 := by
    funext j; fin_cases j <;> simp [corner]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, h₀, h₁, h₂, h₃, h₄, h₆, h₇, zPattern, zOffsets,
    cornerOperator]
  simp
  abel

/-- **The `X`-type generator from the table**: its operator at a corner of the unit cube is the
`Z`-type operator at the body-opposite corner with the two qubits exchanged.  It is based at the
corner of least coordinates. -/
theorem xPattern_eq_sum_corner (v : Fin 3 → R) :
    xPattern (v + corner 5) = ∑ i : Fin 8, ∑ j : Fin 2,
      Finsupp.single (v + corner i, j) (cornerOperator (i + 4) j.rev) := by
  have h₀ : (corner 0 : Fin 3 → R) = corner 5 + (Pi.single 1 1 + Pi.single 2 1) := by
    funext j; fin_cases j <;> simp [corner]
  have h₂ : (corner 2 : Fin 3 → R) = corner 5 + Pi.single 2 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₃ : (corner 3 : Fin 3 → R) = corner 5 + (Pi.single 2 1 + Pi.single 0 1) := by
    funext j; fin_cases j <;> simp [corner]
  have h₄ : (corner 4 : Fin 3 → R) = corner 5 + Pi.single 0 1 := by
    funext j; fin_cases j <;> simp [corner]
  have h₆ : (corner 6 : Fin 3 → R) = corner 5 + (Pi.single 0 1 + Pi.single 1 1) := by
    funext j; fin_cases j <;> simp [corner]
  have h₇ : (corner 7 : Fin 3 → R) = corner 5 + Pi.single 1 1 := by
    funext j; fin_cases j <;> simp [corner]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, h₀, h₂, h₃, h₄, h₆, h₇, xPattern, xOffsets,
    cornerOperator, ← add_assoc v (corner 5)]
  generalize v + corner 5 = w
  simp
  abel

end CubicCode

end Quantum
