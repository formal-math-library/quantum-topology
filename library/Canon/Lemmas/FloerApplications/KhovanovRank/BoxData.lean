/-
The three matrices of a crossing box on its middle line.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The matrices of a crossing box

The middle line of a crossing box meets four marks, of weights `a`, `b`, `A`, `a + b + A` from
below, and carries three slots: the two smoothings, with the marks `{0, 1}` and `{1, 2}` in the
left column, and the crossing, with `{1, 3}`.  Going past a mark multiplies a slot by the weight
if the mark is on that side and switches slots after the first, the third and, with a
parameter `u`, the last mark.  Between two marks the line carries `FarFloer.KhovanovRank.boxConn`,
whose square plus the two full turns plus one is the scalar `FarFloer.KhovanovRank.boxScalar`.

## Main declarations

* `FarFloer.KhovanovRank.boxUp`, `FarFloer.KhovanovRank.boxDown`, `FarFloer.KhovanovRank.boxConn`.
* `FarFloer.KhovanovRank.boxConn_mul_boxUp`, `FarFloer.KhovanovRank.boxConn_mul_boxDown`,
  `FarFloer.KhovanovRank.boxConn_sq`.
-/

open Matrix

namespace FarFloer.KhovanovRank

variable {R : Type*} [CommRing R]

/-- The weight of a mark of a box. -/
def boxWeight (a b A : R) : Fin 4 → R := ![a, b, A, a + b + A]

/-- The scalar of the middle line of a box. -/
def boxScalar (a b A T u : R) : R :=
  a * a + a * A + A * A + T * T + a * b + b * A + b * b + u + 1

/-- Going up past a mark. -/
def boxUp (a b A u : R) : Fin 4 → Matrix (Fin 3) (Fin 3) R :=
  ![!![1, 1, 0; 0, a, 0; 0, 0, a],
    !![1, 0, 0; 0, 1, 0; 0, 0, 1],
    !![A, 0, 0; 0, 1, 1; 0, 0, A],
    !![a + b + A, 0, 0; 0, a + b + A, 0; u, 0, 1]]

/-- Going down past a mark. -/
def boxDown (a b A u : R) : Fin 4 → Matrix (Fin 3) (Fin 3) R :=
  ![!![a, 1, 0; 0, 1, 0; 0, 0, 1],
    !![b, 0, 0; 0, b, 0; 0, 0, b],
    !![1, 0, 0; 0, A, 1; 0, 0, 1],
    !![1, 0, 0; 0, 1, 0; u, 0, a + b + A]]

/-- The carried family of the middle line, just below a mark. -/
def boxConn (a b A T u : R) : Fin 4 → Matrix (Fin 3) (Fin 3) R :=
  ![!![a + b + T, 1, 0; 0, A + b + T, 1; a * u, u, a + A + T],
    !![a + b + T, A, 1; 0, A + b + T, 1; u, 0, a + A + T],
    !![a + b + T, A, 1; 0, A + b + T, 1; u, 0, a + A + T],
    !![a + b + T, 1, 0; u, A + b + T, a + b + A; u, 0, a + A + T]]

variable [CharP R 2] (a b A T u : R)

/-- The small numerals in characteristic two. -/
theorem numerals_eq_zero {R : Type*} [CommRing R] [CharP R 2] :
    (2 : R) = 0 ∧ (3 : R) = 1 ∧ (4 : R) = 0 := by
  have h := CharTwo.two_eq_zero (R := R)
  exact ⟨h, by linear_combination h, by linear_combination (2 : R) * h⟩

/-- The two ways past a mark compose to its weight. -/
theorem boxUp_mul_boxDown (k : Fin 4) :
    boxUp a b A u k * boxDown a b A u k = boxWeight a b A k • 1 ∧
      boxDown a b A u k * boxUp a b A u k = boxWeight a b A k • 1 := by
  have h2 := CharTwo.two_eq_zero (R := R)
  refine ⟨?_, ?_⟩ <;> fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [boxUp, boxDown, boxWeight, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    simp [h2]

/-- The carried family passes up. -/
theorem boxConn_mul_boxUp (k : Fin 4) :
    boxConn a b A T u k * boxUp a b A u k = boxUp a b A u k * boxConn a b A T u (k + 1) := by
  have h2 := CharTwo.two_eq_zero (R := R)
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [boxUp, boxConn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    simp [h2]

/-- The carried family passes down. -/
theorem boxConn_mul_boxDown (k : Fin 4) :
    boxConn a b A T u (k + 1) * boxDown a b A u k =
      boxDown a b A u k * boxConn a b A T u k := by
  have h2 := CharTwo.two_eq_zero (R := R)
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [boxDown, boxConn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    simp [h2]

/-- **The square of the carried family**: with the two full turns and one it is a scalar. -/
theorem boxConn_sq (k : Fin 4) :
    boxConn a b A T u k * boxConn a b A T u k +
      boxUp a b A u k * boxUp a b A u (k + 1) * boxUp a b A u (k + 2) * boxUp a b A u (k + 3) +
      boxDown a b A u (k + 3) * boxDown a b A u (k + 2) * boxDown a b A u (k + 1) *
        boxDown a b A u k + 1 = boxScalar a b A T u • 1 := by
  obtain ⟨h2, h3, h4⟩ := numerals_eq_zero (R := R)
  fin_cases k <;>
    simp only [boxUp, boxDown, boxConn, boxScalar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val, Fin.reduceAdd, Matrix.mul_fin_three, Matrix.one_fin_three] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;>
    ring_nf <;> simp [h2, h3, h4, pow_two]

end FarFloer.KhovanovRank
