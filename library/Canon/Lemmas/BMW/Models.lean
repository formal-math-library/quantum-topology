import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Matrices satisfying Birman–Murakami–Wenzl relations

Two small families of rational matrices, with the relations between them checked by
computation.  They are used to build representations of Birman–Murakami–Wenzl algebras on three
and four strands.  This file does not depend on the definition of the algebras.

* `BMWAlgebraB.Models.threeG`, `threeGInv`, `threeE`: a three-dimensional representation of the
  relations on three strands with parameters `a = 2` and `z = 1`, so `δ = 3 / 2`.  It is the
  action on the left ideal spanned by `e 0`, `e 1 * e 0` and `g 1 * e 0`.
* `BMWAlgebraB.Models.unipotent`, `unipotentInv`: three unipotent matrices of size two, which
  satisfy the braid relations of neighbours and `u + u⁻¹ = 2`, while the first and the third do
  not commute.
-/

namespace BMWAlgebraB.Models

/-- The matrices of the two crossing generators in a three-dimensional representation of the
relations on three strands with `a = 2` and `z = 1`. -/
def threeG : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![1 / 2, 1, 0; 0, 1, 1; 0, -1, 0], !![0, 0, -1; 0, 1 / 2, 1 / 2; 1, 0, 1]]

/-- The inverses of the matrices `threeG`. -/
def threeGInv : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![2, 0, 2; 0, 0, -1; 0, 1, 1], !![1, 0, 1; 1, 2, 0; -1, 0, 0]]

/-- The matrices of the two cup–cap generators in the three-dimensional representation. -/
def threeE : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![3 / 2, 1, 2; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 3 / 2, 1 / 2; 0, 0, 0]]

/-- The matrices `threeGInv` are right inverses of the matrices `threeG`. -/
theorem threeG_mul_inv (i : Fin 2) : threeG i * threeGInv i = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, threeGInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- The matrices `threeGInv` are left inverses of the matrices `threeG`. -/
theorem threeGInv_mul (i : Fin 2) : threeGInv i * threeG i = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, threeGInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- The skein relation with `z = 1`. -/
theorem three_skein (i : Fin 2) : threeG i + threeGInv i = 1 + threeE i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, threeGInv, threeE] <;> norm_num

/-- The braid relation. -/
theorem three_braid (i j : Fin 2) :
    threeG i * threeG j * threeG i = threeG j * threeG i * threeG j := by
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The first tangle relation. -/
theorem three_e_e_e (i j : Fin 2) (h : i ≠ j) : threeE i * threeE j * threeE i = threeE i := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (ext r c; fin_cases r <;> fin_cases c <;>
        simp [threeE, Matrix.mul_apply, Fin.sum_univ_three])

/-- The second tangle relation. -/
theorem three_g_g_e (i j : Fin 2) (h : i ≠ j) :
    threeG i * threeG j * threeE i = threeE j * threeE i := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (ext r c; fin_cases r <;> fin_cases c <;>
        simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three])

/-- The third tangle relation. -/
theorem three_e_g_g (i j : Fin 2) (h : i ≠ j) :
    threeE i * threeG j * threeG i = threeE i * threeE j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (ext r c; fin_cases r <;> fin_cases c <;>
        simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)

/-- The untwisting relation on the left, with `a⁻¹ = 1 / 2`. -/
theorem three_g_mul_e (i : Fin 2) : threeG i * threeE i = (1 / 2 : ℚ) • threeE i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three]

/-- The untwisting relation on the right, with `a⁻¹ = 1 / 2`. -/
theorem three_e_mul_g (i : Fin 2) : threeE i * threeG i = (1 / 2 : ℚ) • threeE i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The untwisting relation between neighbours, with `a = 2`. -/
theorem three_e_g_e (i j : Fin 2) (h : i ≠ j) :
    threeE i * threeG j * threeE i = (2 : ℚ) • threeE i := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (ext r c; fin_cases r <;> fin_cases c <;>
        simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)

/-- The two matrices `threeG` do not commute. -/
theorem threeG_not_comm : threeG 0 * threeG 1 ≠ threeG 1 * threeG 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [threeG, Matrix.mul_apply, Fin.sum_univ_three] at this

/-- The first matrix `threeG` does not commute with the second matrix `threeE`. -/
theorem threeG_threeE_not_comm : threeG 0 * threeE 1 ≠ threeE 1 * threeG 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [threeG, threeE, Matrix.mul_apply, Fin.sum_univ_three] at this

/-- The matrices `threeE` are not zero. -/
theorem threeE_ne_zero (i : Fin 2) : threeE i ≠ 0 := by
  intro h
  fin_cases i
  · have := congrFun (congrFun h 0) 1
    simp [threeE] at this
  · have := congrFun (congrFun h 1) 0
    simp [threeE] at this

/-- Three unipotent matrices: the first two are the standard generators of the image of the
braid group on three strands in the integral special linear group, and the third is the
conjugate of the first by the second. -/
def unipotent : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 1; 0, 1], !![1, 0; -1, 1], !![2, 1; -1, 0]]

/-- The inverses of the matrices `unipotent`. -/
def unipotentInv : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, -1; 0, 1], !![1, 0; 1, 1], !![0, -1; 1, 2]]

/-- The matrices `unipotentInv` are right inverses of the matrices `unipotent`. -/
theorem unipotent_mul_inv (i : Fin 3) : unipotent i * unipotentInv i = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [unipotent, unipotentInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices `unipotentInv` are left inverses of the matrices `unipotent`. -/
theorem unipotentInv_mul (i : Fin 3) : unipotentInv i * unipotent i = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [unipotent, unipotentInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- A unipotent matrix of size two and its inverse add up to twice the identity. -/
theorem unipotent_add_inv (i : Fin 3) : unipotent i + unipotentInv i = (2 : ℚ) • 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [unipotent, unipotentInv] <;> norm_num

/-- The square of each of the matrices `unipotent`. -/
theorem unipotent_mul_self (i : Fin 3) :
    unipotent i * unipotent i = (2 : ℚ) • unipotent i - 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Neighbours among the matrices `unipotent` satisfy the braid relation. -/
theorem unipotent_braid (i j : Fin 3) (h : Nat.dist i.val j.val = 1) :
    unipotent i * unipotent j * unipotent i = unipotent j * unipotent i * unipotent j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd h (by decide)
    | (ext r c; fin_cases r <;> fin_cases c <;>
        simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

/-- The first and the third of the matrices `unipotent` do not commute. -/
theorem unipotent_not_comm : unipotent 0 * unipotent 2 ≠ unipotent 2 * unipotent 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two] at this

end BMWAlgebraB.Models
