import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Families of elements indexed by the pairs among three strands

Three elements `x`, `y`, `z` of a ring, attached to the pairs `{0, 1}`, `{1, 2}`, `{0, 2}` of
strands among three. If `x` and `y` commute with `x + y + z`, then each of the three commutes
with the sum of the other two, which is the horizontal four-term relation on three strands.
Such families give the algebra maps out of the algebra of horizontal chord diagrams on three
strands; the file also provides two matrices that do not commute, for the families of the
form `x`, `y`, `-x - y`.
-/

namespace ChordDiagram

section Family

variable {B : Type*}

/-- The family with the value `x` at the pair of strands `0, 1`, the value `y` at the pair
`1, 2` and the value `z` at the pair `0, 2`, in either order. -/
def threeStrandFamily (x y z : B) (i j : Fin 3) : B :=
  if i.val + j.val = 1 then x else if i.val + j.val = 3 then y else z

/-- The value at a pair of strands does not depend on the order of the two strands. -/
theorem threeStrandFamily_comm (x y z : B) (i j : Fin 3) :
    threeStrandFamily x y z i j = threeStrandFamily x y z j i := by
  rw [threeStrandFamily, threeStrandFamily, Nat.add_comm]

/-- The value at the pair of strands `0, 1`. -/
@[simp]
theorem threeStrandFamily_zero_one (x y z : B) : threeStrandFamily x y z 0 1 = x :=
  rfl

/-- The value at the pair of strands `1, 2`. -/
@[simp]
theorem threeStrandFamily_one_two (x y z : B) : threeStrandFamily x y z 1 2 = y :=
  rfl

/-- The value at the pair of strands `0, 2`. -/
@[simp]
theorem threeStrandFamily_zero_two (x y z : B) : threeStrandFamily x y z 0 2 = z :=
  rfl

variable [Ring B]

/-- For distinct strands `i`, `j`, `l`, the values at the pairs `i, l` and `j, l` add up to
`x + y + z` minus the value at the pair `i, j`. -/
theorem threeStrandFamily_add (x y z : B) (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    threeStrandFamily x y z i l + threeStrandFamily x y z j l =
      x + y + z - threeStrandFamily x y z i j := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | (simp [threeStrandFamily]; try abel)

/-- The horizontal four-term relation: if `x` and `y` commute with `x + y + z`, the value at
the pair `i, j` commutes with the sum of the values at the pairs `i, l` and `j, l`. -/
theorem threeStrandFamily_mul_add {x y z : B} (hx : Commute x (x + y + z))
    (hy : Commute y (x + y + z)) (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    threeStrandFamily x y z i j * (threeStrandFamily x y z i l + threeStrandFamily x y z j l) =
      (threeStrandFamily x y z i l + threeStrandFamily x y z j l) *
        threeStrandFamily x y z i j := by
  have hz : Commute z (x + y + z) := by
    have h1 : Commute (x + y + z - x - y) (x + y + z) :=
      ((Commute.refl (x + y + z)).sub_left hx).sub_left hy
    have h2 : x + y + z - x - y = z := by abel
    rwa [h2] at h1
  have h : Commute (threeStrandFamily x y z i j) (x + y + z) := by
    rw [threeStrandFamily]
    split_ifs
    exacts [hx, hy, hz]
  rw [threeStrandFamily_add x y z i j l hij hil hjl]
  exact (h.sub_right (Commute.refl _)).eq

end Family

/-- There are no four distinct strands among three. -/
theorem not_four_distinct_fin_three (i j l m : Fin 3) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) : False := by
  rw [Ne, Fin.ext_iff] at hij hlm hil him hjl hjm
  omega

/-- The matrix units `E₀₁` and `E₁₀` do not commute. -/
theorem single_mul_single_ne (k : Type*) [Ring k] [Nontrivial k] :
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) k) * Matrix.single 1 0 1 ≠
      Matrix.single 1 0 1 * Matrix.single 0 1 1 := by
  intro h
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at h
  have h2 := congrFun (congrFun h 0) 0
  simp at h2

/-- For the matrix units `E₀₁`, `E₁₀` and `G = -E₀₁ - E₁₀` the products `G * E₁₀ * E₀₁` and
`E₁₀ * E₀₁ * G` are different. -/
theorem single_mul_single_mul_single_ne (k : Type*) [Ring k] [Nontrivial k] :
    (-Matrix.single 0 1 1 - Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) k) *
        Matrix.single 1 0 1 * Matrix.single 0 1 1 ≠
      Matrix.single 1 0 1 * Matrix.single 0 1 1 *
        (-Matrix.single 0 1 1 - Matrix.single 1 0 1) := by
  intro h
  have h2 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at h2

end ChordDiagram
