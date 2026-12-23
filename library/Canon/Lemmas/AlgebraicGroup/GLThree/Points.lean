/-
Points of `GL₃` as matrices.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Torus
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Points of `GL₃` as matrices

A point `g` of `GL₃` with values in a `k`-algebra `R` (`HopfAlgebra.Points k (GL3 k) R`) has the
matrix `toMatrix g` of its values on the coordinate functions `x i j`; points are multiplied as
their matrices are (`toMatrix` is a homomorphism of monoids) and a point is determined by its
matrix. The points of the root subgroup of the root `e_a - e_b` are the transvections
`1 + y E_{ab}` and the points of the torus are the diagonal matrices.

The section `Tits` computes in `GL₃(k)` the lifts
`s̄_α = x_α(1) x_{-α}(-1) x_α(1) = (0 1 0; -1 0 0; 0 0 1)` and `s̄_β = (1 0 0; 0 0 1; 0 -1 0)` of
the simple reflections, and the products `s̄_α s̄_β s̄_α = s̄_β s̄_α s̄_β = (0 0 1; 0 -1 0; 1 0 0)`
along the two reduced words of the longest element of the Weyl group, whose square is `1`.
The section `Positive` computes the products `x_α(t₁) x_β(t₂) x_α(t₃)` and
`x_β(s₁) x_α(s₂) x_β(s₃)` along the same two words.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples Matrix

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

/-- The matrix of a point of `GL₃`: its values on the coordinate functions. -/
def toMatrix : Points k (GL3 k) R →* Matrix (Fin 3) (Fin 3) R where
  toFun g := Matrix.of fun i j => g.val.ofConv (x i j)
  map_one' := by
    ext i j
    rw [Matrix.of_apply, one_val, Matrix.one_apply]
  map_mul' g g' := by
    ext i j
    rw [Matrix.of_apply, mul_val, Matrix.mul_apply]
    rfl

/-- The `(i, j)` entry of the matrix of a point `g` of `GL₃` is the value of `g` on the coordinate
function `x i j`. -/
theorem toMatrix_apply (g : Points k (GL3 k) R) (i j : Fin 3) :
    toMatrix g i j = g.val.ofConv (x i j) := rfl

/-- A point of `GL₃` is determined by its matrix. -/
theorem toMatrix_injective : Function.Injective (toMatrix (k := k) (R := R)) := fun _ _ h =>
  point_ext fun i j => congrFun (congrFun h i) j

/-- The points of the root subgroup of the root `e_a - e_b` of `GL₃` are the transvections
`1 + y E_{ab}`. -/
theorem toMatrix_rootPoint (r : Fin 6) (y : R) :
    toMatrix (rootPoint (rootHomGL3 k r) y) = Matrix.transvection (pos r).1 (pos r).2 y := by
  ext i j
  rw [toMatrix_apply, rootPoint_rootHomGL3_x]
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [elementary, pos, Matrix.transvection]

/-- The points of the diagonal torus of `GL₃` are the diagonal matrices. -/
theorem toMatrix_torusPoint (t : Multiplicative XG →* R) :
    toMatrix (torusPoint (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) t) =
      Matrix.diagonal fun a => t (Multiplicative.ofAdd (e a)) := by
  ext i j
  rw [toMatrix_apply, torusPoint_torusGL3_x, Matrix.diagonal_apply]

section Tits

/-- The lift `x_α(1) x_{-α}(-1) x_α(1)` of the simple reflection `s_α` in `GL₃`. -/
theorem toMatrix_lift_alpha :
    toMatrix (rootPoint (rootHomGL3 k 0) (1 : R) * rootPoint (rootHomGL3 k 3) (-1 : R) *
      rootPoint (rootHomGL3 k 0) (1 : R)) = !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
  simp only [map_mul, toMatrix_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pos, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.single_apply]

/-- The lift `x_β(1) x_{-β}(-1) x_β(1)` of the simple reflection `s_β` in `GL₃`. -/
theorem toMatrix_lift_beta :
    toMatrix (rootPoint (rootHomGL3 k 1) (1 : R) * rootPoint (rootHomGL3 k 4) (-1 : R) *
      rootPoint (rootHomGL3 k 1) (1 : R)) = !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
  simp only [map_mul, toMatrix_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pos, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.single_apply]

/-- The braid relation for the lifts of the simple reflections of `GL₃`: the products along the
two reduced words of the longest element are the same matrix. -/
theorem lift_aba_eq_lift_bab :
    (!![0, 1, 0; -1, 0, 0; 0, 0, 1] * !![1, 0, 0; 0, 0, 1; 0, -1, 0] *
        !![0, 1, 0; -1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] ∧
    (!![1, 0, 0; 0, 0, 1; 0, -1, 0] * !![0, 1, 0; -1, 0, 0; 0, 0, 1] *
        !![1, 0, 0; 0, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The lift of the longest element of the Weyl group of `GL₃` has square `1`. -/
theorem lift_longest_sq :
    (!![0, 0, 1; 0, -1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) R) ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

end Tits

section Positive

/-- The product `x_α(t₁) x_β(t₂) x_α(t₃)` in `GL₃`. -/
theorem toMatrix_prod_aba (t₁ t₂ t₃ : R) :
    toMatrix (rootPoint (rootHomGL3 k 0) t₁ * rootPoint (rootHomGL3 k 1) t₂ *
      rootPoint (rootHomGL3 k 0) t₃) = !![1, t₁ + t₃, t₁ * t₂; 0, 1, t₂; 0, 0, 1] := by
  simp only [map_mul, toMatrix_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pos, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.single_apply, add_comm]

/-- The product `x_β(s₁) x_α(s₂) x_β(s₃)` in `GL₃`. -/
theorem toMatrix_prod_bab (s₁ s₂ s₃ : R) :
    toMatrix (rootPoint (rootHomGL3 k 1) s₁ * rootPoint (rootHomGL3 k 0) s₂ *
      rootPoint (rootHomGL3 k 1) s₃) = !![1, s₂, s₂ * s₃; 0, 1, s₁ + s₃; 0, 0, 1] := by
  simp only [map_mul, toMatrix_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pos, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.single_apply, add_comm]

end Positive

end HopfAlgebra.GLThree
