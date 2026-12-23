import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The points `1 + ε X` of the general linear group over the dual numbers

* `GeneralLinearDual.points`: the functor of points `R ↦ GL n R` on commutative `k`-algebras.
* `GeneralLinearDual.tangent`: the point `1 + ε X` of `GL n k[ε]`, for a matrix `X` over `k`.
-/

open CategoryTheory TrivSqZeroExt

universe u

namespace GeneralLinearDual

variable (k : Type u) [CommRing k] (n : Type) [Fintype n] [DecidableEq n]

/-- The functor of points of `GL n` on commutative `k`-algebras. -/
noncomputable def points : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (GL n R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id R := by
    ext g
    simp
  map_comp f g := by
    ext a
    simp

variable {k n}

/-- The matrix `1 + ε X` over the dual numbers. -/
noncomputable def tangentMatrix (X : Matrix n n k) : Matrix n n (DualNumber k) :=
  Matrix.of fun i j => inl ((1 : Matrix n n k) i j) + inr (X i j)

omit [Fintype n] in
theorem fst_tangentMatrix (X : Matrix n n k) (i j : n) :
    (tangentMatrix X i j).fst = (1 : Matrix n n k) i j := by
  simp [tangentMatrix]

omit [Fintype n] in
theorem snd_tangentMatrix (X : Matrix n n k) (i j : n) : (tangentMatrix X i j).snd = X i j := by
  simp [tangentMatrix]

theorem tangentMatrix_mul_neg (X : Matrix n n k) :
    tangentMatrix X * tangentMatrix (-X) = 1 := by
  ext i j
  · simp only [Matrix.mul_apply, fst_sum, fst_mul, fst_tangentMatrix]
    rw [← Matrix.mul_apply, one_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · simp only [Matrix.mul_apply, snd_sum, snd_mul, fst_tangentMatrix, snd_tangentMatrix,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, one_mul, mul_one]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- The point `1 + ε X` of `GL n k[ε]`, with inverse `1 - ε X`. -/
noncomputable def tangent (X : Matrix n n k) : GL n (DualNumber k) :=
  ⟨tangentMatrix X, tangentMatrix (-X), tangentMatrix_mul_neg X,
    (by simpa using tangentMatrix_mul_neg (-X))⟩

/-- The point `1 + ε X` lies above the identity. -/
theorem map_fst_tangent (X : Matrix n n k) :
    (points k n).map (X := CommAlgCat.of k (DualNumber k)) (Y := CommAlgCat.of k k)
      (CommAlgCat.ofHom (fstHom k k k)) (tangent X) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  exact fst_tangentMatrix X i j

end GeneralLinearDual
