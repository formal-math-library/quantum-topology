import Canon.LinearAlgebra.Matrix.CartanMatrix
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Cartan counterparts and Cartan matrices of finite type

The Cartan counterpart of an integer square matrix, the Cartan matrices of finite type, and the
relation of having the same Cartan–Killing type.

## Main definitions

* `Matrix.cartanCounterpart`: the matrix `A(B)`.
* `Matrix.IsFiniteTypeCartan`: a generalized Cartan matrix with all principal minors positive.
* `Matrix.SameCartanKillingType`: two Cartan matrices differ by a renumbering of their indices.
-/

namespace Matrix

variable {I J : Type*}

/-- The **Cartan counterpart** `A(B)` of an integer square matrix `B`: the matrix of the same size
with `2` on the diagonal and `-|b_ij|` at every place `(i, j)` off the diagonal.

See more: fomin-zelevinsky-cluster-algebras-ii p.6
Convention: stated for every integer square matrix; it is a generalized Cartan matrix when `B` is sign-skew-symmetric, in particular when `B` is skew-symmetrizable. -/
def cartanCounterpart [DecidableEq I] (B : Matrix I I ℤ) : Matrix I I ℤ :=
  of fun i j => if i = j then 2 else -|B i j|

/-- `A`, a square matrix on a finite index set, is a **Cartan matrix of finite type**: a
generalized Cartan matrix (`Matrix.IsCartanMatrix`: `2` on the diagonal, non-positive entries off
it and a symmetric pattern of zeros) all of whose principal minors, the determinants of the
submatrices on a set of rows and the same set of columns, are positive.

See more: fomin-zelevinsky-cluster-algebras-i p.27
See more: standard textbooks
Convention: positivity of all principal minors is taken as the definition, root systems are not used; the index set is finite, and the empty matrix, of rank `0`, counts as one. -/
@[nolint unusedArguments]
def IsFiniteTypeCartan [Finite I] [DecidableEq I] (A : Matrix I I ℤ) : Prop :=
  A.IsCartanMatrix ∧
    ∀ s : Finset I, 0 < (A.submatrix (fun i : s => (i : I)) (fun i : s => (i : I))).det

/-- Two Cartan matrices are of the **same Cartan–Killing type** when one is obtained from the
other by a simultaneous renumbering of rows and columns: some bijection `e` of the index sets
carries the entry at `(i, j)` of `A` to the entry at `(e i, e j)` of `A'`.

See more: fomin-zelevinsky-cluster-algebras-ii p.6
Convention: stated for all integer square matrices, on two index sets. -/
def SameCartanKillingType (A : Matrix I I ℤ) (A' : Matrix J J ℤ) : Prop :=
  ∃ e : I ≃ J, reindex e e A = A'

end Matrix
