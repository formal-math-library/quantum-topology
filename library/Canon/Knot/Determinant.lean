/-
The determinant of an oriented link.
-/
import Canon.Knot.SeifertMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of a link

The determinant of an oriented link is read off a Seifert matrix `A` of the link: it is the
absolute value of the determinant of the symmetrised matrix `A + Aᵀ`.

## Main definitions

* `Knot.IsDeterminant L d`: the natural number `d` is a determinant of the link `L`, read off
  some Seifert matrix of `L`.

The auxiliary `Knot.IsDeterminant.seifertMatrixDeterminant A` is the number `|det (A + Aᵀ)|` of a
square integer matrix `A`.
-/

open scoped Manifold

namespace Knot

/-- The determinant of a square integer matrix `A`, read as a Seifert matrix: the absolute value
of the determinant of `A + Aᵀ`, a natural number. -/
def IsDeterminant.seifertMatrixDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) : ℕ :=
  (A + A.transpose).det.natAbs

/-- The natural number `d` is a **determinant** of the oriented link `L` in `ℝ³`: some Seifert
matrix `A` of `L` has `|det (A + Aᵀ)| = d`.  Here a Seifert matrix is the matrix of the Seifert
form of a connected Seifert surface of `L` in a basis of its first homology, and `Aᵀ` is the
transpose of `A`.  The value `0` is allowed.  A link with no component is allowed too: its
Seifert surfaces are the closed connected surfaces of `ℝ³`, with either unit normal field.

See more: standard textbooks
Convention: the link lies in `ℝ³`, the 3-sphere minus a point; the determinant is given in the form `|det (A + Aᵀ)|` for a Seifert matrix `A`; no Seifert matrix is chosen, the predicate holds for the number read off any of them. -/
def IsDeterminant {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ),
    IsSeifertMatrix L A ∧ IsDeterminant.seifertMatrixDeterminant A = d

end Knot
