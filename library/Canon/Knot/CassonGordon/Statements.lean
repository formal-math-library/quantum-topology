/-
Algebraically slice knots that are not slice.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Alexander.Module
import Canon.Knot.Complement
import Canon.Knot.DoubleTwist
import Canon.Knot.FigureEight
import Canon.Knot.SmallTwistKnots
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.SliceKnot
import Canon.TopManifold.SliceKnot
import Mathlib.Algebra.Group.Even
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Algebraically slice knots that are not slice

Statements of the theorems of Casson and Gordon that algebraically slice knots need not be
slice.  The twist knot `K_n` is the knot bounded by the surface of genus one made of a disc and
two bands with one clasp, one band with one full twist and the other with `n`, with Seifert
matrix with rows `-1, 1` and `0, n`; it is the double twist knot `J(-2, 2 n)`, so that `K_0` is
the unknot, `K_1` the figure-eight knot, `K_{-1}` the right-handed trefoil and `K_2` the knot
`6_1`.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Existence of algebraically slice knots that are not slice.**  Some knot of the 3-sphere is
algebraically slice and bounds no smooth disc properly embedded in the 4-ball.

Catalogue: qt-thm-w-existence-of-algebraically-slice-knots-that-are
First proved or stated (we believe): Casson–Gordon (1975), Cobordism of classical knots (Orsay notes). -/
theorem exists_isAlgebraicallySlice_not_isSlice :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsAlgebraicallySlice K ∧ ¬ IsSlice K := sorry

/-- **Algebraically slice twist knots that are slice.**  The twist knot `K_n = J(-2, 2 n)` is the
unknot, the figure-eight knot, a trefoil or the knot `6_1` for `n = 0, 1, -1, 2`; the matrix
with rows `-1, 1` and `0, n` is a Seifert matrix of it, and
`n t² - (2 n + 1) t + n` is an Alexander polynomial of it.  It is algebraically slice exactly when
`4 n + 1` is a square, equivalently when `n = k (k + 1)` for a natural number `k`; such a knot
that bounds a locally flat disc in the 4-ball has `n = 0` or `n = 2`, that is, it is the unknot
or the knot `6_1`.

Convention: the knot bounded by a disc and two bands with one clasp, one band with one full twist and one with `n`, with Seifert matrix of rows `-1, 1` and `0, n`, is read as `J(-2, 2 n)`.

Catalogue: qt-thm-w-algebraically-slice-twist-knots-other-than-the-u
First proved or stated (we believe): Casson, Gordon (1975), Cobordism of classical knots [Orsay notes]; Levine (1969), Invariants of knot cobordism; Freedman, Quinn (1990), Topology of 4-manifolds. -/
theorem eq_zero_or_two_of_isTopologicallySliceKnot_twistKnot (n : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsDoubleTwist (-2) (2 * n) K) :
    IsSphereSeifertMatrix K !![-1, 1; 0, n] ∧
    ((n = 0 → K.IsotopicB unknot.toSphere) ∧ (n = 1 → K.IsotopicB figureEight.toSphere) ∧
      (n = -1 → K.IsotopicB rightTrefoil.toSphere ∨ K.IsotopicB leftTrefoil.toSphere) ∧
      (n = 2 → IsSixOne K)) ∧
    Alexander.IsAlexanderPolynomial ↥K.complement
      (LaurentPolynomial.C n * LaurentPolynomial.T 2 -
        LaurentPolynomial.C (2 * n + 1) * LaurentPolynomial.T 1 + LaurentPolynomial.C n) ∧
    (IsAlgebraicallySlice K ↔ IsSquare (4 * n + 1)) ∧
    (IsSquare (4 * n + 1) ↔ ∃ k : ℕ, n = (k : ℤ) * (k + 1)) ∧
    (IsAlgebraicallySlice K → TopManifold.IsTopologicallySliceKnot K.carrier →
      (n = 0 ∨ n = 2) ∧ (K.IsotopicB unknot.toSphere ∨ IsSixOne K)) := sorry

end Knot
