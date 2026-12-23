/-
The Jones polynomial at minus one and the determinant of a link: statement.
-/
import Canon.Knot.Determinant
import Canon.LinkPoly.Jones
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.Diagram.Presents
import Mathlib.Analysis.Complex.Basic

/-!
# The Jones polynomial at `t = -1` and the determinant

The absolute value of the Jones polynomial of a link at `t = -1` is the determinant of the link,
which is also the absolute value of its Alexander polynomial at `t = -1`.

The Jones polynomial and the Alexander polynomial in Conway's normalisation are Laurent
polynomials in `t ^ (1 / 2)`, attached to every oriented diagram of the link; the statement is
made for all oriented diagrams of a link in the 3-sphere.  The determinant is read off the Seifert
matrices of the links of `ℝ³`, the sphere minus a point, whose images in the sphere are isotopic
to the given link: the statement says that there is such a number and that each of them is the
absolute value of both polynomials at `t = -1`.  The link is assumed to have at least one
component, so that no value is attached to the empty diagram.
-/

open scoped Manifold

namespace LinkPoly

/-- Let `K` be an oriented link in the 3-sphere with `n ≥ 1` components.  Let `V` be
its Jones polynomial and `Δ` its Alexander polynomial in Conway's normalisation, both computed
from any oriented diagram `(P, o)` of `K`; they are Laurent polynomials in `t ^ (1 / 2)`.  Let `v`
and `δ` be their values at `t = -1`, where `t ^ (1 / 2)` is either square root `x` of `-1`.  The
determinants of `K` are those of the links `L` of `ℝ³` whose image in the sphere is isotopic to
`K`: the numbers `d = |det (A + Aᵀ)|` for the Seifert matrices `A` of such links `L`.  Then `K`
has a determinant, and every determinant `d` of `K` is the absolute value of `v`, and also the
absolute value of `δ`.

The link without components is left out, so neither `V(∅)` nor `Δ(∅)` is used.

Catalogue: qt-thm-newst-067
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras. -/
theorem norm_eval_jones_neg_one_eq_determinant {n : ℕ} (hn : 0 < n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ),
        K.IsotopicB L.toSphere ∧ Knot.IsDeterminant L d) ∧
      ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ),
        K.IsotopicB L.toSphere → Knot.IsDeterminant L d →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ = d ∧
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (symmetrizedAlexander P o)‖ = d :=
  sorry

end LinkPoly
