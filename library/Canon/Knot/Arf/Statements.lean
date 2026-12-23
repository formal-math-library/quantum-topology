/-
The Jones polynomial at the square root of minus one and the Arf invariant: statement.
-/
import Canon.Knot.Arf
import Canon.LinkPoly.Jones
import Canon.Diagram.Presents
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Jones polynomial at `t = i` and the Arf invariant

The formula of Murakami for the value of the Jones polynomial of a link at `t = i`, in terms of
the number of components of the link and of its Arf invariant.

The Jones polynomial is a Laurent polynomial in `t ^ (1 / 2)`, attached to every oriented diagram
of the link; the statement is made for all oriented diagrams of a link in the 3-sphere.  The Arf
invariant is read off the Seifert matrices of the links of `ℝ³`, the sphere minus a point, whose
images in the sphere are isotopic to the given link.
-/

open scoped Manifold

namespace LinkPoly

/-- Let `K` be an oriented link in the 3-sphere with `n ≥ 1` components, and let `V` be its Jones
polynomial, computed from any oriented diagram `(P, o)` of `K`; it is a Laurent polynomial in
`t ^ (1 / 2)`.  Let `v` be the value of `V` at `t = i`, where `t ^ (1 / 2) = exp (π i / 4)`.  The
Arf invariants of `K` are those of the links `L` of `ℝ³` whose image in the sphere is isotopic to
`K`.  If an element `e` of `ZMod 2` is one of them, then `v = (-√2) ^ (n - 1) * (-1) ^ e`.  If no
element of `ZMod 2` is one of them, then `v = 0`.

Catalogue: qt-thm-jones-polynomial-at-i-and-the-arf-invariant
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras [knots, stated via Lannes's result]; Murakami (1986), A recursive calculation of the Arf invariant of a link [links]. -/
theorem eval_jones_I {n : ℕ} (hn : 1 ≤ n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : ZMod 2),
        K.IsotopicB L.toSphere → Knot.IsArfInvariant L e →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
          (jones P o) = (-(Real.sqrt 2 : ℂ)) ^ (n - 1) * (-1) ^ e.val) ∧
      ((¬ ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : ZMod 2),
          K.IsotopicB L.toSphere ∧ Knot.IsArfInvariant L e) →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
          (jones P o) = 0) :=
  sorry

end LinkPoly
