/-
The genus of the surface of Seifert's algorithm, for every alternating diagram of a knot:
statement.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Diagram.Alternating
import Canon.Knot.LinkGenus
import Canon.Knot.SeifertAlexander
import Canon.StandardForms.AlexanderBreadth

/-!
# Seifert's algorithm on an alternating diagram of a knot: statement

* `FurtherTheorems.CrowellMurasugi.isOfType_genus_and_breadth_of_isAlternating`: the surface which
  Seifert's algorithm builds from an alternating diagram of a knot, reduced or not, has the genus
  of the knot, and this is half the breadth of the Alexander polynomial.
-/

open scoped Manifold LaurentPolynomial

namespace FurtherTheorems.CrowellMurasugi

open Knot StandardForms.AlexanderBreadth

/-- **Seifert's algorithm on any alternating diagram gives a surface of least genus.**  Let `K` be
an oriented knot and `(D, o)` an alternating diagram of it, which may have nugatory crossings.
Seifert's algorithm builds a surface from `(D, o)`, and every surface `F` that it builds is of
genus `g(K)`, the least genus of a Seifert surface of `K`.  The knot has a Seifert matrix, and for
each of its Seifert matrices `V` the breadth of the Alexander polynomial `det (V - t Vᵀ)` is
`2 g(K)`.

Catalogue: qt-thm-w-part-crowell-murasugi-alternating-genus-1 -/
theorem isOfType_genus_and_breadth_of_isAlternating
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o K) (ha : D.IsAlternating) :
    (∃ F, IsSeifertAlgorithmSurface D o K F) ∧
      (∀ F, IsSeifertAlgorithmSurface D o K F → Surface.IsOfType F K.genus 1 0) ∧
      (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K V →
        LaurentPolynomial.breadth V.seifertAlexander = ((2 * K.genus : ℕ) : WithBot ℕ) :=
  sorry

end FurtherTheorems.CrowellMurasugi
