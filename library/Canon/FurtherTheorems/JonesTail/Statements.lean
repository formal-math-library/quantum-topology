/-
The rate at which the coloured Jones polynomials of an A-adequate link become stable: statement.
-/
import Canon.Knot.AAdequate
import Canon.FurtherTheorems.JonesTail

/-!
# The tail of an `A`-adequate link: statement

* `FurtherTheorems.JonesTail.firstCoeffsAgree_coloredJonesSeries_of_isAAdequate`: the coloured Jones
  polynomials of colours `N` and `N + 1` of an `A`-adequate link have the same first `N`
  coefficients, up to sign (Armond).
-/

open scoped Manifold

namespace FurtherTheorems.JonesTail

/-- **The coefficients of the coloured Jones polynomials of an `A`-adequate link become stable**
(Armond).  Let `L` be an `A`-adequate link and `J_{L,N}(q)` its normalised coloured Jones polynomial,
read on any diagram of `L`.  Then `J_{L,N} ≐_N J_{L,N+1}` for every `N ≥ 1`: the first `N`
coefficients of the two agree up to sign.  So the tail of `L` exists, and is the only one with a
positive constant term; and for `N ≥ i` the first `i` coefficients of `J_{L,N}` do not depend on `N`,
up to sign.

Catalogue: qt-thm-w-part-coloured-jones-stability-1

See more: armond-head-tail-conjecture p.2
Convention: a link in the 3-sphere is given as a link in `ℝ³`. -/
theorem firstCoeffsAgree_coloredJonesSeries_of_isAAdequate {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsAAdequate) :
    (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ N : ℕ, 1 ≤ N →
      FirstCoeffsAgree N (coloredJonesSeries D o N) (coloredJonesSeries D o (N + 1))) ∧
    (∃! T : PowerSeries ℚ, 0 < PowerSeries.constantCoeff T ∧ IsTail L T) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ i N : ℕ, 1 ≤ i → i ≤ N →
      FirstCoeffsAgree i (coloredJonesSeries D o i) (coloredJonesSeries D o N) :=
  sorry

end FurtherTheorems.JonesTail
