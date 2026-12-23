/-
The Alexander–Conway polynomial of an oriented link in `ℝ³` and its coefficients.
-/
import Canon.Diagram.Presents
import Canon.LinkPoly.Conway
import Canon.Lemmas.Diagram.ExistsCode

/-!
# The Alexander–Conway polynomial of a link

The Alexander–Conway polynomial `∇` is the invariant of oriented links with values in `ℤ[z]` that
is `1` on the unknot and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)`.  The polynomial of a diagram is
`LinkPoly.conway`; here it becomes a function of the link, read off any diagram of the link.

## Main definitions

* `Knot.Link.conwayPolynomial`: the Alexander–Conway polynomial of a parametrized link in `ℝ³`,
  a polynomial over `ℤ` in the variable `z`.
* `Knot.Link.conwayCoefficient`: the Conway coefficients `c_n` of a knot.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The Alexander–Conway polynomial `∇(L, z)` of an oriented link `L` in `ℝ³`, a polynomial with
integer coefficients whose variable `X` stands for `z`: the Conway polynomial
`LinkPoly.conway D o` of an oriented diagram `(D, o)` of `L`.  Every link has an oriented diagram
(`Diagram.PD.exists_isDiagramOf_link`), and the one used here is a diagram that this theorem
provides.

See more: cdm-vassiliev-book p.45
See more: gukov-a-polynomial p.46
Convention: ∇ is read off a diagram by the state sum LinkPoly.conway, a form equivalent to the definition by Conway's two relations, which it satisfies and which determine it; links are parametrized links in ℝ³ with numbered components; the empty link, outside the source, gets the value 1. -/
noncomputable def conwayPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Polynomial ℤ :=
  LinkPoly.conway (Diagram.PD.exists_isDiagramOf_link L).choose
    (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose

/-- The Conway coefficient `c_n(K)` of an oriented knot `K` in `ℝ³`: the coefficient of `z ^ n`
in the Conway polynomial of `K`, an integer.

See more: cdm-vassiliev-book p.46
See more: chmutov-duzhin-kontsevich-integral p.11 -/
noncomputable def conwayCoefficient (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) : ℤ :=
  K.conwayPolynomial.coeff n

end Link

end Knot
