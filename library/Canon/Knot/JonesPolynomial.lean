/-
The Jones polynomial of an oriented link in `ℝ³`.
-/
import Canon.Diagram.Presents
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.ExistsCode

/-!
# The Jones polynomial of a link

The Jones polynomial of an oriented link is read off a diagram of the link: with `w` the writhe
of the diagram and `⟨D⟩` its Kauffman bracket it is `(-A ^ 2 - A ^ (-2))⁻¹ (-A ^ 3) ^ (-w) ⟨D⟩`,
rewritten in `t ^ (1 / 2) = A ^ (-2)`.  The polynomial of a diagram is `LinkPoly.jones`; here it
becomes a function of the link.

## Main definitions

* `Knot.Link.jonesPolynomial`: the Jones polynomial of a parametrized link in `ℝ³`, a Laurent
  polynomial over `ℤ` in the variable `t ^ (1 / 2)`.
-/

open scoped Manifold

open LaurentPolynomial

namespace Knot

namespace Link

/-- The Jones polynomial `V_L` of an oriented link `L` in `ℝ³`, a Laurent polynomial with integer
coefficients in the variable `t ^ (1 / 2)`: the Jones polynomial `LinkPoly.jones D o` of an
oriented diagram `(D, o)` of `L`.  Every link has an oriented diagram
(`Diagram.PD.exists_isDiagramOf_link`), and the one used here is a diagram that this theorem
provides.

See more: standard textbooks
Convention: the variable T of the Laurent polynomial stands for t ^ (1 / 2) = A ^ (-2); links are parametrized links in ℝ³, directed by their parametrization, with numbered components; the number of components may be zero, and the empty link, which the source does not consider, gets the value 1 of the empty diagram. -/
noncomputable def jonesPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ℤ[T;T⁻¹] :=
  LinkPoly.jones (Diagram.PD.exists_isDiagramOf_link L).choose
    (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose

end Link

end Knot
