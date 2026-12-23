/-
The Jones polynomial of a knot as a sum over the states of a Gauss diagram: statement.
-/
import Canon.GaussDiagram.States
import Canon.Virtual.GaussDiagramOf
import Canon.Diagram.Presents
import Canon.LinkPoly.Jones

/-!
# The Jones polynomial via Gauss diagrams

The Jones polynomial of a knot is computed from a Gauss diagram of the knot by a sum over the
states of the diagram, each state contributing a power of `t ^ (1 / 4)` given by its weight and a
power of `-t ^ (-1 / 2) - t ^ (1 / 2)` given by the number of closed curves of its doubling.
-/

open scoped Manifold

namespace GaussDiagramB

/-- Let `K` be a knot in `ℝ³` and `G` a Gauss diagram of a plane diagram `D` of `K`, with writhe
`w`, the sum of the signs of its arrows.  Let `V` be the Jones polynomial of `K`, computed from
any oriented diagram `(P, o)` of `K`; it is a Laurent polynomial in `t ^ (1 / 2)`, and the unknot
has `V = 1`.  Written in the variable `T = t ^ (1 / 4)`, that is after `t ^ (1 / 2)` is replaced
by `T ^ 2`, it equals `(-1) ^ w * T ^ (3 * w)` times the sum over all states `s` of `G` of
`T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`, where `p s` is the weight of the state and `|s|`
the number of closed curves obtained by doubling the chords of `G` as `s` prescribes.

Catalogue: qt-thm-jones-polynomial-via-gauss-diagrams
First proved or stated (we believe): Zulli (1995), A matrix for computing the Jones polynomial of a knot. -/
theorem jones_eq_sum_states
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1) (hD : D.IsDiagramOf K)
    (hG : D.HasGaussDiagram G) (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOf o K) :
    LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (LaurentPolynomial.isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (LaurentPolynomial.T (3 * G.writhe) *
        ∑ s : G.State, LaurentPolynomial.T (-G.stateWeight s) *
          (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^ (G.stateCircles s - 1)) :=
  sorry

end GaussDiagramB
