/-
The Jones polynomial of a knot as a sum over the states of a Gauss diagram: proof.
-/
import Canon.GaussDiagram.States.Statements
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.GaussDiagram.StateSum
import Canon.Lemmas.LinkPoly.JonesLink

/-!
# The Jones polynomial via Gauss diagrams: proof

The state sum of a Gauss diagram of a knot is the Kauffman state sum of a code of the same plane
diagram, and the Jones polynomial does not depend on the diagram of the knot.
-/

open scoped Manifold

attribute [local instance 2000] chartedSpaceSelf

namespace GaussDiagramB

/- The ambient space `ℝ³` is a manifold by its identity chart, as in the statement's file. -/
attribute [local instance 2000] chartedSpaceSelf

/-- The Jones polynomial of a knot `K`, computed from any oriented diagram `(P, o)` of `K` and
written in the variable `T = t ^ (1 / 4)`, is `(-1) ^ w * T ^ (3 * w)` times the sum over the
states `s` of a Gauss diagram `G` of `K` of `T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`, where
`w` is the writhe of `G`, `p s` the weight of the state and `|s|` the number of closed curves of
the doubling that `s` prescribes.

Route: the source obtains the formula by rewriting, in terms of the Gauss diagram, the Kauffman
bracket state sum of its Section 2.4 for the plane diagram that `G` describes, the Jones
polynomial being an invariant of the knot; the proof here follows the same two steps. First the
plane diagram `D` has an oriented code `(P₀, o₀)` (`Diagram.PD.exists_presents`), and for this
code the formula is the Kauffman state sum term by term
(`GaussDiagramB.jones_eq_sum_states_of_presents`): the crossings of the code and the arrows of
`G` are both read off the double points of `D` (`GaussDiagramB.exists_gaussReadOff`), such a
reading is unique up to relabelling (`Reidemeister.GaussReadOff.exists_equiv`), the signs agree,
a state of `G` is the choice of splittings that differs from the oriented one exactly at the
arrows where the state is `-1`, and the circles of a splitting are the closed curves of the
doubling (`GaussDiagramB.numCircles_eq_stateCircles`). Second the given diagram `(P, o)` and
`(P₀, o₀)` are oriented diagrams of the same knot, so they have the same Jones polynomial
(`LinkPoly.jones_eq_of_isDiagramOf`): they are joined by oriented Reidemeister moves
(`Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`, the hard direction of Reidemeister's
theorem), under which the Jones polynomial is unchanged
(`LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`). Departure: the source states the
formula with the Jones polynomial of the knot and leaves the invariance implicit; here it is
spelled out because the polynomial is computed from an arbitrary diagram `(P, o)` of `K`. -/
theorem jones_eq_sum_states_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1) (hD : D.IsDiagramOf K)
    (hG : D.HasGaussDiagram G) (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOf o K) :
    LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (LaurentPolynomial.isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (LaurentPolynomial.T (3 * G.writhe) *
        ∑ s : G.State, LaurentPolynomial.T (-G.stateWeight s) *
          (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^ (G.stateCircles s - 1)) := by
  obtain ⟨L, hKL, hL⟩ := hD
  obtain ⟨P₀, o₀, hP₀⟩ := Diagram.PD.exists_presents D
  have h₀ : P₀.IsDiagramOf o₀ K := ⟨D, hP₀, L, hKL, hL⟩
  rw [LinkPoly.jones_eq_of_isDiagramOf hP h₀]
  exact jones_eq_sum_states_of_presents hG hL hP₀

end GaussDiagramB
