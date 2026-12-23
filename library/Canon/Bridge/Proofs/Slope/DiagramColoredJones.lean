import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.Slope.StateSurface
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance

/-!
# Coloured Jones polynomials of diagrams of knots in the 3-sphere

A diagram of a knot of the 3-sphere has the coloured Jones polynomials of every code of the other
part of the library of a knot of space isotopic to it, so the extreme degrees may be computed from either.

## Main results

* `Diagram.PD.IsDiagramOfSphere.coloredJones_eq`.
-/

noncomputable section

open scoped Manifold

namespace Diagram.PD.IsDiagramOfSphere

open LinkPoly

variable {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A diagram of a knot has the coloured Jones polynomials of every code of the other part of the library of
a knot of space isotopic to it. -/
theorem coloredJones_eq (h : P.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere)
    {E : Canon.LinkDiagram} (hE : E.Represents L.toPeriodOne) (n : ℕ) :
    coloredJones P o n = E.coloredJones n := by
  obtain ⟨L', hL', hrep⟩ := isDiagramOfSphere_iff_represents.1 h
  have hLL : L.IsotopicB L' := Knot.Link.isotopic_toSphere_iff.1 (hL.symm.trans hL')
  rw [← coloredJones_toLinkDiagram P o h.card_component n]
  exact Canon.LinkDiagram.coloredJones_eq_of_isIsotopic hrep hE
    (Knot.Link.isIsotopic_toPeriodOne hLL).symm (hrep.isKnotDiagram_iff.2 rfl) n

end Diagram.PD.IsDiagramOfSphere

end
