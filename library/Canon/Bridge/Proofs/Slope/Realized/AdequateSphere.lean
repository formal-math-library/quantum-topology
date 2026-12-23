import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Slope.Realized.Adequate
import Canon.Diagram.Adequate

/-!
# Adequate knots of the 3-sphere are realised

A knot of space isotopic in the 3-sphere to a knot with an adequate diagram is realised in every
tube about it.

## Main results

* `Diagram.PD.IsDiagramOfSphere.isRealizedEverywhere`
-/

noncomputable section

open scoped Manifold

namespace Diagram.PD

/-- A knot with an adequate diagram is realised in every tube about each knot of space isotopic
to it. -/
theorem IsDiagramOfSphere.isRealizedEverywhere {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (hP : P.IsAdequate)
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : K.IsotopicB k.toSphere) : k.toPeriodOneKnot.IsRealizedEverywhere := by
  obtain ⟨L, hL, L', hL', hproj⟩ := isDiagramOfSphere_iff_represents.1 h
  exact Canon.Knot.isRealizedEverywhere_of_isAdequate
    (D := P.toLinkDiagram o) ⟨L', (Knot.Link.isIsotopic_toPeriodOne
      (Knot.Link.isotopic_toSphere_iff.1 (hk.symm.trans hL))).trans hL', hproj⟩
    ((isAAdequate_toLinkDiagram_iff P o).2 hP.1) ((isBAdequate_toLinkDiagram_iff P o).2 hP.2)

end Diagram.PD

end
