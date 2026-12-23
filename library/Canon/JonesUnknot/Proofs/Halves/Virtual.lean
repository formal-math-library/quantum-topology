import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Diagram.Presents
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.VirtualCrossings
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.EquivalentDiagram

/-!
# Virtual diagrams with the least number of crossings

Moves of Gauss diagrams need not keep them planar.  If a knot has no diagram with fewer crossings,
then the Gauss diagram at the end is that of a plane diagram of the knot all the same.

## Main result

* `RefinedNotions.JonesUnknot.exists_isDiagramOfSphere_ofUnoriented`
-/

open Canon Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
  {o : P.Orientation} {G : GaussDiagram}

/-- A plane diagram that is equivalent to one of a knot is a diagram of this knot. -/
theorem isDiagramOfSphere_ofUnoriented (hK : P.IsDiagramOfSphere o K) {D : LinkDiagram}
    (hD : D.IsPlanar) (h : (P.toLinkDiagram o).ReidemeisterEquiv D) :
    (PD.ofUnoriented D.toUnorientedDiagram hD).IsDiagramOfSphere (PD.ofLinkOrientation D hD) K :=
  let ⟨L, hL, hPL⟩ := hK
  ⟨L, hL, PD.isDiagramOf_iff_represents.2
    ((VolumeConjecture.Expansion.SignedWord.represents_of_reidemeisterEquiv h
      (PD.isDiagramOf_iff_represents.1 hPL) hD).of_isIso
        (D.isIso_toLinkDiagram_ofUnoriented hD).symm)⟩

/-- **A virtual diagram with the least number of crossings is a plane one.**  Let `P` be a diagram
of the knot `K` with the least number of crossings.  A Gauss diagram without more arrows that is
virtually equivalent to that of `P` belongs to a plane diagram of `K`. -/
theorem exists_isDiagramOfSphere_ofUnoriented (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings)
    (hG : G.numArrows ≤ P.numCrossings)
    (h : (P.toLinkDiagram o).gaussDiagram.IsVirtuallyEquivalent G) :
    ∃ hp : G.toLinkDiagram.IsPlanar,
      (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp).IsDiagramOfSphere
        (PD.ofLinkOrientation G.toLinkDiagram hp) K := by
  rcases PassMove.isPlanar_or_exists_lt (P.toLinkDiagram_isPlanar o) h with
    ⟨hp, e⟩ | ⟨D, hD, hlt, e⟩
  · exact ⟨hp, isDiagramOfSphere_ofUnoriented hK hp e⟩
  · exact absurd (hmin _ _ (isDiagramOfSphere_ofUnoriented hK hD e)) (hlt.trans_le hG).not_ge

/-- No Gauss diagram that is virtually equivalent to a diagram of a knot with the least number of
crossings has fewer arrows. -/
theorem numCrossings_le_numArrows (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings)
    (h : (P.toLinkDiagram o).gaussDiagram.IsVirtuallyEquivalent G) :
    P.numCrossings ≤ G.numArrows := by
  by_contra! hlt
  obtain ⟨hp, hG⟩ := exists_isDiagramOfSphere_ofUnoriented hK hmin hlt.le h
  exact (hmin _ _ hG).not_gt hlt

end RefinedNotions.JonesUnknot
