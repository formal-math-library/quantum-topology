/-
Diagrams of topologically equivalent smooth links.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Diagram.Presents
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem

/-!
# Diagrams of topologically equivalent smooth links

The unoriented diagrams of two smooth links of the 3-sphere, one carried onto the other by an
orientation-preserving homeomorphism of the sphere, are Reidemeister equivalent.

Route: the links are isotopic up to the order and the directions of their components
(`Knot.Link.unorientedEquivalent_of_orientationPreservingEquivalent`), and the Reidemeister
theorem applies.

## Main results

* `Knot.Link.reidemeisterEquiv_toUnoriented_of_orientationPreservingEquivalent`
-/

open scoped Manifold
open Metric

namespace Knot.Link

variable {n n' : ℕ}

/-- **Diagrams of topologically equivalent smooth links are Reidemeister equivalent** as
unoriented diagrams. -/
theorem reidemeisterEquiv_toUnoriented_of_orientationPreservingEquivalent
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (h : OrientationPreservingEquivalent L.carrier L'.carrier)
    {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o L) (hP' : P'.IsDiagramOfSphere o' L') :
    P.toUnoriented.ReidemeisterEquiv P'.toUnoriented := by
  obtain rfl := eq_of_orientationPreservingEquivalent L L' h
  obtain ⟨K, hK, hd⟩ := hP
  obtain ⟨K', hK', hd'⟩ := hP'
  have hu : K.toSphere.UnorientedEquivalent K'.toSphere :=
    (hK.symm.equivalent.unorientedEquivalent.trans
      (unorientedEquivalent_of_orientationPreservingEquivalent L L' h)).trans
        hK'.equivalent.unorientedEquivalent
  exact (hd.represents_toUnoriented (Canon.UnorientedDiagram.isIso_refl _)).reidemeisterEquiv
    (hd'.represents_toUnoriented (Canon.UnorientedDiagram.isIso_refl _))
    (isIsotopicUnoriented_toPeriodOne_iff.2 (unorientedEquivalent_toSphere_iff.1 hu))

end Knot.Link
