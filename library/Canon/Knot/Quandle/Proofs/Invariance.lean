/-
Invariance of the fundamental quandle: proof.
-/
import Canon.Knot.Quandle.Proofs.Completeness
import Canon.Knot.Quandle.Proofs.SphereOrientation
import Canon.Knot.Quandle.Statements
import Canon.Lemmas.Knot.MirrorReflection

/-!
# Invariance of the fundamental quandle: proof

`Knot.fundamentalQuandle_isIsomorphic_of_homeomorphEquivalent_proved`: equivalent knots have
isomorphic fundamental quandles.
-/

open Metric Topology Manifold

namespace Knot

/-- **Equivalent knots have isomorphic fundamental quandles.**

Route: Joyce's coset description of the quandle is
`Knot.IsOrientedNeighbourhood.exists_augmentation`; an equivalence carries one neighbourhood to an
orientation-preserving tube of the other knot (`Knot.IsTube.exists_mulEquiv_of_homeomorph`).
Departures: that two tubes of one oriented knot have the same peripheral system, which the sources
take from the uniqueness of regular neighbourhoods, is read off
`Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved`; and Reidemeister moves, by
which Kamada sees the invariance of the quandle of a diagram, are not used, nor is the theorem of
Fenn and Rourke and of Joyce that this is the quandle of the knot. -/
theorem fundamentalQuandle_isIsomorphic_of_homeomorphEquivalent_proved
    (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_hk : IsTameCurve k)
    (_hk' : IsTameCurve k') (hkk' : HomeomorphEquivalent k k')
    (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k' ν')
    (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  obtain ⟨g, hg, hc⟩ := hkk'
  exact h.isIsomorphic_of_carriesOrientation h' g (h.preservesOrientation.homeomorph_comp hg) hc
    p p'

end Knot
