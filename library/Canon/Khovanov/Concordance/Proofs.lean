import Canon.Khovanov.Concordance.Statements
import Canon.Lemmas.Lee.ConcordanceInvariance
import Canon.Lemmas.Lee.ConnectSumKnot

/-!
# Rasmussen's invariant on the concordance group

Rasmussen's invariant as a homomorphism of the concordance group: proof.
-/

open scoped Manifold

namespace KhovanovB

/-- **Rasmussen's invariant is a concordance homomorphism.**  Concordant knots of the 3-sphere
have the same invariant `s`, read off any of their oriented diagrams, and the invariant of a
connected sum of two knots is the sum of their invariants.

Route: the source deduces the invariance under concordance from Theorem 1 (a slice knot has
invariant zero), Proposition 3.9 (the mirror image) and Proposition 3.11 (the connected sum),
applied to the slice knot which is the sum of the first knot and the mirror image of the second,
and the homomorphism property from Propositions 3.9 and 3.11.  Proposition 3.11 is
`KhovanovB.rasmussenS_of_isSphereConnectedSum`.  Departure: Theorem 1 and Proposition 3.9 are not
used.  The invariance is `KhovanovB.rasmussenS_eq_of_concordant`, obtained by the argument of the
source's proof of Theorem 1 (Section 4) for the annulus of the concordance itself.  The
concordance is put in general position and read as a movie of plane diagrams: chains of
Reidemeister moves, births, deaths and saddles, whose surface is connected and has Euler
characteristic zero (`Knot.Concordant.exists_planeMovie_sphere`).  The movie is followed on
codes with labelled components (`Diagram.PlaneDiagram.IsCodeOf.trackedChain`,
`Diagram.PlaneDiagram.IsBirthIn.exists_isLabelledStep`,
`Diagram.PlaneDiagram.IsSaddleIn.exists_isLabelledStep`).  Each step induces a map of Lee
homology which shifts the filtration by the degree of Section 4.2
(`KhovanovB.exists_linearMap_of_isMovieStep`).  Departure: in place of the sum over permissible
orientations in the proof of Proposition 4.1, the matrix of the map of a step in the canonical
generators is shown to be non-zero exactly at the pairs of generators that differ alike on the
components which the step joins, and the map is chosen non-zero at a given pair of canonical
generators on the oriented states of its two diagrams, after exchanges of the two colours on
connected pieces of a diagram (`KhovanovB.exists_linearEquiv_leeCanonical_of_state_eq`).  For a
connected surface between two knot diagrams the composite of such maps sends a canonical
generator of the first diagram to a non-zero multiple of a canonical generator of the last, so
the least filtration grading of the last diagram is at least that of the first plus the Euler
characteristic of the surface (`KhovanovB.sMin_add_le_of_exactPatterns`), which takes the place
of Corollary 4.2.  Hence the invariant does not decrease along the movie of the annulus
(`KhovanovB.rasmussenS_le_of_planeMovie`, the case of Euler characteristic zero of
`KhovanovB.rasmussenS_add_euler_le_of_planeMovie`).  The concordance read backwards gives the
other inequality, and the invariant does not depend on the diagram
(`KhovanovB.rasmussenS_eq_of_isDiagramOfSphere`). -/
theorem rasmussenS_concordance_homomorphism_proved :
    (∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K' → Knot.Concordant K K' →
        rasmussenS D o = rasmussenS D' o') ∧
      ∀ (K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Knot.IsSphereConnectedSum K₁ K₂ K →
        ∀ (D₁ D₂ D : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation)
          (o : D.Orientation),
          D₁.IsDiagramOfSphere o₁ K₁ → D₂.IsDiagramOfSphere o₂ K₂ → D.IsDiagramOfSphere o K →
          rasmussenS D o = rasmussenS D₁ o₁ + rasmussenS D₂ o₂ :=
  ⟨fun _ _ _ _ _ _ hD hD' h => rasmussenS_eq_of_concordant h hD hD',
    fun _ _ _ hK _ _ _ _ _ _ hD₁ hD₂ hD => rasmussenS_of_isSphereConnectedSum hK hD₁ hD₂ hD⟩

end KhovanovB
