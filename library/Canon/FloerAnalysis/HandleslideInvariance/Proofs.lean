/-
Proof: the hat complex is invariant under handleslides.
-/
import Canon.FloerAnalysis.HandleslideInvariance.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem

/-!
# Invariance of the hat complex under handleslides: proof

A handleslide is compared with small translates in a quadruple: the triangle maps at the top
generators compose to a map with a triangular leading part, so they are filtered homotopy
equivalences.

## Main results

* `FloerAnalysis.handleslide_areHatEquivalentForGenericPaths`: the equivalence with partners of
  all filtrations, as users consume it.
* `FloerAnalysis.handleslide_invariance_proved`
-/

open Set

noncomputable section

namespace FloerAnalysis

/-- A handleslide gives equivalent hat complexes, each level having a partner. -/
theorem handleslide_areHatEquivalentForGenericPaths (D D' : PointedDiagram)
    (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hSlide : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  HS.areEquivalent_of_triangleFacts
    (fun M Δ u hadm hu hv => HS.holdsForGenericPaths_triangleFacts
      (triangles_and_associativity_proved M Δ u hu hadm hv).2.2)
    D D' z z' hz hD hD' hSlide data data'

/-- Proof of `handleslide_invariance`.

Route: Ozsváth–Szabó's: compose with small translates through triangle maps and the associativity
of `triangles_and_associativity`; the model counts are proved in the HS and ISO lemmas. -/
theorem handleslide_invariance_proved (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hSlide : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreEquivalentForGenericPaths data ∅ data' ∅ ∧
      (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
        AreEquivalentForGenericPaths data z data' z') :=
  (handleslide_areHatEquivalentForGenericPaths D D' z z' hz hD hD' hSlide data data').invariance

end FloerAnalysis

end
