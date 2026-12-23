/-
Statement: the hat complex is invariant under isotopies of the circles.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves

/-!
# Invariance of the hat complex under isotopy

Two admissible diagrams on one Riemann surface that differ by isotopies of the two families of
circles away from the marked points have equivalent hat complexes.
-/

namespace FloerAnalysis

/-- Let `D` and `D'` be admissible pointed diagrams on one Riemann surface, with the same
basepoints `w` and the same finite set `z` of further points off the circles, whose lower circles
differ by a smooth isotopy through disjoint circles that avoids all these points, and likewise
their upper circles.  For any data for nearly symmetric structures on the two diagrams and
generic paths of such structures, their hat complexes are equivalent: chain homotopy equivalent
with the relative Maslov gradings kept, and filtered so whenever `z` filters one of them.

Catalogue: qt-thm-w-step-floer-isotopy-invariance
Convention: the same surface is taken up to a biholomorphism carrying `w` and `z` to the points of the other diagram; each diagram has data and generic paths of its own. -/
theorem isotopy_invariance (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hIsotopic : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreEquivalentForGenericPaths data ∅ data' ∅ ∧
      (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
        AreEquivalentForGenericPaths data z data' z') :=
  sorry

end FloerAnalysis
