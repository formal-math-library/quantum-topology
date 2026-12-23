/-
Statement: stabilisation keeps admissibility and the hat complex.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves

/-!
# Invariance of the hat complex under stabilisation

A stabilisation of an admissible diagram at any point off the circles and the marked points is
admissible and has an equivalent hat complex.
-/

namespace FloerAnalysis

/-- Let `z` be a finite set of points off the circles of the admissible pointed diagram `D`, and
let `D'` be a stabilisation of `D`: the connected sum, at a point off the circles, off `w` and off
`z`, with a torus carrying one new lower and one new upper circle that meet once.  Then `D'`
is admissible and, for any data for nearly symmetric structures on the two diagrams and generic
paths of such structures, the hat complexes of the two are equivalent: chain homotopy equivalent
with the relative Maslov gradings kept, and filtered so whenever `z` filters one of them.

Catalogue: qt-thm-w-step-floer-stabilisation-invariance
Convention: the point of the connected sum may lie in any region and the complex structure of the new surface is arbitrary; each diagram has data and generic paths of its own. -/
theorem stabilisation_invariance (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible)
    (hStab : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D'.IsAdmissible ∧
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreEquivalentForGenericPaths data ∅ data' ∅ ∧
          (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
            AreEquivalentForGenericPaths data z data' z') :=
  sorry

end FloerAnalysis
