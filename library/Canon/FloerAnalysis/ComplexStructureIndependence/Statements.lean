/-
Statement: the hat complex does not depend on the complex structure and the generic path.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves

/-!
# Independence of the complex structure and of the nearly symmetric path
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- An orientation-preserving diffeomorphism `e` between the surfaces of two pointed diagrams
that carries lower circles to lower, upper to upper and basepoints to basepoints presents them
as one diagram on one oriented smooth surface with two complex structures.  Suppose that it is
admissible, take any data on either side and let `z` be a finite set of points off the circles.
For generic paths the hat complexes are chain homotopy equivalent with the relative Maslov
gradings kept; and if the total multiplicity at `z` vanishes on the periodic domains that vanish
at the basepoints, so that `z` filters the complex, then they are filtered chain homotopy
equivalent for `z` and its image.  With `e` the identity this covers any two data and any two
paths for one complex structure.

Catalogue: qt-thm-w-step-floer-independence-of-complex-structures -/
theorem areEquivalentForGenericPaths_of_isPointedDiffeomorphism (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hD : D.IsAdmissible) (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∧ p ∉ Set.range (D.upper i)) :
    AreEquivalentForGenericPaths A ∅ A' ∅ ∧
      (D.VanishesOnPeriodic z →
        AreEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding)) := sorry

end FloerAnalysis
