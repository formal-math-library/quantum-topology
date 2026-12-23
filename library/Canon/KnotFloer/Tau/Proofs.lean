/-
The concordance invariant τ, proved: existence and invariance.
-/
import Canon.KnotFloer.Tau.Proofs.OfTriangles
import Canon.KnotFloer.Tau.Statements
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The concordance invariant τ, proved: existence and invariance

## Main results

* `KnotFloer.existsUnique_isTau_and_eq_of_concordant_proved`
-/

namespace KnotFloer

open scoped Manifold
open Metric

/-- Every oriented knot has exactly one `τ`, and concordant knots have the same.

Route: that `τ` does not depend on the diagram, which the source takes from the theory of the knot
filtration, is `KnotFloer.forall_exists_isHatTau_and_isTau_iff_of_triangles`: every grid
presentation computes `τ`, as in Manolescu, Ozsváth and Sarkar, by the invariance of the hat complex
under isotopies (`FloerAnalysis.Isotopy.areEquivalent_of_triangles_and_models`) and handleslides
(`FloerAnalysis.HS.areEquivalent_of_triangles`), which rests on the theorem on triangles
(`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`).  That some level of the
filtration has a non-zero map, for which the source uses that the hat homology of the three-sphere
is a line, is `Grid.Diagram.exists_isHatTau`.  Departure: the source deduces equality for concordant
knots from additivity and from the vanishing of `τ` on slice knots; here it is
`Grid.eq_of_isHatTau_of_concordant`, read from a movie of the annulus on grid diagrams. -/
theorem existsUnique_isTau_and_eq_of_concordant_proved :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      ∀ (K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₀ m₁ : ℤ),
        Knot.Concordant K₀ K₁ → IsTau K₀ m₀ → IsTau K₁ m₁ → m₀ = m₁ :=
  existsUnique_isTau_and_eq_of_triangles fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts

end KnotFloer
