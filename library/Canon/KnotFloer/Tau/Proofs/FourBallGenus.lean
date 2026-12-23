/-
The four-ball genus bound on τ, proved.
-/
import Canon.KnotFloer.Tau.Proofs.OfTriangles
import Canon.KnotFloer.Tau.Statements
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The four-ball genus bound on τ, proved

## Main results

* `KnotFloer.abs_tau_le_fourBallGenus_proved`
-/

namespace KnotFloer

open scoped Manifold
open Metric

/-- The absolute value of `τ` is at most the smooth four-ball genus.

Route: the source applies its genus inequality, which comes from the maps of large surgeries, to
the knot and to its reflection.  Departure: both inequalities are
`GridConcordance.abs_le_fourBallGenus_of_isGridTau`, read from the movie of a slice surface on grid
diagrams and from the reversed movie, after Sarkar.  Grid diagrams compute `τ` by
`KnotFloer.forall_exists_isHatTau_and_isTau_iff_of_triangles` and the theorem on triangles
(`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`). -/
theorem abs_tau_le_fourBallGenus_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃! m : ℤ, IsTau K m) ∧ ∀ m : ℤ, IsTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ) :=
  abs_tau_le_fourBallGenus_of_triangles (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) K

end KnotFloer
