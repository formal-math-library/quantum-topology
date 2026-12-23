/-
The top coefficient of the Alexander polynomial of a knot with an L-space surgery.
-/
import Canon.HeegaardFloer.LSpace.Statements
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The top Alexander coefficient under an L-space surgery

## Main results

* `HeegaardFloer.alexander_coeff_top_eq_one_of_isLSpace_knotFilling_proved`
-/

namespace HeegaardFloer

open scoped Manifold ContDiff LaurentPolynomial

universe u

/-- The top coefficient of the Alexander polynomial of a knot with an L-space surgery is `1`.

Route: Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Corollary 1.3: the
top generator of the staircase of their Theorem 1.2 has even grading, by
`IsStaircaseOf.alexander_shape`.  The staircase is `exists_isStaircaseOf_of_isLSpace`.  Behind it
stand Proposition 2.1, that larger surgeries are L-spaces too (`exists_surgeryRanks_of_isLSpace`,
from the exact triangle `exists_hat_triangle_of_fredholm`), the surgery formula for large slopes
(`exists_linearEquiv_hatSurgeryHomology_of_triangles`) and Lemmas 3.1 and 3.2
(`FloerAnalysis.regionRank_row_add_column_eq_one`).  That the Euler characteristic of knot Floer
homology is the Alexander polynomial, which they cite from their paper on knot invariants, is
`IsStaircaseOf.isNormalizedAlexanderPolynomial_eulerSum`; the polynomial exists and is unique by
`Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement`.  Departures: coefficients
modulo two, so that no universal coefficient theorem is needed, and a count of hooks on ranks alone
(`IsStaircaseOf.of_slopeWindow`). -/
theorem alexander_coeff_top_eq_one_of_isLSpace_knotFilling_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        ∃ d : ℤ, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} d ∧ Δ.coeff d = 1 :=
  have H := FloerAnalysis.Surgery.lSpace_conclusions_of_triangles
    (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) T hp hY hL
  ⟨H.2.1, fun Δ hΔ => (H.2.2 Δ hΔ).2.2⟩

end HeegaardFloer
