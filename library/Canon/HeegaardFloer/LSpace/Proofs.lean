/-
The hat knot Floer homology of a knot with an L-space surgery.
-/
import Canon.HeegaardFloer.LSpace.Statements
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# Knots with L-space surgeries, proved

A knot of the three-sphere with an L-space among its surgeries of integer slope `p ≥ 1` has a
knot complex that is a staircase, so each Alexander grading of its hat knot Floer homology has
dimension at most one.  The consequences for the Alexander polynomial are proved in the modules
`LSpace.Proofs.{CoefficientValues, CoefficientSigns, TopCoefficient}`.

## Main results

* `HeegaardFloer.finrank_hatKnotFloer_le_one_of_isLSpace_knotFilling_proved`
-/

namespace HeegaardFloer

open scoped Manifold ContDiff DirectSum LaurentPolynomial

universe u

section

-- The statement reads `ZMod 2` as a commutative ring; elaborate to the same term.
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommRing.toCommSemiring
  CommSemiring.toSemiring

/-- The hat knot Floer homology of a knot with an L-space surgery has dimension at most one in
each Alexander grading.

Route: Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Theorem 1.2; the
lemmas are in `FloerAnalysis.Surgery`.  Invariance of Floer homology is
`INV.moveInputs_of_isotopy_of_handleslide`; Proposition 2.1, that the surgeries of the slopes
`n ≥ p` are L-spaces too, is `exists_surgeryRanks_of_isLSpace`, with the surgery exact triangle
`exists_hat_triangle_of_fredholm` for the bound `n` of the hat rank and, in the place of the Euler
characteristic of the hat homology, that of each hook
(`FloerAnalysis.regionRank_max_eq_one_of_sum_le`) for the other bound; the surgery formula for
large slopes is `exists_linearEquiv_hatSurgeryHomology_of_triangles`; the knot Floer complex
computes the grid homology by `holdsForGenericPath_isHatKnotComplex_columnComplex`; that all hooks
have rank one is `IsStaircaseOf.of_slopeWindow`; Lemmas 3.1 and 3.2 are
`FloerAnalysis.finrank_homology_point_le_one`.  All rest on the theorem on holomorphic triangles
(`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`).  Departures:
coefficients modulo two, so that no universal coefficient theorem is needed, the count of hooks on
ranks alone, and the knot Floer homology read from grid diagrams. -/
theorem finrank_hatKnotFloer_le_one_of_isLSpace_knotFilling_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
      ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          Module.finrank (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1 :=
  (FloerAnalysis.Surgery.lSpace_conclusions_of_triangles
    (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) T hp hY hL).1

end

end HeegaardFloer
