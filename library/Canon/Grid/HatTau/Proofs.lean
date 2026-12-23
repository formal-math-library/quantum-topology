/-
Proof that the grid τ-invariant agrees with the Ozsváth–Szabó τ-invariant.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.Grid.HatTau.Statements
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.Agreement

/-!
# The grid τ-invariant is the Ozsváth–Szabó τ-invariant: proof

* `Grid.Diagram.exists_isHatTau_and_isTau_iff_proved`: every grid presentation of a knot has a
  grid τ-invariant, and it is the invariant τ of the knot.
-/

open scoped Manifold

namespace Grid.Diagram

/-- Proof of `exists_isHatTau_and_isTau_iff`.

Route: Manolescu, Ozsváth and Sarkar read this from their Theorem 3.3, which rests on the gradings
and the count of discs in the proof of their Theorem 1.1 and on their Proposition 2.3.  For the
gradings, Maslov indices are read from domains
(`FloerAnalysis.existsUnique_isMaslovIndex_and_index_formula_proved`), and the symmetry of the
homology fixes the Alexander grading (`FloerAnalysis.Grid.isLeastLevel_iff_isHatTau`).  For the
count, the torus diagram of the grid counts empty rectangles
(`FloerAnalysis.counts_in_nice_diagrams_polygonDomain`).
For Proposition 2.3, extra pairs of basepoints tensor the complex of a doubly pointed diagram with
copies of `V` (`FloerAnalysis.hatComplex_equivalent_tensor_vPower_proved`), and the complex
structure does not matter (`FloerAnalysis.areEquivalentForGenericPaths_of_offCurves`).
Departure: Theorem 3.3 is not used, only the filtered hat complexes are compared
(`FloerAnalysis.Grid.exists_isHatTau_and_isTau_iff_of`). -/
theorem exists_isHatTau_and_isTau_iff_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (hG : G.Presents K) :
    (∃ m : ℤ, G.IsHatTau m) ∧ ∀ m : ℤ, KnotFloer.IsTau K m ↔ G.IsHatTau m :=
  FloerAnalysis.Grid.exists_isHatTau_and_isTau_iff_of
    FloerAnalysis.counts_in_nice_diagrams_polygonDomain
    (fun D z hK hD data D' hk' z' hK' hD' data' =>
      FloerAnalysis.hatComplex_equivalent_tensor_vPower_proved K D z hK hD data D' hk' z' hK'
        hD' data')
    (fun D D' e he hD A A' z hz =>
      FloerAnalysis.areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz)
    G hG

end Grid.Diagram
