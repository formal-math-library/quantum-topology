/-
The agreement of τ with grid diagrams from isotopies and handleslides.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.Agreement

/-!
# `τ` is the grid invariant, from invariance under isotopies and handleslides

The counts of discs in nice diagrams and independence of the complex structure are proved, and
the theorem on extra pairs of basepoints follows from invariance of the Floer complex under
isotopies and handleslides.  So these two moves alone give that every grid presentation of a knot
computes its `τ`, which is the hypothesis of the theorems on `τ` in
`Canon.KnotFloer.Tau.Proofs.GridAgreement`.

## Main results

* `FloerAnalysis.Grid.forall_exists_isHatTau_and_isTau_iff_of_moves`: the agreement, with the two
  invariances as hypotheses.
-/

open HeegaardFloer KnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- **`τ` is the grid invariant of every presentation**, from invariance of the Floer complex
under isotopies and handleslides. -/
theorem forall_exists_isHatTau_and_isTau_iff_of_moves
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : Stab.HasHandleslideInvariance) {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : _root_.Grid.Diagram n) (hG : G.Presents K) :
    (∃ t : ℤ, G.IsHatTau t) ∧ ∀ t : ℤ, IsTau K t ↔ G.IsHatTau t :=
  exists_isHatTau_and_isTau_iff_of counts_in_nice_diagrams_polygonDomain
    (fun D z hK _ data D' hk' z' hK' hD' data' =>
      BP.exists_equivalent_tensor_vPower_of_moves hiso hslide K D z hK data D' hk' z' hK' hD'
        data')
    (fun D D' e he hD A A' z hz =>
      areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz)
    G hG

end FloerAnalysis.Grid
