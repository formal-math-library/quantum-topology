/-
The inputs from Floer theory of the complex over states, proved.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.INV.Proofs.MoveInputs
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The Floer inputs of the branched double covers

The complexes over states use three facts from Floer theory: invariance under the moves, the
counts of discs on nice diagrams, and moves between any two admissible diagrams.  All three hold.

## Main results

* `FloerAnalysis.BDC.moveInputs`, `FloerAnalysis.BDC.countsPolygons_of_nice`,
  `FloerAnalysis.BDC.areJoinedByAdmissibleMoves`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)

/-- The hat complexes are invariant under the moves. -/
theorem moveInputs : BP.MoveInputs := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K :=
    fun M Δ u hM hu hv =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ u hu hM hv).2.2
  have hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l → _ :=
    fun M Δ i j l hij hjl hil => Δ.hasTriangleFredholm_and_index_complexStructurePath hp
      ENNReal.ofNat_ne_top hij hjl hil 1
  exact INV.moveInputs_of_isotopy_of_handleslide
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm hp ENNReal.ofNat_ne_top hfred))
    (HS.areEquivalent_of_triangles hp ENNReal.ofNat_ne_top hfred htri)

/-- On a nice diagram a generic path counts the polygons. -/
theorem countsPolygons_of_nice (D : PointedDiagram) (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    A.HoldsForGenericPath fun J => CountsPolygons D J :=
  (counts_in_nice_diagrams_polygonDomain D A hnice).imp
    fun S ⟨hS, hd, h⟩ => ⟨hS, hd, fun K hK x y φ hw hμ =>
      ⟨fun f hf hp => ((h K hK x y φ hw hμ).1 f hf hp).2, (h K hK x y φ hw hμ).2⟩⟩

/-- Admissible diagrams of one manifold are joined by admissible moves. -/
theorem areJoinedByAdmissibleMoves (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram) :
    D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
      D.AreJoinedByAdmissibleMoves ∅ D' ∅ :=
  (moves_connect_pointed_diagrams_proved o).2.2 D D'

end FloerAnalysis.BDC
