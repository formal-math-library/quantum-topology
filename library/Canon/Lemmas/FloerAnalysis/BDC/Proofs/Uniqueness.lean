/-
Hat homology of nice diagrams has one dimension on a branched double cover of a link.
-/
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.BDC.SmoothCover

/-!
# One hat homology on a branched double cover

A double cover of the sphere branched along a link is homeomorphic to a closed oriented smooth
manifold, and homeomorphisms carry hat homologies of nice diagrams.  So the invariance on smooth
manifolds gives one dimension to the hat homologies of the cover.

## Main results

* `FloerAnalysis.BDC.finrank_eq_of_isHatHomology_of_isDoubleBranchedCover`.
-/

open Set Metric Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)

universe u v v'

/-- **One dimension on a branched double cover**: two spaces that are hat homologies of nice
diagrams of a double cover branched along a link have the same dimension, given the inputs of
the invariance under moves, the joining of admissible diagrams and the counts of discs on nice
diagrams. -/
theorem finrank_eq_of_isHatHomology_of_isDoubleBranchedCover (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {k : ℕ} (hk : 1 ≤ k) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hπ : IsDoubleBranchedCover π L.carrier)
    {V : Type v} [AddCommGroup V] [Module (ZMod 2) V]
    {V' : Type v'} [AddCommGroup V'] [Module (ZMod 2) V']
    (hV : IsHatHomology Y V) (hV' : IsHatHomology Y V') :
    Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) V' := by
  obtain ⟨M, _, _, _, _, _, _, o, ⟨e⟩⟩ := exists_smooth_cover hk L hπ
  exact finrank_eq_of_isHatHomology I hcounts
    (fun _ => CodeCells.indexOneDomainsArePolygons) o (hjoin M o)
    (isHatHomology_of_homeomorph e.symm hV) (isHatHomology_of_homeomorph e.symm hV')

end FloerAnalysis.BDC
