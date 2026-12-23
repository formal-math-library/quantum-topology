/-
The combinatorial hat homology of a manifold is the hat Floer homology of its diagrams.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RankInputs

/-!
# From combinatorial to analytic hat homology

The combinatorial hat homology of a manifold is the hat homology of its diagrams, so its
dimension is the hat rank in either orientation.  An integral filling of a knot whose
combinatorial homology has the order of the first homology as dimension thus has the absolute
value of the slope as hat rank.

## Main results

* `FloerAnalysis.Surgery.isHatRank_of_isHatHomology`: the comparison of ranks.
* `FloerAnalysis.Surgery.exists_surgeryRanks_of_isLSpace`: the ranks above an L-space surgery.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The combinatorial hat homology gives the hat rank**, given invariance along moves, moves
connecting diagrams and the counts in nice diagrams. -/
theorem isHatRank_of_isHatHomology (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CodeCells.CountsPolygons D J)
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        CodeCells.IndexOneDomainsArePolygons D)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology M V) :
    IsHatRank o (finrank (ZMod 2) V) := by
  obtain ⟨W, _, _, hW⟩ := INV.exists_isHomologyOfDiagrams (o := o) I hjoin
  obtain ⟨e⟩ := BDC.nonempty_linearEquiv_of_isHomologyOfDiagrams I hcount hpoly o hV hW
  intro D hk hD hA A
  obtain ⟨G, hG, hd, h⟩ := hW D.genus D rfl hk hD hA A
  exact ⟨G, hG, hd, fun J hJ => ((h J hJ).some.trans e.symm).finrank_eq⟩

/-- **The ranks above an L-space surgery.**  If the filling of slope `p ≥ 1` of a knot is an
L-space, the surgeries of slopes `n` have hat ranks `R n` with `R p ≤ p` and
`R (n + 1) ≤ R n + 1` for `n ≥ p`, given invariance, the nice counts and the exact triangles of
twisted tubes. -/
theorem exists_surgeryRanks_of_isLSpace (I : BP.MoveInputs)
    (hjoin : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o : Manifold.Orientation (𝓡 3) N) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hjoinY : ∀ (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CodeCells.CountsPolygons D J)
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        CodeCells.IndexOneDomainsArePolygons D)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (htri : ∀ (U : Knot.Tube K) (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
      (o₀ : Manifold.Orientation (𝓡 3) M₀),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1)
        o₀ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
        (o₁ : Manifold.Orientation (𝓡 3) M₁),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1) (fun _ => 1)
          o₁ →
        HasHatTriangle (Manifold.sphereOrientation 3) o₀ o₁)
    {T : Knot.Tube K} {p : ℤ} (hp : 1 ≤ p) (hM : DehnSurgery.IsKnotFilling T p 1 M)
    (hL : IsLSpace M) :
    ∃ R : ℤ → ℕ,
      (∀ (n : ℤ) (N : Type) [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        (o : Manifold.Orientation (𝓡 3) N),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1)
          o → IsHatRank o (R n)) ∧
      (R p : ℤ) ≤ p ∧ ∀ n, p ≤ n → R (n + 1) ≤ R n + 1 := by
  obtain ⟨-, V, _, _, hV, hrank⟩ := hL
  obtain ⟨hz, oM, hs⟩ := id hM
  refine exists_surgeryRanks I hjoin htri hM (r := p.natAbs) (fun o => ?_) (by omega)
  rw [← (isRationalHomologySphere_and_firstHomologyOrder hz (by omega) hs).2, ← hrank]
  exact isHatRank_of_isHatHomology I (hjoinY o) hcount hpoly hV

end FloerAnalysis.Surgery

end
