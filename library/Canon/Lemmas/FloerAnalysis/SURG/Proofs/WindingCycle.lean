/-
The distinguished point of a winding triple is a cycle, from the counts in nice diagrams.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaDifferential

/-!
# The cycle of a winding triple

The diagram of the winding family and the cores is nice with either basepoint, so its positive
domains of index one are polygons.  At a path that counts as in a nice diagram for both basepoints
the distinguished point is a cycle of both.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.theta_cycle`: the cycle with both basepoints.
* `FloerAnalysis.Surgery.WindingFrame.holdsForGenericPath_theta`: for a generic path.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set Finsupp

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ)

/-- **The distinguished point is a cycle with either basepoint** at a path that counts as in a
nice diagram for both. -/
theorem theta_cycle
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hw : CodeCells.CountsPolygons
      (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)) J)
    (hz : CodeCells.CountsPolygons
      (F.thetaDiagram a b (t := 1 / 4) (by norm_num) (by norm_num)) J) :
    ((F.tripleW a b).pair 1 2 (by decide)).hatDifferential J
        (single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 ∧
      ((F.tripleZ a b).pair 1 2 (by decide)).hatDifferential J
        (single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 :=
  ⟨(F.hatDifferential_theta a b _ _
      (CodeCells.indexOneDomainsArePolygons (F.isNiceDiagram_winding_core a b _ _)) hw).2,
    (F.hatDifferential_theta a b _ _
      (CodeCells.indexOneDomainsArePolygons (F.isNiceDiagram_winding_core a b _ _)) hz).2⟩

/-- For a generic path the differential of the winding family and the cores vanishes, given the
counts in nice diagrams. -/
theorem holdsForGenericPath_theta
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CodeCells.CountsPolygons D J)
    {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0) (A : AnalyticData (F.thetaDiagram a b ht h0)) :
    A.HoldsForGenericPath fun J => (F.thetaDiagram a b ht h0).hatDifferential J = 0 := by
  have hn := F.isNiceDiagram_winding_core a b ht h0
  obtain ⟨G, hG, hd, hP⟩ := hcounts _ A hn
  exact ⟨G, hG, hd, fun J hJ =>
    (F.hatDifferential_theta a b ht h0 (CodeCells.indexOneDomainsArePolygons hn) (hP J hJ)).1⟩

end WindingFrame

end FloerAnalysis.Surgery
