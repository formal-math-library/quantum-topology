/-
Small quadruples of a frame are models of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleModels
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWeights
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Small models of a frame

If the coarse picture of a frame of the surgery triangle is admissible, finitely many weighted
points meet each of its regions.  So with far data about them all quadruples of small width are
admissible, and are models of the surgery triangle for all data.

## Main result

* `FloerAnalysis.Surgery.TriangleFrame.exists_triangleModel`: the models.
-/

open Set Manifold3
open scoped Manifold ENNReal

noncomputable section

namespace FloerAnalysis.Surgery

/-- **Quadruples of small width are models of the surgery triangle**, for suitable far data and
weighted points of a frame whose coarse picture is admissible. -/
theorem TriangleFrame.exists_triangleModel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] [ConnectedSpace S] {t : ℕ}
    (F : TriangleFrame S t) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem)
      {F.base} φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (z : Finset S),
      HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        ∃ h : F.IsSmall Q K circ lo hi ch q hε hε',
          ∀ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
            (F.quadruple h hS hc).IsAdmissible ∧ ∀ Δ : MultiAnalyticData (F.quadruple h hS hc),
              ∃ O g, TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
                (h.topSecond hS hc) g := by
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := F.exists_weighted_points hcoarse
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar, ε₀, hε₀, hsmall⟩ :=
    F.exists_isSmall (z.finite_toSet.insert F.base) (mem_insert _ _)
      (insert_subset ⟨mem_univ _, fun hm => hm.elim F.base_notMem F.base_notMem_coarse⟩ hzoff)
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨ε₁, hε₁, hmodel⟩ := hasTriangleModels_of_fredholm F (p := 3) (by norm_num) (by norm_num)
    (fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath (by norm_num) (by norm_num) hij hjl hil
        1) hS hcoarse Q K circ lo hi ch q hfar z ((subset_insert _ _).trans hEQ) hzmeet hzsum
  refine ⟨Q, K, circ, lo, hi, ch, q, z, hfar, min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hε' hlt => ?_⟩
  have h := hsmall ε hε hε' (hlt.trans_le (min_le_left _ _))
  refine ⟨h, fun hc => ?_⟩
  obtain ⟨hadm, -, hO⟩ := hmodel ε hε hε' (hlt.trans_le (min_le_right _ _)) h hc
  obtain ⟨g, hgw, hgs⟩ := h.exists_matching hS hc
  exact ⟨hadm, fun Δ => (hO Δ g hgw hgs).imp fun _ H => ⟨g, H⟩⟩

end FloerAnalysis.Surgery

end
