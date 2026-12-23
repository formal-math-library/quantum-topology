/-
Lemmas only: the discs of a page with tunnels make the exterior a handlebody with its circles.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowExterior
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageDiscs

/-!
# The exterior from the discs of a page

The discs and the collar of a page with tunnels are what makes the exterior of the tube with the
tunnels a handlebody with a full system of circles, one of them at angle `π`.

## Main results

* `FarFloer.LensSpace.IsPageDiscs.isSmoothHandlebody_and_exists_circles`: the handlebody and its
  circles.
-/

open Set Metric Function Topology Manifold3 FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ} {c : M × ℝ → M}
  {δ₀ δ₁ δ₂ : ℂ → M}

/-- **The handlebody and its circles**, from the discs of the page. -/
theorem IsPageDiscs.isSmoothHandlebody_and_exists_circles (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂)
    (h : IsPageTunnels θ H T G) (oM : Manifold.Orientation (𝓡 3) M) :
    IsSmoothHandlebody (d + 1) (tunnelExterior T (pageTunnel H G)) ∧
      ∃ a' : Fin (d + 1) → Circle → M, (∀ i, IsEmbedding (a' i)) ∧
        (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
        (∀ i, range (a' i) ⊆ frontier (tunnelBody T (pageTunnel H G))) ∧
        range (a' (Fin.last d)) = {x ∈ frontier (tunnelBody T (pageTunnel H G)) | θ x = -1} ∧
        (∀ i, i ≠ Fin.last d → ∀ u, θ (a' i u) ≠ -1) ∧
        IsConnected (frontier (tunnelBody T (pageTunnel H G)) \ ⋃ i, range (a' i)) ∧
        ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T (pageTunnel H G)) (range (a' i)) := by
  have hY : pageRim T ∪ {q | ((cutPage θ T).indicator fun _ => -1 : M → ℂ) q = -1} =
      cutPage θ T := by
    refine subset_antisymm (union_subset (fun q hq => (h.rim_subset hq).1) fun q hq => ?_)
      fun q hq => Or.inr (indicator_of_mem hq _)
    by_contra hn
    rw [mem_ofPred_eq, indicator_of_notMem hn] at hq
    norm_num at hq
  obtain ⟨V, hV, hVc⟩ := hD.isOpen_collar
  obtain ⟨W, hW, hWc⟩ := hD.isOpen_two
  have hcl : ∀ {U S : Set M}, IsOpen U → U ∩ cutPage θ T = S → IsClosed (cutPage θ T \ S) :=
    fun {U S} hU e => by
      rw [← e, sdiff_inter_self_eq_sdiff]
      exact hD.isCompact.isClosed.sdiff hU
  have hc : IsRimCollar (cutPage θ T) (pageRim T) c :=
    ⟨hD.isCompact, isCompact_pageRim, hD.continuousOn_collar, hD.injOn_collar, hD.mapsTo_collar,
      hD.collar_zero, hcl hV hVc⟩
  refine h.isSmoothHandlebody_and_exists_circles oM hD.isPageCut hY hc hD.continuousOn_zero
    hD.injOn_zero hD.image_zero (by rw [union_comm]; exact hD.image_zero_ball) (fun z hz hm => ?_)
    hD.continuousOn_two hD.injOn_two hD.mapsTo_two (hcl hW hWc) hD.disjoint_two.symm fun z hz => ?_
  · obtain ⟨i, σ, hσ, e⟩ := mem_iUnion.1 hm
    exact hD.arc_notMem i σ hσ ⟨z, hz, e.symm⟩
  · rw [show H (-(2 * π)) (δ₀ z) = δ₁ z by rw [← hD.turn_one, h.turn_neg], collarPush]
    split_ifs with hm
    · have hs := invFunOn_mem hm
      have he := invFunOn_eq hm
      exact hD.pushed_mem _ hs.1 _ hs.2 ⟨z, hz, he.symm⟩
    · exact hD.fixed_mem z hz hm

end FarFloer.LensSpace

end
