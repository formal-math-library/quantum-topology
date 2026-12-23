/-
A weight on both sides of a surgery, one near the link and zero near a given closed set.
-/
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weights separating a link from a closed set

For surgery on a framed link and a closed set off the link there are smooth functions on the two
manifolds, equal through the gluing map, which are one on thin tubes about the old and the new
cores and zero near the closed set.

## Main results

* `BordismPresentation.Signature.exists_tube_radius`: thin tubes lie in a given neighbourhood.
* `BordismPresentation.Signature.exists_surgery_weight`: the weights.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon

noncomputable section

namespace BordismPresentation.Signature

/-- Thin tubes about finitely many cores lie in a given open set containing the cores. -/
theorem exists_tube_radius {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {τ : ι → Circle × ℂ → X} (hτ : ∀ i, Continuous (τ i)) {W : Set X} (hW : IsOpen W)
    (h : ∀ i, coreCircle (τ i) ⊆ W) :
    ∃ δ > 0, ∀ i (q : Circle × ℂ), ‖q.2‖ < δ → τ i q ∈ W := by
  have key : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q : Circle × ℂ, ‖q.2‖ < δ → τ i q ∈ W := fun i => by
    obtain ⟨u, v, -, hv, hu, hv', huv⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) (hW.preimage (hτ i))
      fun q hq => h i ⟨q.1, congrArg (τ i) (Prod.ext rfl hq.2.symm)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ q hq
    exact huv (mk_mem_prod (hu (mem_univ q.1)) (hball (mem_ball_zero_iff.2 (hq.trans hδ.2))))
  obtain ⟨δ, hδ, hpos⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, hδ⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {ι : Type*}
  {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- **Weights of a surgery**: functions on both sides that agree through the gluing map, are one
on thin tubes and zero near a closed set off the link. -/
theorem exists_surgery_weight (g : IsFramedSurgeryGluing o o' τ σ ψ) {D : Set M} (hD : IsClosed D)
    (hd : Disjoint D (⋃ i, coreCircle (τ i))) :
    ∃ (w : M → ℝ) (w' : N → ℝ) (δ : ℝ), 0 < δ ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w' ∧ (∀ p, w p ∈ Icc (0 : ℝ) 1) ∧ (∀ y, w' y ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, p ∉ (⋃ i, coreCircle (τ i)) → w' (ψ p) = w p) ∧
      (∀ i (q : Circle × ℂ), ‖q.2‖ < δ → w (τ i q) = 1) ∧
      (∀ i (q : Circle × ℂ), ‖q.2‖ < δ → w' (σ i q) = 1) ∧ ∀ᶠ p in 𝓝ˢ D, w p = 0 := by
  classical
  have := g.link.finite
  have hC : IsClosed (⋃ i, coreCircle (τ i)) := isOpen_compl_iff.1 g.isOpen_compl_core
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hD hC hd
  obtain ⟨W, hCW, hW, hW1⟩ : ∃ W, (⋃ i, coreCircle (τ i)) ⊆ W ∧ IsOpen W ∧ ∀ p ∈ W, f p = 1 := by
    obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
    exact ⟨W, hCW, hW, hW1⟩
  obtain ⟨δ, hδ, hτW⟩ := exists_tube_radius (fun i => (g.link.tube i).isOpenEmbedding.continuous)
    hW fun i => (subset_iUnion _ i).trans hCW
  let w' : N → ℝ := fun y =>
    if h : ∃ p ∉ (⋃ i, coreCircle (τ i)), ψ p = y then f h.choose else 1
  have hψ : ∀ p, p ∉ (⋃ i, coreCircle (τ i)) → w' (ψ p) = f p := fun p hp => by
    have h : ∃ p' ∉ (⋃ i, coreCircle (τ i)), ψ p' = ψ p := ⟨p, hp, rfl⟩
    simp only [w', dif_pos h]
    rw [g.injOn h.choose_spec.1 hp h.choose_spec.2]
  have hσ : ∀ i (q : Circle × ℂ), ‖q.2‖ < δ → w' (σ i q) = 1 := fun i q hq => by
    by_cases hq0 : q.2 = 0
    · refine dif_neg fun ⟨p, hp, he⟩ => g.map_notMem_core hp i ⟨q.1, ?_⟩
      rw [he, ← hq0]
    · rw [g.newTube_eq i hq0, hψ _ fun hm => ?_]
      · exact hW1 _ (hτW i _ (by rwa [norm_exchangeCircles_snd]))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact g.notMem_core i j (exchangeCircles_snd_ne_zero hq0) hj
  refine ⟨f, w', δ, hδ, f.contMDiff, fun y => ?_, hf, fun y => ?_, hψ,
    fun i q hq => hW1 _ (hτW i q hq), hσ, h0⟩
  · rcases em (y ∈ ⋃ i, coreCircle (σ i)) with hy | hy
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (1 : ℝ)) ?_
      filter_upwards [((g.newTube_isOpenEmbedding i).isOpenMap _ (isOpen_lt
        (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds
          (mem_image_of_mem _ (show ‖((z, 0) : Circle × ℂ).2‖ < δ by simpa using hδ))]
        with y ⟨q, hq, hqy⟩
      exact hqy ▸ hσ i q hq
    · obtain ⟨p, hp, rfl⟩ := g.image_compl.ge hy
      refine (g.isLocalDiffeomorphAt hp).contMDiffAt_comp_iff.1 (f.contMDiff.contMDiffAt
        |>.congr_of_eventuallyEq ?_)
      filter_upwards [g.isOpen_compl_core.mem_nhds hp] with x hx using hψ x hx
  · simp only [w']
    split_ifs
    exacts [hf _, ⟨zero_le_one, le_rfl⟩]

end BordismPresentation.Signature
