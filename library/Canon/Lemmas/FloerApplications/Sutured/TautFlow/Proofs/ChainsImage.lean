/-
Chains of stages inside the image of an irreducible three-manifold are short.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Bound
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedEuler

/-!
# Chains of stages in the image of an open embedding

A chain of stages of a manifold whose first stage lies in the image of an open embedding pulls
back to a chain of the source.  So if spheres bound balls in the connected source, the chains in
the image of a compact set have bounded length, whatever the larger manifold.

## Main results

* `FarFloer.Sutured.TautFlow.isStageChain_comap`
* `FarFloer.Sutured.TautFlow.exists_forall_length_le_image`
-/

noncomputable section

open Set Metric Function Topology Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N₀ N : Type} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₀]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ι : N₀ → N}
  {s : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}

/-- A chain whose first stage lies in the image of an open embedding pulls back. -/
theorem isStageChain_comap (hc : IsStageChain univ s g n)
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (he : IsOpenEmbedding ι)
    (hs : {x | 0 ≤ s 0 x} ⊆ range ι) :
    IsStageChain univ (fun j => s j ∘ ι) (fun j => g j ∘ ι) n := by
  have hsub : ∀ j ≤ n, {x | 0 ≤ s j x} ⊆ range ι := fun j hj =>
    (hc.subset_of_le (Nat.zero_le j) hj).trans hs
  have hin : ∀ {S : Set ℂ} {f : ℂ → N₀}, ContinuousOn f S → ContinuousOn (ι ∘ f) S :=
    fun hf => he.continuous.comp_continuousOn hf
  exact
    { isCompactSide := fun j hj =>
        { contMDiff := (hc.isCompactSide j hj).contMDiff.comp hd.contMDiff
          regular := fun x hx h => (hc.isCompactSide j hj).regular (ι x) hx <| by
            rw [mfderiv_comp x (((hc.isCompactSide j hj).contMDiff _).mdifferentiableAt (by simp))
              (hd.mdifferentiable (by simp) x)] at h
            refine ContinuousLinearMap.ext fun v => ?_
            obtain ⟨w, rfl⟩ := (hd.mfderivToContinuousLinearEquiv (by simp) x).surjective v
            exact DFunLike.congr_fun h w
          isCompact := he.isInducing.isCompact_preimage' (hc.isCompactSide j hj).isCompact
            (hsub j hj) }
      isConnected := fun j hj => by
        obtain ⟨y, hy⟩ := (hc.isConnected j hj).nonempty
        obtain ⟨x, rfl⟩ := hsub j hj hy
        exact ⟨⟨x, hy⟩, (hc.isConnected j hj).isPreconnected.preimage_of_isOpenMap he.injective
          he.isOpenMap (hsub j hj)⟩
      zero_subset := subset_univ _
      nested := fun j hj x hx => hc.nested j hj hx
      exists_disc_in_edge := fun j hj f hf _ hfz => by
        obtain ⟨f', hf', hf'z, heq⟩ := hc.exists_disc_in_edge j hj (ι ∘ f) (hin hf)
          (mapsTo_univ _ _)
          hfz
        have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ x, ι x = f' z := fun z hz =>
          hsub j hj (hf'z hz).ge
        have : Nonempty N₀ := ⟨f 0⟩
        have heqz : ∀ z ∈ closedBall (0 : ℂ) 1, ι (invFun ι (f' z)) = f' z := fun z hz =>
          invFun_eq (hmem z hz)
        refine ⟨fun z => invFun ι (f' z), he.isInducing.continuousOn_iff.2
          (hf'.congr heqz), fun z hz => ?_, fun z hz => he.injective ?_⟩
        · show s j (ι _) = 0
          rw [heqz z hz]
          exact hf'z hz
        · exact (heqz z (sphere_subset_closedBall hz)).trans (heq hz)
      not_sphere := fun j hj x hx => ⟨fun q => (hc.not_sphere j hj (ι x) hx).false <| by
        refine (Homeomorph.setCongr ?_).trans ((he.toIsEmbedding.homeomorphImage _).symm.trans q)
        exact (Canon.Sutured.image_connectedComponentIn_preimage he.toIsEmbedding
          (fun y (hy : s j y = 0) => hsub j hj hy.ge) (show ι x ∈ {y | s j y = 0} from hx)).symm⟩
      continuousOn := fun j hj => (hc.continuousOn j hj).comp he.continuous.continuousOn
        fun x hx => hx
      exists_lift_rim := fun j hj f hf _ hfS =>
        hc.exists_lift_rim j hj (ι ∘ f) (hin hf) (mapsTo_univ _ _) hfS
      exists_lift_succ := fun j hj => by
        obtain ⟨θ, hθ, hθg⟩ := hc.exists_lift_succ j hj
        exact ⟨θ ∘ ι, hθ.comp he.continuous.continuousOn fun x hx => hx, fun x hx => hθg _ hx⟩
      not_exists_lift_edge := fun j hj ⟨θ, hθ, hθg⟩ => hc.not_exists_lift_edge j hj <| by
        have : Nonempty N₀ := by
          obtain ⟨y, hy⟩ := (hc.isConnected j hj.le).nonempty
          exact ⟨(hsub j hj.le hy).choose⟩
        have hr : ∀ y, s j y = 0 → ι ((he.toOpenPartialHomeomorph ι).symm y) = y := fun y hy => by
          obtain ⟨x, rfl⟩ := hsub j hj.le (Eq.ge hy)
          rw [he.toOpenPartialHomeomorph_left_inv ι]
        refine ⟨θ ∘ (he.toOpenPartialHomeomorph ι).symm, hθ.comp
          ((he.toOpenPartialHomeomorph ι).continuousOn_symm.mono fun y (hy : s j y = 0) => ?_)
          fun y (hy : s j y = 0) => ?_, fun y hy => ?_⟩
        · simpa using hsub j hj.le (Eq.ge hy)
        · show s j (ι _) = 0
          rw [hr y hy, hy]
        · show Circle.exp (θ _) = g j y
          rw [hθg _ (show s j (ι _) = 0 by rw [hr y hy, hy]), comp_apply, hr y hy] }

/-- If spheres bound balls in a connected manifold, the chains of stages of a larger manifold that
start in the image of a compact set of it have bounded length. -/
theorem exists_forall_length_le_image [T2Space N₀] [SigmaCompactSpace N₀]
    [IsManifold (𝓡 3) ∞ N₀] [ConnectedSpace N₀] (hB : SpheresBoundBalls (univ : Set N₀))
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (he : IsOpenEmbedding ι) {C : Set N₀}
    (hC : IsCompact C) :
    ∃ L : ℕ, ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle) (n : ℕ),
      IsStageChain univ s g n → {x | 0 ≤ s 0 x} ⊆ ι '' C → n ≤ L := by
  obtain ⟨L, hL⟩ := exists_forall_length_le hB hC
  refine ⟨L, fun s g n hc hsC => hL _ _ n (isStageChain_comap hc hd he
    (hsC.trans (image_subset_range _ _)))
    fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := hsC hx
  rwa [← he.injective hzx]

end FarFloer.Sutured.TautFlow

end
