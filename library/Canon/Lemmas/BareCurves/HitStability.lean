/-
The number of hits of a surface and a four-chain under small changes of both.
-/
import Canon.Lemmas.BareCurves.HitCorner

/-!
# Stability of the number of hits

A four-chain with its boundary on a threefold meets a surface in a number of points.  If the two
maps change little, with their first derivatives, and if they leave the threefold in different
directions at their common boundary points, this number stays the same.

## Main results

* `BareCurves.HasHits.eventually`: the number of hits of nearby maps.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {K : Set S} {f : S → Room} {g : W → Room} {n : ℤ}
  {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room}

/-- What holds near every point of a compact set. -/
private theorem eventually_forall_of_isCompact {κ X : Type*} [TopologicalSpace X] {l : Filter κ}
    {C : Set X} (hC : IsCompact C) {P : κ → X → Prop}
    (h : ∀ x ∈ C, ∀ᶠ q in l ×ˢ 𝓝 x, P q.1 q.2) : ∀ᶠ k in l, ∀ x ∈ C, P k x :=
  (show ∀ᶠ q in l ×ˢ 𝓝ˢ C, P q.1 q.2 from hC.mem_prod_nhdsSet_of_forall h).curry.mono
    fun _ hk _ hx => hk.self_of_nhdsSet _ hx

/-- **Stability.** The number of hits does not change under small changes of both maps. -/
theorem HasHits.eventually (hj : IsCore j N) {κ : Type*} {l : Filter κ} {f' : κ → S → Room}
    {g' : κ → W → Room} (hK : IsOpen K) {A : Set S} (hA : IsCompact A) (hAK : A ⊆ K)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f K)
    (hf' : ∀ k, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Room) ∞ (f' k) K)
    (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ g) (hg' : ∀ k, ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ (g' k))
    (hff' : TendsC1 (𝓡∂ 2) 𝓘(ℝ, Room) l f' f K) (hgg' : TendsC1 (𝓡∂ 4) 𝓘(ℝ, Room) l g' g univ)
    (h : IsApart j K f g)
    (hfj : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ range j →
      ∀ᶠ q in l ×ˢ 𝓝 p, q.2 ∈ (𝓡∂ 2).boundary S → f' q.1 q.2 ∈ range j)
    (hgj : ∀ k, ∀ w ∈ (𝓡∂ 4).boundary W, g' k w ∈ range j)
    {Z : Set Room} (hZ : f '' A ⊆ interior Z) {Y : Set W} (hY : IsCompact Y)
    (hgY : ∀ᶠ k in l, ∀ w, g' k w ∈ Z → w ∈ Y)
    (hout : ∀ᶠ k in l, hitSet K (f' k) (g' k) ⊆ A ×ˢ univ)
    (hn : HasHits o K f g n) : ∀ᶠ k in l, HasHits o K (f' k) (g' k) n := by
  obtain ⟨μ, μ', hμ, hμ', C, ε, hC, hCK, hz, hε, hn⟩ := hn
  let ι : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W → S × W := fun r => (r.1, r.2)
  have hι : IsOpenEmbedding ι :=
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).isOpenEmbedding_subtypeVal.prodMap
      ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).isOpenEmbedding_subtypeVal
  -- the difference of the two maps at a pair of points
  have hsub : ∀ r : S × W, r.1 ∈ K →
      Tendsto (fun q : κ × S × W => f' q.1 q.2.1 - g' q.1 q.2.2) (l ×ˢ 𝓝 r) (𝓝 (f r.1 - g r.2)) :=
    fun r hr => ((hff'.tendsto_apply hr).comp (tendsto_fst.prodMk
      ((continuous_fst.tendsto r).comp tendsto_snd))).sub ((hgg'.tendsto_apply (mem_univ r.2)).comp
        (tendsto_fst.prodMk ((continuous_snd.tendsto r).comp tendsto_snd)))
  have h1 : ∀ᶠ k in l, ∀ r ∈ C, ‖f' k r.1 - g' k r.2 - (f r.1 - g r.2)‖ < ε / 2 := by
    refine eventually_forall_of_isCompact hC fun r hr => ?_
    have h2 : Tendsto (fun q : κ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f q.2.1 - g q.2.2)
        (l ×ˢ 𝓝 r) (𝓝 (f r.1 - g r.2)) := by
      have h3 : ContinuousAt (fun q : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f q.1 - g q.2) r :=
        ((hf.continuousOn.continuousAt (hK.mem_nhds (hCK hr))).comp
          (f := fun q : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (q.1 : S)) (by fun_prop)).sub
          (hg.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
      exact h3.tendsto.comp tendsto_snd
    have h3 := (((hsub (ι r) (hCK hr)).comp (tendsto_fst.prodMk
      ((hι.continuous.tendsto r).comp tendsto_snd))).sub h2).norm
    rw [sub_self, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ k in l, ∀ p ∈ A, f' k p ∈ Z :=
    eventually_forall_of_isCompact hA fun p hp => (hff'.tendsto_apply (hAK hp)).eventually
      (mem_interior_iff_mem_nhds.1 (hZ ⟨p, hp, rfl⟩))
  have h3 : ∀ᶠ k in l, ∀ r ∈ A ×ˢ Y, r ∈ hitSet K (f' k) (g' k) → r ∈ ι '' interior C := by
    refine eventually_forall_of_isCompact (hA.prod hY) fun r hr => ?_
    by_cases h0 : f r.1 = g r.2
    · have hb := h.mem_boundary r.1 (hAK hr.1) r.2 h0
      by_cases hr1 : r.1 ∈ (𝓡∂ 2).boundary S
      · obtain ⟨m, hm⟩ := h.edge_mem r.2 (hb.1 hr1)
        filter_upwards [eventually_mem_boundary_of_isCorner hj hK hf' hg' hff' hgg' (hAK hr.1) hr1
          (hb.1 hr1) h0 (hm.trans h0.symm) (h.isCorner r.1 ⟨hAK hr.1, hr1⟩ r.2 (hb.1 hr1) h0)
          (hfj r.1 ⟨hAK hr.1, hr1⟩ ⟨m, hm.trans h0.symm⟩) (.of_forall fun q => hgj q.1 q.2)] with
          q hq hq'
        exact ((𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq'.1.2, (hq hq'.2.2).1⟩).elim
      · have h4 : ι '' interior C ∈ 𝓝 r := by
          refine (hι.isOpenMap _ isOpen_interior).mem_nhds ⟨(⟨r.1, ?_⟩, ⟨r.2, ?_⟩),
            hz _ (hAK hr.1) (sub_eq_zero.2 h0), rfl⟩
          · exact ((𝓡∂ 2).compl_boundary (M := S)).subset hr1
          · exact ((𝓡∂ 4).compl_boundary (M := W)).subset (hb.not.1 hr1)
        filter_upwards [tendsto_snd.eventually h4] with q hq _ using hq
    · filter_upwards [(hsub r (hAK hr.1)).eventually_ne (sub_ne_zero.2 h0)] with q hq hq'
      exact absurd hq'.2.2 (sub_ne_zero.1 hq)
  filter_upwards [h1, h2, h3, hgY, hout] with k hk1 hk2 hk3 hk4 hk5
  refine ⟨μ, μ', hμ, hμ', C, ε / 2, hC, hCK, fun r hr h0 => ?_, by positivity,
    fun F hF hFr hFε => hn F hF hFr fun r hr => ?_⟩
  · have h4 : ι r ∈ hitSet K (f' k) (g' k) := ⟨⟨hr, r.1.2⟩, r.2.2, sub_eq_zero.1 h0⟩
    have h5 : (r.1 : S) ∈ A := (hk5 h4).1
    obtain ⟨r', hr', h6⟩ := hk3 (ι r) ⟨h5, hk4 _ (h4.2.2 ▸ hk2 _ h5)⟩ h4
    rwa [← hι.injective h6]
  · have h4 := norm_add_le (F r - (f' k r.1 - g' k r.2)) (f' k r.1 - g' k r.2 - (f r.1 - g r.2))
    rw [sub_add_sub_cancel] at h4
    linarith [hFε r hr, hk1 r hr]

end BareCurves
