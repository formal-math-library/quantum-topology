/-
The side of a surface cut along a complete system of meridian discs is bounded by a sphere.
-/
import Canon.Bridge.Proofs.Waldhausen.SystemHeights
import Canon.Bridge.Proofs.Waldhausen.SystemSurface

/-!
# The side cut along a complete system of discs

A regular surface is cut by the rims of `g` disjoint discs of its side, where `2 g` is the first
Betti number modulo two of the surface.  If the rest of the surface is connected, then the side cut
along the discs has a sphere as its edge.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.exists_isCut_sphere`
-/

open Set Metric Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Putting back rims of discs keeps the rest of the surface connected. -/
theorem isConnected_diff_rim (D : DiscSystem h) (hconn : IsConnected ({x | h x = 0} \ D.rims))
    (i : Fin D.card) : IsConnected ({x | h x = 0} \ D.rim i) := by
  refine hconn.subset_closure (sdiff_subset_sdiff_right (subset_iUnion _ i)) fun x hx => ?_
  by_cases hr : x ∈ D.rims
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hr
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hsrc := D.disc_subset_source (i := j) hz1.le
    have hlim : Filter.Tendsto (fun s : ℝ => D.chart j (z, s)) (𝓝[≠] 0) (𝓝 (D.chart j (z, 0))) :=
      ((D.chart j).continuousAt hsrc).tendsto.comp
        (((by fun_prop : Continuous fun s : ℝ => (z, s)).tendsto 0).mono_left nhdsWithin_le_nhds)
    have hslab : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (z, s) ∈ slab (D.height j) := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (neg_lt_zero.2 (D.height_pos j))
        (D.height_pos j))] with s hs
      exact ⟨mem_closedBall_zero_iff.2 (by linarith [D.height_pos j]), hs⟩
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hslab, self_mem_nhdsWithin] with s hs hs0
    refine ⟨((D.isMeridianChart j).eq_zero_iff _ (D.slab_subset j hs)).2 hz1, fun hr' => ?_⟩
    obtain ⟨k, w, hw, hwe⟩ := mem_iUnion.1 hr'
    have hws : (w, (0 : ℝ)) ∈ slab (D.height k) :=
      ⟨closedBall_subset_closedBall (by linarith [D.height_pos k]) (sphere_subset_closedBall hw),
        by simp [(D.height_pos k).le]⟩
    exact hs0 (congrArg Prod.snd (D.chart_eq hws hs hwe).2).symm
  · exact subset_closure ⟨hx.1, hr⟩

/-- The side of a regular surface cut along a system of discs whose rims leave a connected surface
and which are as many as half the first Betti number of the surface has a sphere as its edge. -/
theorem exists_isCut_sphere (hh : IsRegularSide h) (D : DiscSystem h)
    (hconn : IsConnected ({x | h x = 0} \ D.rims))
    (hcard : homTwoCard {x // h x = 0} ≤ 2 ^ (2 * D.card)) :
    ∃ g, D.IsCut g ∧ IsRegularSide g ∧
      Nonempty ({x | g x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨n, hn⟩ : ∃ n, D.card = n := ⟨_, rfl⟩
  induction n generalizing h with
  | zero =>
    have hS : IsCompact {x | h x = 0} := hh.isCompact.of_isClosed_subset
      (isClosed_singleton.preimage hh.contMDiff.continuous) fun _ hx => hx.ge
    have := isCompact_iff_compactSpace.1 hS
    have := isConnected_iff_connectedSpace.1 hh.isConnected_zeros
    have hman := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hS
    have := hman.locallyPathConnectedSpace
    have := hman.t2Space
    have : PathConnectedSpace {x | h x = 0} :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hemp : IsEmpty (Fin D.card) := by
      rw [hn]
      infer_instance
    refine ⟨h, ⟨hh.contMDiff, hh.regular, isEmptyElim, isEmptyElim, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl⟩, hh, nonempty_homeomorph_sphere_of_homTwoCard_eq_one hman
      (manifoldBoundary_zeros_eq_empty hh.contMDiff hh.regular)
      (le_antisymm (hcard.trans_eq (by simp [hn])) (one_le_homTwoCard hman))⟩
  | succ n ih =>
    have hc0 : 0 < D.card := by omega
    obtain ⟨h₁, hc⟩ := (D.isMeridianChart ⟨0, hc0⟩).exists_isHandleCut hh.contMDiff hh.regular
      (D.height_pos _) (D.slab_subset _)
    set e := D.chart ⟨0, hc0⟩
    set τ := D.height ⟨0, hc0⟩
    have he : IsMeridianChart h e := D.isMeridianChart _
    have hcl : IsClosed (e '' slab τ) := D.isClosed_slab _
    -- the other discs, as discs of the cut side
    let f : Fin n → Fin D.card := fun i => Fin.cast hn.symm i.succ
    have hf0 : ∀ i, f i ≠ ⟨0, hc0⟩ := fun i hi => Nat.succ_ne_zero _ (congrArg Fin.val hi)
    have hsl : ∀ i, ∀ p ∈ slab (D.height (f i)), D.chart (f i) p ∉ e '' slab τ := fun i p hp hq =>
      disjoint_left.1 (D.pairwise_disjoint (hf0 i)) (mem_image_of_mem _ hp) hq
    have hU : ∀ i, IsOpen ((D.chart (f i)).source ∩ D.chart (f i) ⁻¹' (e '' slab τ)ᶜ) := fun i =>
      (D.chart (f i)).isOpen_inter_preimage hcl.isOpen_compl
    let D₁ : DiscSystem h₁ :=
      { card := n
        chart := fun i => (D.chart (f i)).restrOpen _ (hU i)
        height := fun i => D.height (f i)
        height_pos := fun i => D.height_pos _
        isMeridianChart := fun i => D.restr_isMeridianChart (hU i)
          (fun p hp => ⟨D.slab_subset _ ⟨closedBall_subset_closedBall
            (by linarith [D.height_pos (f i)]) hp.1, by
              rw [mem_singleton_iff.1 hp.2]; simp [(D.height_pos (f i)).le]⟩, hsl i p
            ⟨closedBall_subset_closedBall (by linarith [D.height_pos (f i)]) hp.1, by
              rw [mem_singleton_iff.1 hp.2]; simp [(D.height_pos (f i)).le]⟩⟩)
          fun p _ hp => ⟨hc.pos_iff _ hp.2, hc.eq_zero_iff _ hp.2⟩
        slab_subset := fun i p hp => ⟨D.slab_subset _ hp, D.slab_subset _ hp, hsl i p hp⟩
        pairwise_disjoint := fun i j hij => D.pairwise_disjoint fun e' => hij
          (Fin.succ_injective _ (Fin.cast_injective _ e')) }
    have hcases : ∀ i : Fin D.card, i = ⟨0, hc0⟩ ∨ ∃ j, i = f j := fun i => by
      by_cases hi : i.val = 0
      · exact Or.inl (Fin.ext hi)
      · exact Or.inr ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp [f]; omega)⟩
    have hrims : D.rims = (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 ∪ D₁.rims := by
      ext x
      simp only [DiscSystem.rims, mem_union, mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        rcases hcases i with rfl | ⟨j, rfl⟩
        exacts [Or.inl hx, Or.inr ⟨j, hx⟩]
      · rintro (hx | ⟨j, hx⟩)
        exacts [⟨_, hx⟩, ⟨f j, hx⟩]
    have hZ : IsClosed D₁.rims := isClosed_iUnion_of_finite fun i =>
      ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
        ((D₁.chart i).continuousOn.comp (by fun_prop) fun z hz =>
          D₁.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
    have hZs : Disjoint D₁.rims (e '' slab τ) := by
      refine disjoint_left.2 fun x hx hxs => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := D₁.disc_subset_slab i (D₁.rim_subset_disc i hi)
      exact hsl i p hp hxs
    have hconn₁ := isConnected_diff_rim D hconn ⟨0, hc0⟩
    have hh₁ := hc.isRegularSide he hh hconn₁
    have hcard₁ : homTwoCard {x // h₁ x = 0} ≤ 2 ^ (2 * n) := by
      have h4 := (hc.four_mul_homTwoCard_le he hh hconn₁).trans hcard
      rw [hn, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add] at h4
      linarith
    obtain ⟨g, hg, hgs, hgh⟩ := ih hh₁ D₁ (hc.isConnected_zeros_diff he hZ hZs (hrims ▸ hconn))
      hcard₁ rfl
    have hn₁ : ∀ p ∈ slab τ, e p ∉ D₁.slabs := fun p hp hm => by
      obtain ⟨i, q, hq, he'⟩ := mem_iUnion.1 hm
      exact hsl i q hq (he' ▸ mem_image_of_mem _ hp)
    have hout : ∀ x ∉ D.slabs, x ∉ D₁.slabs ∧ x ∉ e '' slab τ := fun x hx =>
      ⟨fun hm => hx (by
        obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hm
        exact D.mem_slabs hq), fun ⟨q, hq, he'⟩ => hx (he' ▸ D.mem_slabs hq)⟩
    refine ⟨g, ⟨hg.contMDiff, hg.regular, fun i p hp => ?_, fun i p hp => ?_, fun x hx =>
      (hg.pos_iff x (hout x hx).1).trans (hc.pos_iff x (hout x hx).2), fun x hx =>
      (hg.eq_zero_iff x (hout x hx).1).trans (hc.eq_zero_iff x (hout x hx).2)⟩, hgs, hgh⟩
    · rcases hcases i with rfl | ⟨j, rfl⟩
      · exact (hg.pos_iff _ (hn₁ p hp)).trans (hc.pos_iff_chart p (D.slab_subset _ hp))
      · exact hg.pos_iff_chart j p hp
    · rcases hcases i with rfl | ⟨j, rfl⟩
      · exact (hg.eq_zero_iff _ (hn₁ p hp)).trans (hc.eq_zero_iff_chart p (D.slab_subset _ hp))
      · exact hg.eq_zero_iff_chart j p hp

end ComparisonTheorems.SkeinHermitianForm
