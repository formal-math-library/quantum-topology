/-
Sides each of whose components has connected edge, and the outside of such a side in the sphere.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Embedding
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.SeparatedOutside
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Components with connected edges

A compact side has finitely many components.  If each has connected edge and the side embeds in
the three-sphere, the outside of its image is connected.

## Main results

* `FarFloer.Sutured.TautFlow.finite_components`
* `FarFloer.Sutured.TautFlow.HasConnectedEdges.isPreconnected_compl_image`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

/-- Every component of the side meets the edge in a preconnected set. -/
def HasConnectedEdges {N : Type*} [TopologicalSpace N] (h : N → ℝ) : Prop :=
  ∀ x, 0 ≤ h x → IsPreconnected (connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0})

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A compact side has finitely many components. -/
theorem finite_components (hh : IsCompactSide h) :
    (connectedComponentIn {y | 0 ≤ h y} '' {y | 0 ≤ h y}).Finite := by
  have := hh.locallyPathConnectedSpace
  have : CompactSpace {y | 0 ≤ h y} := isCompact_iff_compactSpace.1 hh.isCompact
  have := finite_connectedComponents {y | 0 ≤ h y}
  have key : ∀ x : {y | 0 ≤ h y},
      connectedComponentIn {y | 0 ≤ h y} x = Subtype.val '' connectedComponent x :=
    fun x => connectedComponentIn_eq_image x.2
  refine (finite_range fun c : ConnectedComponents {y | 0 ≤ h y} =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk ⟨x, hx⟩, by
    simp only [connectedComponents_preimage_singleton, key ⟨x, hx⟩]⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A local diffeomorphism carries neighbourhoods onto neighbourhoods. -/
theorem map_nhds_eq_of_isLocalDiffeomorphAt {F : N → SphereThree} {x : N}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) : map F (𝓝 x) = 𝓝 (F x) := by
  obtain ⟨Φ, hx, he⟩ := h
  rw [he hx, map_congr (eventually_of_mem (Φ.open_source.mem_nhds hx) he)]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx

variable [T2Space N] [SigmaCompactSpace N]

/-- The outside of the image of a side with connected edges is preconnected. -/
theorem HasConnectedEdges.isPreconnected_compl_image (hc : HasConnectedEdges h)
    (hh : IsCompactSide h) {F : N → SphereThree} {U : Set N} (hU : IsOpen U)
    (hsub : {y | 0 ≤ h y} ⊆ U) (hinj : InjOn F U)
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    IsPreconnected (F '' {y | 0 ≤ h y})ᶜ := by
  have := hh.locallyPathConnectedSpace
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  set X := {y | 0 ≤ h y}
  set 𝒞 := connectedComponentIn X '' X
  have : Finite 𝒞 := finite_components hh
  have hcX : ∀ c : 𝒞, (c : Set N) ⊆ X := by
    rintro ⟨_, y, hy, rfl⟩
    exact connectedComponentIn_subset X y
  have hcU : ∀ c : 𝒞, (c : Set N) ⊆ U := fun c => (hcX c).trans hsub
  have hFc : ContinuousOn F U := fun x hx =>
    (hd x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hk : ∀ c : 𝒞, ∃ k, IsCompactSide k ∧ {y | 0 ≤ k y} = (c : Set N) ∧
      {y | k y = 0} = (c : Set N) ∩ {y | h y = 0} := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨k, hk, hk0, -, hke⟩ := hh.exists_component hy
    exact ⟨k, hk, hk0, hke⟩
  choose k hk hkc hke using hk
  have hunion : F '' X = ⋃ c : 𝒞, F '' c := by
    rw [← image_iUnion]
    refine congrArg _ (Subset.antisymm (fun x hx => mem_iUnion.2
      ⟨⟨_, x, hx, rfl⟩, mem_connectedComponentIn hx⟩) (iUnion_subset hcX))
  rw [hunion]
  refine isPreconnected_compl_iUnion (fun c => ?_) (fun c c' hne => ?_) (fun c b hb O hO => ?_)
    fun c => ?_
  · exact ((hkc c ▸ (hk c).isCompact).image_of_continuousOn (hFc.mono (hcU c))).isClosed
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    obtain rfl := hinj (hcU c' hx') (hcU c hx) he
    refine hne (Subtype.ext ?_)
    obtain ⟨y, hy, hyc⟩ := c.2
    obtain ⟨y', hy', hyc'⟩ := c'.2
    have e₁ : connectedComponentIn X y = connectedComponentIn X x' :=
      connectedComponentIn_eq (hyc.ge hx)
    have e₂ : connectedComponentIn X y' = connectedComponentIn X x' :=
      connectedComponentIn_eq (hyc'.ge hx')
    rw [← hyc, ← hyc', e₁, e₂]
  · obtain ⟨x, hx, rfl⟩ := hb
    obtain ⟨W, hWO, hW, hxW, hWc⟩ := exists_subset_isPreconnected_diff (hk c)
      ((hkc c).ge hx : x ∈ {y | 0 ≤ k c y}) (O := U ∩ F ⁻¹' O) (inter_mem (hU.mem_nhds (hcU c hx))
        ((hd x (hcU c hx)).contMDiffAt.continuousAt hO))
    rw [hkc] at hWc
    refine ⟨F '' W, image_subset_iff.2 fun y hy => (hWO hy).2, ?_, mem_image_of_mem F hxW, ?_⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_nhds_eq_of_isLocalDiffeomorphAt (hd y (hWO hy).1)]
      exact image_mem_map (hW.mem_nhds hy)
    · rw [show F '' W \ F '' c = F '' (W \ c) from Subset.antisymm (fun z ⟨⟨y, hy, hz⟩, hn⟩ =>
          ⟨y, ⟨hy, fun hyc => hn (hz ▸ mem_image_of_mem F hyc)⟩, hz⟩)
        (image_subset_iff.2 fun y hy => ⟨mem_image_of_mem F hy.1, fun ⟨y', hy', he⟩ =>
          hy.2 (hinj (hcU c hy') (hWO hy.1).1 he ▸ hy')⟩)]
      exact hWc.image F (hFc.mono fun y hy => (hWO hy.1).1)
  · have hfr : (c : Set N) ∩ closure (c : Set N)ᶜ = (c : Set N) ∩ {y | h y = 0} := by
      rw [← hke c, ← hkc c]
      ext x
      rw [closure_compl, (hk c).interior_eq]
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
      constructor
      · exact fun hx => le_antisymm hx.2 hx.1
      · exact fun hx => ⟨hx.ge, hx.le⟩
    have himg : F '' c ∩ closure (F '' (c : Set N))ᶜ = F '' (c ∩ closure (c : Set N)ᶜ) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds] at hz ⊢
        refine fun hm => hz ?_
        rw [← map_nhds_eq_of_isLocalDiffeomorphAt (hd x (hcU c hx))]
        exact image_mem_map hm
      · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
        refine ⟨mem_image_of_mem F hx, ?_⟩
        rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds] at hxc ⊢
        refine fun hm => hxc ?_
        filter_upwards [(hd x (hcU c hx)).contMDiffAt.continuousAt hm,
          hU.mem_nhds (hcU c hx)] with y hy hyU
        obtain ⟨y', hy', he⟩ := hy
        exact hinj (hcU c hy') hyU he ▸ hy'
    rw [himg, hfr]
    obtain ⟨y, hy, hyc⟩ := c.2
    exact ((hyc ▸ hc y hy :)).image F (hFc.mono (inter_subset_left.trans (hcU c)))

end FarFloer.Sutured.TautFlow

end
