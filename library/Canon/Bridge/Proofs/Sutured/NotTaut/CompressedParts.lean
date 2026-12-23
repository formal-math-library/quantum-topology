/-
The closed parts of a surface compressed along an essential rim.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.ClosedParts
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# Closed parts of a compressed surface

Let a compression chart compress a surface all of whose components meet the boundary along a rim
that bounds no disc in the surface.  A part of the compressed surface away from the boundary
consists of closed components, none of which is a sphere, so its Euler characteristic is not
positive.

## Main results

* `Canon.IsCompressionChart.exists_hasEulerChar_nonpos`: the bound.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IsCompressionChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A chart that compresses a surface compresses the component of its band, and the compressed
component is the compressed surface less the other components. -/
theorem component_rim (he : IsCompressionChart S e) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) : e (v, 0) ∈ S ∧
      IsCompressionChart (connectedComponentIn S (e (v, 0))) e ∧
      compressed (connectedComponentIn S (e (v, 0))) e =
        compressed S e \ (S \ connectedComponentIn S (e (v, 0))) ∧
      Disjoint (S \ connectedComponentIn S (e (v, 0))) e.target := by
  have hvs : (v, (0 : ℝ)) ∈ e.source := he.mem_source (by simp [hv]) (by simp)
  have hS : e (v, 0) ∈ S := (he.mem_iff _ hvs).2 hv
  have hJ : IsPathConnected (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))
  have hsph : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := sphere 0 1 ×ˢ Ioo (-1) 1
  have hBs : B ⊆ e.source := fun p hp =>
    he.mem_source (by simp [mem_sphere_zero_iff_norm.1 hp.1]) (abs_lt.2 hp.2)
  have hband : ∀ p ∈ e.source, e p ∈ S → e p ∈ connectedComponentIn S (e (v, 0)) := by
    intro p hp hpS
    have hc : IsPreconnected (e '' B) :=
      ((hsph.prod hJ).image' (e.continuousOn.mono hBs)).isConnected.isPreconnected
    have hmem : ∀ {q : EuclideanSpace ℝ (Fin 2) × ℝ}, q ∈ e.source → ‖q.1‖ = 1 →
        e q ∈ e '' B := fun {q} hq h =>
      mem_image_of_mem e ⟨mem_sphere_zero_iff_norm.2 h, abs_lt.1 (he.norm_lt_of_mem_source hq).2⟩
    refine hc.subset_connectedComponentIn (hmem hvs hv) ?_ (hmem hp ((he.mem_iff p hp).1 hpS))
    rintro _ ⟨q, hq, rfl⟩
    exact (he.mem_iff q (hBs hq)).2 (mem_sphere_zero_iff_norm.1 hq.1)
  have hsub := connectedComponentIn_subset S (e (v, 0))
  have hdisj : Disjoint (S \ connectedComponentIn S (e (v, 0))) e.target :=
    disjoint_left.2 fun x hx hxt => hx.2 (by
      rw [← e.right_inv hxt]
      exact hband _ (e.map_target hxt) (by rw [e.right_inv hxt]; exact hx.1))
  refine ⟨hS, ⟨he.source_eq, he.target_subset, fun p hp =>
    ⟨fun h => (he.mem_iff p hp).1 (hsub h), fun h => hband p hp ((he.mem_iff p hp).2 h)⟩⟩, ?_,
    hdisj⟩
  ext x
  constructor
  · rintro (⟨hxC, hxt⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨.inl ⟨hsub hxC, hxt⟩, fun h => h.2 hxC⟩
    · exact ⟨.inr ⟨q, hq, rfl⟩, fun h => disjoint_left.1 hdisj h (e.map_source hq.1)⟩
  · rintro ⟨⟨hxS, hxt⟩ | ⟨q, hq, rfl⟩, hne⟩
    · exact .inl ⟨not_not.1 fun h => hne ⟨hxS, h⟩, hxt⟩
    · exact .inr ⟨q, hq, rfl⟩

/-- A component of the compressed surface that avoids the boundary is not a sphere. -/
theorem not_nonempty_homeomorph_sphere_component (he : IsCompressionChart S e)
    (hS : IsSmoothTwoSidedSurface S) (hS' : IsSmoothTwoSidedSurface (compressed S e))
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ (𝓡∂ 3).boundary M).Nonempty)
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0}))) {y : M} (hy : y ∈ compressed S e)
    (hyb : Disjoint (connectedComponentIn (compressed S e) y) ((𝓡∂ 3).boundary M)) :
    ¬ Nonempty (connectedComponentIn (compressed S e) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨φ⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set Y := connectedComponentIn (compressed S e) y
  have hYc : IsConnected Y := isConnected_connectedComponentIn_iff.2 hy
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨hp, heC, hT, hdisj⟩ := he.component_rim hv
  set C := connectedComponentIn S (e (v, 0))
  have hsub : C ⊆ S := connectedComponentIn_subset _ _
  -- the component lies in the compressed component
  have hYne : Y.Nonempty := hYc.nonempty
  have hrest : IsClosed (S \ C) := (hS.isClosed_component _).2
  have hTcl : IsClosed (compressed C e) := heC.isClosed_compressed (hS.isClosed_component _).1
  have hcov : Y ⊆ (S \ C) ∪ compressed C e := fun z hz => (em (z ∈ S \ C)).imp id fun h =>
    hT ▸ ⟨connectedComponentIn_subset _ _ hz, h⟩
  have hemp : Y ∩ ((S \ C) ∩ compressed C e) = ∅ := eq_empty_of_forall_notMem fun z hz =>
    (hT ▸ hz.2.2 : z ∈ compressed S e \ (S \ C)).2 hz.2.1
  have hYT : Y ⊆ compressed C e := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hYc.isPreconnected) (S \ C)
      (compressed C e) hrest hTcl hcov hemp with h | h
    · obtain ⟨z, hz⟩ := hYne
      have hzS := (h hz).1
      have hKS : connectedComponentIn S z ⊆ S \ C := fun w hw => ⟨connectedComponentIn_subset _ _
        hw, fun hwC => (h hz).2 (by
          show z ∈ connectedComponentIn S _
          rw [connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
          exact mem_connectedComponentIn hzS)⟩
      have hKY : connectedComponentIn S z ⊆ Y := by
        rw [show Y = connectedComponentIn (compressed S e) z from connectedComponentIn_eq hz]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hzS) fun w hw =>
            .inl ⟨(hKS hw).1, disjoint_left.1 hdisj (hKS hw)⟩
      obtain ⟨w, hw, hwb⟩ := hbd z hzS
      exact absurd hwb (disjoint_left.1 hyb (hKY hw))
    · exact h
  have hTsub : compressed C e ⊆ compressed S e := hT ▸ sdiff_subset
  have hYeq : Y = connectedComponentIn (compressed C e) y := (hYc.isPreconnected
    |>.subset_connectedComponentIn (mem_connectedComponentIn hy) hYT).antisymm
      (connectedComponentIn_mono y hTsub)
  have hC' : IsSmoothTwoSidedSurface (compressed C e) :=
    hS'.of_isClosed hTsub hTcl (by
      rw [hT, Set.sdiff_sdiff_right_self]
      exact hS'.1.inter hrest)
  have hyT : y ∈ compressed C e := hYT (mem_connectedComponentIn hy)
  have hall := heC.connectedComponentIn_compressed_of_sphere
    (isConnected_connectedComponentIn_iff.2 hp) hC'.isTopologicalManifoldWithBoundary
    (fun z hz => not_not.1 fun hb => by
      have hzb := (hC'.mem_boundary_iff z).1 hb
      rw [manifoldBoundary_eq_boundary] at hzb
      refine disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset ?_) hzb
      rcases hz with h | h
      · exact h ▸ e.map_source (he.centre_mem_source (abs_of_pos centreHeight.pos))
      · exact (show (z : M) = _ from h) ▸ e.map_source (he.centre_mem_source
          (by rw [abs_neg, abs_of_pos centreHeight.pos])))
    (fun ⟨f, hf, hfS, hrim⟩ => hno ⟨f, hf, hfS.trans hsub, hrim⟩) hyT
    ((Homeomorph.setCongr hYeq.symm).trans φ)
  obtain ⟨b, hbC, hb⟩ := hbd _ hp
  refine disjoint_left.1 hyb ?_ hb
  rw [hYeq, hall]
  exact .inl ⟨hbC, fun ht =>
    disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset ht) hb⟩

/-- A part of the compressed surface that avoids the boundary has an Euler characteristic, not
positive. -/
theorem exists_hasEulerChar_nonpos (he : IsCompressionChart S e)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hS : IsSmoothTwoSidedSurface S)
    (hS' : IsSmoothTwoSidedSurface (compressed S e))
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ (𝓡∂ 3).boundary M).Nonempty)
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0}))) {U : Set M} (hU : U ⊆ compressed S e)
    (hUc : IsClosed U) (hUo : ∃ O, IsOpen O ∧ U = compressed S e ∩ O)
    (hUb : Disjoint U ((𝓡∂ 3).boundary M)) :
    ∃ χ, HasEulerChar U χ ∧ χ ≤ 0 :=
  hS'.exists_hasEulerChar_nonpos o hU hUc hUo hUb fun _ hy =>
    he.not_nonempty_homeomorph_sphere_component hS hS' hbd hno (hU hy) <| hUb.mono_left <|
      (IsSmoothTwoSidedSurface.connectedComponentIn_eq_of_part hU hUc hUo hy).le.trans
        (connectedComponentIn_subset _ _)

end Canon.IsCompressionChart

end
