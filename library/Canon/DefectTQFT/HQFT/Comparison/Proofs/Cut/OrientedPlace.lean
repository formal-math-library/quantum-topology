/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.RealFundamentalClass

/-!
# Orientation of a system read through an embedding

An injective map of a compact connected manifold with boundary into another manifold that is
smooth and preserves orientation at one inner point preserves it at every inner point, in the
sense of local cycles.  So a system on the first manifold is oriented when its chain, carried to
the second, is a local cycle of the orientation at the image of one inner point.

## Main results

* `FieldTheoryResults.CutOrientation.isOriented_of_push`: orientation read through an embedding.
-/

open Set Function Filter AlgebraicTopology Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.TetraSystem

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]

/-- Two inner points of a compact connected manifold with boundary lie in one compact connected
set of inner points. -/
theorem exists_compact_connected_interior {x y : M} (hx : (𝓡∂ 3).IsInteriorPoint x)
    (hy : (𝓡∂ 3).IsInteriorPoint y) :
    ∃ K : Set M, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K ∧ K ⊆ (𝓡∂ 3).interior M := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hc : IsConnected ((𝓡∂ 3).interior M) := ⟨⟨x, hx⟩, isPreconnected_interior⟩
  obtain ⟨γ, hγ⟩ := ((((𝓡∂ 3).isOpen_interior
    (by simp : (∞ : ℕ∞ω) ≠ 0)).isConnected_iff_isPathConnected).1 hc).joinedIn x hx y hy
  exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ⟨1, γ.target⟩, range_subset_iff.2 hγ⟩

variable {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) N}
  {U : TetraSystem M ((𝓡∂ 3).boundary M)}

/-- **A system is oriented when an embedding carries it to a local cycle**: the map is injective,
keeps inner points inside and is smooth and orientation preserving at one inner point. -/
theorem isOriented_of_push (f : C(M, N)) (hf : Injective f)
    (hint : ∀ z, (𝓡∂ 3).IsInteriorPoint z → (𝓡∂ 3).IsInteriorPoint (f z)) {m : M}
    (hm : (𝓡∂ 3).IsInteriorPoint m) (hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f m)
    (hor : o.PreservesAt o' f m) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x)
    (h : Manifold.IsLocalCycleAt o' (singularChainPush 3 f U.chain) (f x)) : U.IsOriented o := by
  refine isOriented_of_isLocalCycleAt hx ?_
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨K, hK, hKc, hxK, hmK, hKi⟩ := exists_compact_connected_interior hx hm
  obtain ⟨K', hK', hKK', hK'i⟩ := exists_compact_between hK
    ((𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)) hKi
  obtain ⟨z₀, hz₀, hloc⟩ := Manifold.exists_forall_isLocalCycleAt o hn hK' hK'i
  have hxK' : x ∈ K' := interior_subset (hKK' hxK)
  -- the carried cycle is one at the image of the point where the map is smooth
  have hm' : Manifold.IsLocalCycleAt o' (singularChainPush 3 f z₀) (f m) :=
    (hloc m (interior_subset (hKK' hmK))).push hn f hm (hint m hm) hd hor fun y e => hf e
  -- and so all along the connected set
  set B : Set N := f '' (interior K')ᶜ
  have hB : IsClosed B :=
    ((isOpen_interior.isClosed_compl).isCompact.image f.continuous).isClosed
  set Ω : Set N := connectedComponentIn ((𝓡∂ 3).interior N ∩ Bᶜ) (f m)
  have hΩo : IsOpen Ω :=
    (((𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).inter
      hB.isOpen_compl).connectedComponentIn
  have hsub : f '' K ⊆ (𝓡∂ 3).interior N ∩ Bᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hint z (hKi hz), fun ⟨z', hz', e⟩ => hz' (hf e ▸ hKK' hz)⟩
  have hKΩ : f '' K ⊆ Ω :=
    (hKc.image f f.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f hmK) hsub
  have hbd : singularChainBoundary N 3 (singularChainPush 3 f z₀) ∈
      singularChainsIn N Ωᶜ (3 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ f (S := K'ᶜ) (T := Ωᶜ)
      (fun z hz (hzΩ : f z ∈ Ω) => ?_) hz₀
    exact (connectedComponentIn_subset _ _ hzΩ).2
      ⟨z, fun h => hz (interior_subset h), rfl⟩
  have hx' : Manifold.IsLocalCycleAt o' (singularChainPush 3 f z₀) (f x) :=
    hm'.of_isPreconnected hn hΩo isPreconnected_connectedComponentIn
      (fun y hy => (connectedComponentIn_subset _ _ hy).1) hbd
      (hKΩ (mem_image_of_mem f hmK)) (hKΩ (mem_image_of_mem f hxK))
  -- the chain of the system is that cycle at the point
  have hxb : x ∉ (𝓡∂ 3).boundary M := fun hb =>
    disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := M)) hx hb
  obtain ⟨l, hl⟩ := (hloc x hxK').exists_homologousRel_zsmul hn hx (c := U.chain)
    (singularChainsIn_mono (subset_compl_singleton_iff.2 hxb) _
      (U.boundary_chain_mem
        (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))))
  have hpush := hl.singularChainPush_compl hf (K := {x})
  rw [image_singleton, map_zsmul] at hpush
  have hl₁ : l = 1 := by
    by_contra hne
    refine hx'.zsmul_not_homologousRel_zero hn (hint x hx) (N := l - 1) (sub_ne_zero.2 hne) ?_
    have e := (hpush.trans (h.homologousRel hn (hint x hx) hx')).symm
    have e' := e.sub_zero
    rwa [sub_smul, one_smul]
  rw [hl₁, one_smul] at hl
  exact (hloc x hxK').of_homologousRel hl

end FieldTheoryResults.CutOrientation

end
