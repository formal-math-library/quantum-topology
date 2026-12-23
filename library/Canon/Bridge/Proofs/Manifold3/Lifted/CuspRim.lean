/-
The rim of a cut inside a part of the boundary, lifted.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Lifted.Curves
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# The rim inside a part of the boundary

The rim of a two-sided surface consists of circles.  A lifted surface that meets a lifted component
of a part of the boundary in a connected set meets it in one component of the lifted rim inside the
part, and if no point of that component is a limit of rim outside the part, this is a whole
component of the lifted rim, so it lies over a circle.

## Main results

* `Canon.TwoSidedCut.hasArcs_rim`: the rim is a closed one-manifold.
* `Canon.TwoSidedCut.inter_pieceSet_eq`: one component.
* `Canon.TwoSidedCut.component_rim_eq`: a whole component of the lifted rim.
* `Canon.TwoSidedCut.exists_periodic_rim`: it is a periodic curve.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold Filter

namespace Canon.TwoSidedCut

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} (C : TwoSidedCut X)

/-- The rim of a surface is a closed one-manifold. -/
theorem hasArcs_rim (hS : IsTopologicalManifold 2 C.surface) :
    HasArcs ↥(C.surface ∩ boundary 3 X) := by
  let e : boundary 2 C.surface ≃ₜ ↥(C.surface ∩ boundary 3 X) :=
    { toFun := fun s => ⟨s.1, s.1.2, (C.mem_boundary_iff hS s.1).2 s.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, (C.mem_boundary_iff hS _).1 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine HasArcs.of_homeomorph (fun s => ?_) e
  obtain ⟨Φ, hs⟩ := exists_chart_boundary (n := 1) s
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ s) (Φ.map_source hs)
  let ι : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (boundary 2 C.surface) :=
    (OpenPartialHomeomorph.univBall (Φ s) r).trans Φ.symm
  have hsrc : ψ.source = univ := by
    refine eq_univ_of_forall fun z => ⟨by simp, hball ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (Φ s) hr]
    exact (OpenPartialHomeomorph.univBall (Φ s) r).map_source (by simp)
  refine ⟨ψ ∘ ι, (ψ.isOpenEmbedding hsrc).comp ι.isOpenEmbedding, ι.symm 0, ?_⟩
  simp [ψ, Φ.left_inv hs]

variable {C}
variable (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

/-- **One component**: what a lifted piece has of a lifted component of `K`, if that is
connected. -/
theorem inter_pieceSet_eq {K : Set X}
    (honce : ∀ u v : W, IsPreconnected
      (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v))
    {w z : W} {e : Piece (p w₀) C.surface} (hz : z ∈ connectedComponentIn (p ⁻¹' K) w)
    (he : z ∈ hp.pieceSet w₀ e) :
    connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e =
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z := by
  have hzK : p z ∈ K := connectedComponentIn_subset (p ⁻¹' K) w hz
  refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn ?_ ⟨hz, he⟩
    fun y hy => ⟨hy.2.1, connectedComponentIn_subset (p ⁻¹' K) w hy.1⟩)
    (subset_inter ?_ ?_)
  · have h := honce z w
    rw [C.connectedComponentIn_preimage_surface hp w₀ he.1, he.2] at h
    rwa [inter_comm]
  · rw [connectedComponentIn_eq hz]
    exact connectedComponentIn_mono z (preimage_mono inter_subset_right)
  · exact C.subset_pieceSet_of_isPreconnected hp w₀ isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_left))
      ⟨z, mem_connectedComponentIn (F := p ⁻¹' (C.surface ∩ K)) ⟨he.1, hzK⟩, he⟩

omit [LocallyPathConnectedSpace W] in
include hp in
/-- **A whole component of the lifted rim**, if the rim leaves `K` at none of its points. -/
theorem component_rim_eq [T2Space X] (hS : IsTopologicalManifold 2 C.surface) {K : Set X}
    (hK : IsClosed K) (hKb : K ⊆ boundary 3 X) {z : W} (hz : p z ∈ C.surface ∩ K)
    (hstay : ∀ y ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z,
      y ∉ closure (p ⁻¹' ((C.surface ∩ boundary 3 X) \ K))) :
    connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z =
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z := by
  have := (C.hasArcs_rim hS).locallyConnectedSpace
  set R := p ⁻¹' (C.surface ∩ boundary 3 X)
  set J := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z
  have : LocallyConnectedSpace ↥R :=
    (hp.isCoveringMap.restrictPreimage _).isLocalHomeomorph.locallyConnectedSpace
  have hJR : J ⊆ R := (connectedComponentIn_subset _ _).trans
    (preimage_mono (inter_subset_inter_right _ hKb))
  have hzJ : z ∈ J := mem_connectedComponentIn (F := p ⁻¹' (C.surface ∩ K)) hz
  have hzR : z ∈ R := hJR hzJ
  refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_mono z
    (preimage_mono (inter_subset_inter_right _ hKb)))
  rw [connectedComponentIn_eq_image hzR] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  have hclopen : IsClopen (Subtype.val ⁻¹' J : Set ↥R) := by
    refine ⟨IsClosed.preimage continuous_subtype_val ?_, isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
    · rw [show J = connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z from rfl,
        connectedComponentIn_eq_image (show z ∈ p ⁻¹' (C.surface ∩ K) from hz)]
      exact ((C.isCompact.isClosed.inter hK).preimage hp.isCoveringMap.continuous
        ).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have hev : ∀ᶠ v : R in 𝓝 u, p v ∈ C.surface ∩ K := by
      have h : (closure (p ⁻¹' ((C.surface ∩ boundary 3 X) \ K)))ᶜ ∈ 𝓝 u.1 :=
        isClosed_closure.isOpen_compl.mem_nhds (hstay u.1 hu)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h] with v hv
      exact ⟨v.2.1, by_contra fun hvK => hv (subset_closure ⟨v.2, hvK⟩)⟩
    obtain ⟨V, ⟨hVo, huV, hVc⟩, hVK⟩ :=
      (LocallyConnectedSpace.open_connected_basis u).mem_iff.1 hev
    refine mem_of_superset (hVo.mem_nhds huV) fun v hv => ?_
    have hsub : Subtype.val '' V ⊆ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) u.1 :=
      (hVc.isPreconnected.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨u, huV, rfl⟩ (image_subset_iff.2 fun a ha => hVK ha)
    show v.1 ∈ J
    rw [show J = _ from connectedComponentIn_eq hu]
    exact hsub ⟨v, hv, rfl⟩
  exact hclopen.connectedComponent_subset (x := ⟨z, hzR⟩) hzJ hy

include hp in
/-- **A periodic curve**: a component of the lifted rim, moved forward one turn by a deck
transformation. -/
theorem exists_periodic_rim [T2Space X] (hS : IsTopologicalManifold 2 C.surface) {z : W}
    (hz : p z ∈ C.surface ∩ boundary 3 X) :
    ∃ (θ : ℝ → W) (c : deckTransformations p), Continuous θ ∧ θ 0 = z ∧
      range θ = connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z ∧
      (∀ s, θ (s + 1) = c • θ s) ∧ (∀ s s', p (θ s) = p (θ s') → ∃ n : ℤ, s - s' = n) ∧
      (¬ IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z) → c ≠ 1) := by
  set R := C.surface ∩ boundary 3 X
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hR : IsCompact R := by
    rw [show R = Subtype.val '' boundary 2 C.surface from Subset.antisymm
      (fun x hx => ⟨⟨x, hx.1⟩, (C.mem_boundary_iff hS ⟨x, hx.1⟩).1 hx.2, rfl⟩)
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s.2, (C.mem_boundary_iff hS s).2 hs⟩)]
    exact (isClosed_boundary_of_forall_exists_chart fun s =>
      hS.exists_halfSpace_chart s).isCompact.image continuous_subtype_val
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  obtain ⟨-, ⟨e⟩⟩ := (C.hasArcs_rim hS).connectedComponent_circle ⟨p z, hz⟩
  set J := connectedComponentIn R (p z)
  let e' : J ≃ₜ Circle :=
    ((Homeomorph.setCongr (connectedComponentIn_eq_image hz)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans e
  have hJ : connectedComponentIn (p ⁻¹' R) z = connectedComponentIn (p ⁻¹' J) z := by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (F := p ⁻¹' R) hz) fun y hy => ?_)
      (connectedComponentIn_mono z (preimage_mono (connectedComponentIn_subset _ _)))
    exact (isPreconnected_connectedComponentIn.image p hp.isCoveringMap.continuous.continuousOn
      ).subset_connectedComponentIn ⟨z, mem_connectedComponentIn (F := p ⁻¹' R) hz, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset p R))
      ⟨y, hy, rfl⟩
  rw [hJ]
  exact hp.exists_periodic_lift e' (mem_connectedComponentIn hz)

end Canon.TwoSidedCut

end
