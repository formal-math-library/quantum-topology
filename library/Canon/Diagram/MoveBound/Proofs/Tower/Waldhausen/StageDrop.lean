/-
The stages of the components of a target and what a cut leaves of them.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Topology.ThreeManifold.Moise.Proofs
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents

/-!
# Stages of the components

A component of a compact manifold whose boundary is injective on fundamental groups is a stage if
its boundary has no sphere, and a simply connected component with boundary contains no stage.  If
a map to the circle lifts on a subspace into which discs retreat, and has no lift on the boundary
of any component that is a stage, the subspace has fewer stages in a chain.

## Main results

* `LowDimensionalTopology.Tower.isCutStage_component`: when a component is a stage.
* `LowDimensionalTopology.Tower.not_isCutStage_of_simplyConnected`: no stage in a simply connected component.
* `LowDimensionalTopology.Tower.HasStagesLE.of_cut`: chains are shorter after a cut.
* `LowDimensionalTopology.Tower.stages_drop_of_class`: the stages drop in what a cut of a target leaves.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology TopManifold
open scoped Manifold ContDiff
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {Y : Type*} [TopologicalSpace Y]

/-- The edge of the whole space is its boundary. -/
theorem edgeSet_univ : edgeSet (univ : Set Y) = boundary 3 Y :=
  image_boundary (Homeomorph.Set.univ Y)

/-- The edge of an open set is the part of the boundary in it. -/
theorem edgeSet_of_isOpen {U : Set Y} (hU : IsOpen U) : edgeSet U = U ∩ boundary 3 Y := by
  rw [edgeSet, boundary_subtype_of_isOpen hU, Subtype.image_preimage_coe]

/-- A component of a manifold is open and closed. -/
theorem isClopen_component (hY : IsTopologicalManifold 3 Y) (x : Y) :
    IsClopen (connectedComponent x) :=
  have := hY.toOther.locallyPathConnectedSpace
  ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- The components of the part of a set in a component of the space are those of the set. -/
theorem connectedComponentIn_component_inter {B : Set Y} {x y : Y}
    (hy : y ∈ connectedComponent x ∩ B) :
    connectedComponentIn (connectedComponent x ∩ B) y = connectedComponentIn B y := by
  refine (connectedComponentIn_mono y inter_subset_right).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy.2) fun z hz => ⟨?_, connectedComponentIn_subset _ _ hz⟩)
  rw [connectedComponent_eq hy.1]
  exact isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn hy.2) hz

/-- A disc with a point in a component lies in it. -/
theorem mapsTo_component {f : ℂ → Y} (hf : ContinuousOn f (closedBall 0 1)) {x : Y}
    (hS : MapsTo f (sphere 0 1) (connectedComponent x)) :
    MapsTo f (closedBall 0 1) (connectedComponent x) := by
  intro z hz
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
  rw [connectedComponent_eq (hS h1)]
  exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image f hf).subset_connectedComponent
    (mem_image_of_mem f (sphere_subset_closedBall h1)) (mem_image_of_mem f hz)

/-- **A component without sphere in its boundary is a stage.** -/
theorem isCutStage_component [CompactSpace Y] (hY : IsTopologicalManifold 3 Y)
    (hd : DiscsRetreat univ (edgeSet (univ : Set Y))) (x : Y)
    (hns : ∀ y ∈ connectedComponent x ∩ boundary 3 Y,
      IsEmpty (connectedComponentIn (boundary 3 Y) y ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsCutStage (connectedComponent x) where
  isCompact := (isClopen_component hY x).1.isCompact
  isConnected := isConnected_connectedComponent
  isManifold := hY.of_isOpen (isClopen_component hY x).2
  discsRetreat f hf _ hfS := ⟨f, hf, mapsTo_component hf hfS, fun _ _ => rfl⟩
  discsRetreat_edge := by
    rw [edgeSet_of_isOpen (isClopen_component hY x).2]
    intro f hf _ hfS
    obtain ⟨f', hf', hf'S, he⟩ := hd f hf (mapsTo_univ _ _) fun z hz =>
      edgeSet_univ.symm.subset (hfS hz).2
    exact ⟨f', hf', fun z hz => ⟨mapsTo_component hf' (fun w hw => he hw ▸ (hfS hw).1) hz,
      edgeSet_univ.subset (hf'S hz)⟩, he⟩
  not_sphere y hy := by
    rw [edgeSet_of_isOpen (isClopen_component hY x).2] at hy ⊢
    rw [connectedComponentIn_component_inter hy]
    exact hns y hy

/-- A stage in a manifold without edge is open. -/
theorem IsCutStage.isOpen_of_edgeSet_eq_empty (hY : IsTopologicalManifold 3 Y) {W : Set Y}
    (hW : IsCutStage W) (he : edgeSet W = ∅) : IsOpen W := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hy' : (⟨y, hy⟩ : W) ∈ Canon.manifoldInterior 3 W := by
    rw [← hW.isManifold.compl_boundary_eq_other]
    exact fun h => (he.subset ⟨_, h, rfl⟩).elim
  obtain ⟨e, hxe⟩ := hy'
  obtain ⟨ho, -⟩ := Canon.isOpen_image_and_subset_manifoldInterior hY.toOther e.open_target
    (f := fun v => (e.symm v : Y)) (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
    fun a ha b hb h => e.symm.injOn ha hb (Subtype.ext h)
  refine Filter.mem_of_superset (ho.mem_nhds ⟨e ⟨y, hy⟩, e.map_source hxe, ?_⟩) ?_
  · simp [e.left_inv hxe]
  · rintro _ ⟨v, -, rfl⟩
    exact (e.symm v).2

/-- **A simply connected component with boundary contains no stage.** -/
theorem not_isCutStage_of_simplyConnected (hY : IsTopologicalManifold 3 Y) {x : Y}
    [SimplyConnectedSpace (connectedComponent x)]
    (hne : (connectedComponent x ∩ boundary 3 Y).Nonempty) {W : Set Y}
    (hW : W ⊆ connectedComponent x) : ¬ IsCutStage W := fun h => by
  have := hY.t2Space
  by_cases he : edgeSet W = ∅
  · have hWC : W = connectedComponent x := by
      obtain ⟨w, hw⟩ := h.isConnected.nonempty
      refine hW.antisymm ?_
      rw [connectedComponent_eq (hW hw)]
      exact IsClopen.connectedComponent_subset
        ⟨h.isCompact.isClosed, h.isOpen_of_edgeSet_eq_empty hY he⟩ hw
    rw [hWC, edgeSet_of_isOpen (isClopen_component hY x).2] at he
    exact hne.ne_empty he
  obtain ⟨e, hee⟩ := nonempty_iff_ne_empty.2 he
  -- the component of a point of the edge, as a surface
  set E := ↥(edgeSet W)
  obtain ⟨hB, hB'⟩ := h.isManifold.boundary
  let φ : boundary 3 W ≃ₜ E := IsEmbedding.subtypeVal.homeomorphImage _
  have hE : IsTopologicalManifold 2 E := hB.of_homeomorph φ
  have hE' : boundary 2 E = ∅ := by rw [← image_boundary φ, hB', image_empty]
  have := hE.toOther.locallyPathConnectedSpace
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  have : CompactSpace (boundary 3 W) := isCompact_iff_compactSpace.1 (by
    rw [h.isManifold.boundary_eq_other]
    exact Canon.isClosed_manifoldBoundary.isCompact)
  have : CompactSpace E := φ.compactSpace
  set Q := connectedComponent (⟨e, hee⟩ : E)
  have hQo : IsOpen Q := isOpen_connectedComponent
  have hQ : IsTopologicalManifold 2 Q := hE.of_isOpen hQo
  have : CompactSpace Q := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have := hQ.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hQ' : Canon.manifoldInterior 2 Q = univ := by
    rw [← hQ.compl_boundary_eq_other, boundary_subtype_of_isOpen hQo, hE', preimage_empty,
      compl_empty]
  have hKQ : connectedComponentIn (edgeSet W) e = Subtype.val '' Q :=
    connectedComponentIn_eq_image hee
  have : SimplyConnectedSpace Q := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun a p => Canon.homotopic_refl_of_nullhomotopic_circleCurve <| by
      let K := connectedComponentIn (edgeSet W) e
      have hKC : K ⊆ connectedComponent x :=
        (connectedComponentIn_subset _ _).trans ((edgeSet_subset W).trans hW)
      let γK : C(Circle, K) := ⟨fun z => ⟨((p.circleCurve z : E) : Y),
        hKQ.symm.subset ⟨_, (p.circleCurve z).2, rfl⟩⟩,
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          p.circleCurve.continuous)).subtype_mk _⟩
      let γC : C(Circle, connectedComponent x) :=
        ⟨fun z => ⟨(γK z : Y), hKC (γK z).2⟩,
          (continuous_subtype_val.comp γK.continuous).subtype_mk _⟩
      let j : C(connectedComponent x, (univ : Set Y)) :=
        ⟨fun z => ⟨z, mem_univ _⟩, continuous_subtype_val.subtype_mk _⟩
      have hnull := ((h.discsRetreat.trans h.discsRetreat_edge (edgeSet_subset W)).component
        ⟨e, rfl⟩).nullhomotopic γK (j.comp γC) (fun z => rfl)
          ((Canon.nullhomotopic_of_simplyConnectedSpace γC).comp_right j)
      have hmem : ∀ z : K, (⟨z, connectedComponentIn_subset _ _ z.2⟩ : E) ∈ Q := fun z => by
        obtain ⟨b, hb, hbz⟩ := hKQ.subset z.2
        rwa [← show b = (⟨z, connectedComponentIn_subset _ _ z.2⟩ : E) from Subtype.ext hbz]
      let i : C(K, Q) := ⟨fun z => ⟨⟨z, connectedComponentIn_subset _ _ z.2⟩, hmem z⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      rw [show p.circleCurve = i.comp γK from ContinuousMap.ext fun z => rfl]
      exact hnull.comp_right i⟩
  obtain ⟨ψ⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hQ'
  exact (h.not_sphere e hee).false
    (((Homeomorph.setCongr hKQ).trans (IsEmbedding.subtypeVal.homeomorphImage Q).symm).trans ψ)

/-- A stage leaves room for no chain. -/
theorem HasStagesLE.one_le {j : ℕ} (h : HasStagesLE Y j) {W : Set Y} (hW : IsCutStage W) :
    1 ≤ j :=
  h (fun _ => W) (fun _ _ => 1) 0 ⟨fun _ _ => hW, fun i hi => absurd hi i.not_lt_zero,
    fun i hi => absurd hi i.not_lt_zero, fun i hi => absurd hi i.not_lt_zero,
    fun i hi => absurd hi i.not_lt_zero⟩

/-- **Chains are shorter after a cut**: if `g` has a lift on `Z` and each component of the space
is a stage without lift of `g` on its edge, or contains no stage. -/
theorem HasStagesLE.of_cut {j : ℕ} {Z : Set Y} {g : Y → Circle} (h : HasStagesLE Y j)
    (hg : Continuous g) (hlift : ∃ θ : Y → ℝ, ContinuousOn θ Z ∧ ∀ z ∈ Z, Circle.exp (θ z) = g z)
    (hr : DiscsRetreat univ Z)
    (hcomp : ∀ z ∈ Z, (IsCutStage (connectedComponent z) ∧ ¬ ∃ θ : Y → ℝ,
        ContinuousOn θ (edgeSet (connectedComponent z)) ∧
        ∀ y ∈ edgeSet (connectedComponent z), Circle.exp (θ y) = g y) ∨
      ∀ W ⊆ connectedComponent z, ¬ IsCutStage W) :
    HasStagesLE Z (j - 1) := by
  intro X g' n hc
  obtain ⟨z, hz⟩ := (hc.isCutStage 0 n.zero_le).isConnected.nonempty
  have : Nonempty Z := ⟨z⟩
  have hc' := hc.image IsEmbedding.subtypeVal (by rw [Subtype.range_coe]; exact hr)
  have hsub : Subtype.val '' X 0 ⊆ connectedComponent (z : Y) :=
    (hc'.isCutStage 0 n.zero_le).isConnected.isPreconnected.subset_connectedComponent
      (mem_image_of_mem _ hz)
  rcases hcomp z z.2 with ⟨hs, hno⟩ | hnone
  · have hlt := h _ _ _ (hc'.cons hs hsub hg.continuousOn
      (exists_lift_comp (r := id) continuousOn_id
        (fun y hy => Subtype.coe_image_subset Z (X 0) hy) (fun y _ => rfl) hlift) hno)
    omega
  · exact absurd (hc'.isCutStage 0 n.zero_le) (hnone _ hsub)

/-- A component of an irreducible manifold is irreducible. -/
theorem isIrreducible_component (hY : IsTopologicalManifold 3 Y) (hirr : Manifold3.IsIrreducible Y)
    (x : Y) : Manifold3.IsIrreducible (connectedComponent x) := fun c hc => by
  have hC := isClopen_component hY x
  obtain ⟨f, hf, hfo, hfS⟩ := hirr _ (hC.2.isOpenEmbedding_subtypeVal.comp hc)
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  rw [isPreconnected_iff_preconnectedSpace] at this
  have hmem : ∀ q, f q ∈ connectedComponent x := fun q => by
    obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)) (x := 0)
      (r := 1) |>.2 zero_le_one
    obtain ⟨q', -, hq'⟩ :=
      hfS.symm.subset (mem_range_self (⟨p, hp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    have hqC : f q' ∈ connectedComponent x := hq' ▸ (c _).2
    rw [connectedComponent_eq hqC]
    exact (isPreconnected_range hf.continuous).subset_connectedComponent (mem_range_self q')
      (mem_range_self q)
  refine ⟨fun q => ⟨f q, hmem q⟩, .of_comp (hf.continuous.subtype_mk hmem)
    continuous_subtype_val hf, ?_, ?_⟩
  · convert hfo.preimage continuous_subtype_val using 1
    ext z
    simp [Subtype.ext_iff]
  · apply image_injective.2 Subtype.val_injective
    rw [image_image, ← range_comp]
    exact hfS

/-- **A component with a sphere in its boundary is a ball**, in an irreducible manifold. -/
theorem nonempty_homeomorph_ball_of_sphere {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsTopologicalManifold 3 Y) (hirr : Manifold3.IsIrreducible Y) {x y : Y}
    (hy : y ∈ connectedComponent x ∩ boundary 3 Y)
    (hsph : Nonempty (connectedComponentIn (boundary 3 Y) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  by_contra hball
  rw [not_nonempty_iff] at hball
  have hC := isClopen_component hY x
  have : CompactSpace (connectedComponent x) := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hM := hY.of_isOpen hC.2
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  have hirr' := isIrreducible_component hY hirr x
  have hy' : (⟨y, hy.1⟩ : connectedComponent x) ∈ boundary 3 (connectedComponent x) := by
    rw [boundary_subtype_of_isOpen hC.2]
    exact hy.2
  rw [hM.boundary_eq_other] at hy'
  obtain ⟨φ⟩ := hsph
  have hv : Topology.IsEmbedding (Subtype.val : connectedComponent x → Y) := .subtypeVal
  have himg : Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 (connectedComponent x))
      ⟨y, hy.1⟩ = connectedComponentIn (boundary 3 Y) y := by
    rw [hv.image_connectedComponentIn hy', ← hM.boundary_eq_other,
      boundary_subtype_of_isOpen hC.2, Subtype.image_preimage_coe,
      connectedComponentIn_component_inter hy]
  exact ((hirr'.toOther hM).isEmpty_boundaryComponent_homeomorph_sphere hball _ hy').false
    (((hv.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans φ)

/-- If one boundary component in a component of the space is no sphere, none is. -/
theorem isEmpty_sphere_component {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsTopologicalManifold 3 Y) (hirr : Manifold3.IsIrreducible Y) {y : Y}
    (hy : y ∈ boundary 3 Y)
    (hne : IsEmpty (connectedComponentIn (boundary 3 Y) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ z ∈ connectedComponent y ∩ boundary 3 Y, IsEmpty (connectedComponentIn (boundary 3 Y) z ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun z hz => ⟨fun φ => by
  obtain ⟨ψ⟩ := nonempty_homeomorph_ball_of_sphere hY hirr hz ⟨φ⟩
  -- the boundary of a ball is one sphere
  have hsub : connectedComponentIn (boundary 3 Y) z =
      connectedComponent y ∩ boundary 3 Y := by
    refine Subset.antisymm (fun w hw => ⟨?_, connectedComponentIn_subset _ _ hw⟩) ?_
    · rw [connectedComponent_eq hz.1]
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hz.2) hw
    · refine IsPreconnected.subset_connectedComponentIn ?_ hz inter_subset_right
      rw [← Subtype.image_preimage_coe, ← boundary_subtype_of_isOpen
        (isClopen_component hY y).2, ← image_boundary ψ.symm, boundary_closedBall, image_image]
      have := Subtype.preconnectedSpace (isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; simp) 0 1)
      rw [show {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1} = range (inclusion sphere_subset_closedBall) by
        ext v; simp [range_inclusion]]
      exact ((isPreconnected_range (continuous_inclusion _)).image _
        (continuous_subtype_val.comp ψ.symm.continuous).continuousOn)
  rw [← connectedComponentIn_eq (hsub.symm.subset ⟨mem_connectedComponent, hy⟩)] at hne
  exact hne.false φ⟩

/-- In space every component has boundary. -/
theorem component_inter_boundary_nonempty {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsTopologicalManifold 3 Y) {e : Y → EuclideanSpace ℝ (Fin 3)} (he : IsEmbedding e)
    (x : Y) : (connectedComponent x ∩ boundary 3 Y).Nonempty := by
  by_contra hnone
  have hC := isClopen_component hY x
  have hopen : IsOpen (e '' connectedComponent x) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Canon.manifoldInterior 3 Y := by
      rw [← hY.compl_boundary_eq_other]
      exact fun hb => hnone ⟨y, hy, hb⟩
    obtain ⟨c, hc⟩ := hy'
    have ho : IsOpen (c.target ∩ c.symm ⁻¹' connectedComponent x) :=
      c.isOpen_inter_preimage_symm hC.2
    refine Filter.mem_of_superset ((Canon.isOpen_image_of_injOn_of_chartedSpace
      finrank_euclideanSpace_fin ho (he.continuous.comp_continuousOn
        (c.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb h => c.symm.injOn ha.1 hb.1 (he.injective h)).mem_nhds
        ⟨c y, ⟨c.map_source hc, ?_⟩, ?_⟩) ?_
    · rwa [mem_preimage, c.left_inv hc]
    · simp [c.left_inv hc]
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_image_of_mem e hv.2
  rcases isClopen_iff.1 ⟨(hC.1.isCompact.image he.continuous).isClosed, hopen⟩ with h | h
  · exact (image_eq_empty.1 h).subset mem_connectedComponent
  · exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) (h ▸ hC.1.isCompact.image he.continuous)

/-- **The stages drop** in what a cut leaves of a target with injective boundary, if the class of
the cut has no lift on the boundary of any component that is no ball. -/
theorem stages_drop_of_class {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {j : ℕ}
    (hman : TopManifold.IsTopologicalManifold 3 Y) (hirr : Manifold3.IsIrreducible Y)
    (hemb : ∃ e : Y → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hinc : DiscsRetreat univ (edgeSet (univ : Set Y))) (hj : HasStagesLE Y j)
    {C : Set Y} (hC : DiscsRetreat univ C) {g : Y → Circle} (hg : Continuous g)
    (hlift : ∃ θ : Y → ℝ, ContinuousOn θ C ∧ ∀ x ∈ C, Circle.exp (θ x) = g x)
    (hno : ∀ y ∈ edgeSet (univ : Set Y),
      IsEmpty (connectedComponentIn (edgeSet (univ : Set Y)) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ¬ ∃ θ : Y → ℝ, ContinuousOn θ (connectedComponent y ∩ edgeSet (univ : Set Y)) ∧
        ∀ x ∈ connectedComponent y ∩ edgeSet (univ : Set Y), Circle.exp (θ x) = g x) :
    ((∃ y ∈ edgeSet (univ : Set Y), IsEmpty (connectedComponentIn (edgeSet (univ : Set Y)) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → 1 ≤ j) ∧
      HasStagesLE C (j - 1) := by
  obtain ⟨e, he⟩ := hemb
  rw [edgeSet_univ] at hno ⊢
  -- a component with a boundary component that is no sphere is a stage
  have hstage : ∀ y ∈ boundary 3 Y, IsEmpty (connectedComponentIn (boundary 3 Y) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsCutStage (connectedComponent y) :=
    fun y hy hne => isCutStage_component hman hinc y (isEmpty_sphere_component hman hirr hy hne)
  refine ⟨fun ⟨y, hy, hne⟩ => hj.one_le (hstage y hy hne), hj.of_cut hg hlift hC fun z hz => ?_⟩
  obtain ⟨y, hy, hy'⟩ := component_inter_boundary_nonempty hman he z
  rw [connectedComponent_eq hy]
  rcases isEmpty_or_nonempty (connectedComponentIn (boundary 3 Y) y ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) with hne | hsph
  · refine Or.inl ⟨hstage y hy' hne, ?_⟩
    rw [edgeSet_of_isOpen (isClopen_component hman y).2]
    exact hno y hy' hne
  · obtain ⟨ψ⟩ := nonempty_homeomorph_ball_of_sphere hman hirr ⟨mem_connectedComponent, hy'⟩ hsph
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    have : SimplyConnectedSpace (connectedComponent y) :=
      ψ.toHomotopyEquiv.simplyConnectedSpace
    exact Or.inr fun W hW =>
      not_isCutStage_of_simplyConnected hman ⟨y, mem_connectedComponent, hy'⟩ hW

end LowDimensionalTopology.Tower
