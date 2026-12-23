/-
The skeleton of a stage under a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Incidence
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Boundary

/-!
# The skeleton of a stage under a cut

A cut of a marked manifold turns a stage into a skeleton on the tree of the lifted cut: the faces
at a vertex are those whose places meet its closed region.  A link follows the rim or avoids it,
as the rim is made of whole branches of the traces.  A lifted side is compact modulo the group of
its face as the sides are closed and locally connected and different faces have disjoint places.

## Main definitions

* `Manifold3.Pattern.vertexAction`: the group on the vertices of a lifted cut.
* `Manifold3.Pattern.Stage.skeleton`: the skeleton.

## Main results

* `Canon.IsUniversalCover.finite_components`: finitely many lifted components meet a compact set.
* `Manifold3.Pattern.Stage.exists_isCompact_place`: places are compact modulo their faces.
* `Manifold3.Pattern.Stage.link_side`: links follow the surface or avoid it.
* `Manifold3.Pattern.Stage.mem_skeleton_ends_iff`: a face is at both ends of an edge exactly when
  its place crosses the lifted surface of the edge.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

/-- The source of a local homeomorphism onto a locally connected space is locally connected. -/
theorem IsLocalHomeomorph.locallyConnectedSpace {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [LocallyConnectedSpace B] {f : E → B} (hf : IsLocalHomeomorph f) :
    LocallyConnectedSpace E := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x V hV => ?_
  obtain ⟨U, hU, hUf⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hf x
  have := hUf.locallyConnectedSpace
  obtain ⟨C, hC, hCc, hCV⟩ := locallyConnectedSpace_iff_connected_subsets.1 this
    ⟨x, mem_of_mem_nhds hU⟩ (Subtype.val ⁻¹' V) (continuous_subtype_val.continuousAt hV)
  refine ⟨Subtype.val '' C, ?_, hCc.image _ continuous_subtype_val.continuousOn,
    image_subset_iff.2 hCV⟩
  rw [← nhdsWithin_eq_nhds.2 hU, ← map_nhds_subtype_val ⟨x, mem_of_mem_nhds hU⟩]
  exact image_mem_map hC

/-- **Finitely many lifted components meet a compact set.** -/
theorem Canon.IsUniversalCover.finite_components {X W : Type} [TopologicalSpace X]
    [TopologicalSpace W] {p : W → X} (hp : IsUniversalCover p) {S : Set X} (hS : IsClosed S)
    [LocallyConnectedSpace S] {K : Set W} (hK : IsCompact K) :
    (connectedComponentIn (p ⁻¹' S) '' (K ∩ p ⁻¹' S)).Finite := by
  have := (hp.isCoveringMap.restrictPreimage S).isLocalHomeomorph.locallyConnectedSpace
  have hc : IsCompact (Subtype.val ⁻¹' K : Set ↥(p ⁻¹' S)) :=
    (hS.preimage hp.isCoveringMap.continuous).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover connectedComponent
    fun z _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine (t.finite_toSet.image fun z => Subtype.val '' connectedComponent z).subset ?_
  rintro _ ⟨w, ⟨hwK, hwS⟩, rfl⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht (show (⟨w, hwS⟩ : ↥(p ⁻¹' S)) ∈ _ from hwK))
  exact ⟨z, hz, show Subtype.val '' connectedComponent z = _ by
    rw [connectedComponentIn_eq_image hwS, connectedComponent_eq hwz]⟩

namespace Manifold3.Pattern

open Canon

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X}

/-- A group of deck transformations acts on the vertices of a lifted cut through their loops. -/
@[reducible] def vertexAction (C : TwoSidedCut X) (hp : IsUniversalCover p) (w₀ : W)
    [LocallyPathConnectedSpace W] (deck : G ≃* deckTransformations p) :
    MulAction G (Piece (p w₀) C.surfaceᶜ) :=
  MulAction.compHom _ ((TorusTheorem.deckLoopEquiv hp w₀).toMonoidHom.comp deck.toMonoidHom)

namespace Stage

/-- Places are closed when the sides are. -/
theorem isClosed_place [T1Space W] (st : Stage m p G D) (hp : IsUniversalCover p)
    (hsides : IsClosed m.sides) (u : F) : IsClosed (st.place u) := by
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, hw, hu⟩
  · exact hw ▸ isClosed_singleton
  · rw [hu, connectedComponentIn_eq_image hw]
    exact (hsides.preimage hp.isCoveringMap.continuous).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent

variable [T2Space X] [CompactSpace X] [LocallyCompactSpace W] [LocallyPathConnectedSpace W]

omit [T2Space X] in
/-- **Places are compact modulo their faces.** -/
theorem exists_isCompact_place (st : Stage m p G D) (hp : IsUniversalCover p)
    (hsides : IsClosed m.sides) [LocallyConnectedSpace m.sides]
    (u : F) :
    ∃ K : Set W, IsCompact K ∧ ∀ w ∈ st.place u, ∃ g : G, g • u = u ∧ st.deck g • w ∈ K := by
  classical
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w₁, hw₁, hu⟩
  · exact ⟨{w}, isCompact_singleton, fun z hz => ⟨1, one_smul G u, by
      rw [map_one, one_smul]; exact hw ▸ hz⟩⟩
  have := hp.simplyConnectedSpace
  obtain ⟨K₀, hK₀, hK₀'⟩ := TwoSidedCut.exists_isCompact_image_eq hp
  set T := p ⁻¹' m.sides
  have hPs := hp.finite_components hsides hK₀
  set Ps := connectedComponentIn T '' (K₀ ∩ T)
  set Vs : Set F := {v | ∃ g : G, g • u = v ∧ st.place v ∈ Ps}
  have hVs : Vs.Finite := by
    refine (hPs.biUnion fun P _ => show {v | st.place v = P}.Finite from ?_).subset
      fun v ⟨_, _, h⟩ => mem_iUnion₂.2 ⟨_, h, rfl⟩
    refine Subsingleton.finite fun v hv v' hv' => by_contra fun hne => ?_
    obtain ⟨z, hz⟩ := st.place_nonempty v
    exact (st.disjoint_place v v' hne).notMem_of_mem_left hz (hv'.symm ▸ hv ▸ hz)
  choose! γ hγ using fun v (h : v ∈ Vs) => h
  refine ⟨⋃ v ∈ Vs, (fun w : W => (st.deck (γ v))⁻¹ • w) '' K₀,
    hVs.isCompact_biUnion fun v _ => hK₀.image (st.deck (γ v))⁻¹.1.continuous, fun z hz => ?_⟩
  obtain ⟨x, hx, hxz⟩ := hK₀'.symm ▸ mem_univ (p z)
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap hxz
  have hzT : z ∈ T := connectedComponentIn_subset _ _ (hu ▸ hz)
  have hpl : st.place (st.deck.symm δ • u) = connectedComponentIn T x := by
    rw [st.place_smul, st.deck.apply_symm_apply, hu,
      connectedComponentIn_eq (show z ∈ connectedComponentIn T w₁ from hu ▸ hz), ← hδ]
    show δ.1 '' connectedComponentIn T z = _
    rw [δ.1.image_connectedComponentIn hzT]
    congr 1
    ext y
    exact ⟨fun ⟨y', hy', h⟩ => h ▸ (show p (δ.1 y') ∈ m.sides from (δ.2 y').symm ▸ hy'),
      fun hy => ⟨δ.1.symm y, show p (δ.1.symm y) ∈ m.sides by
        rw [← δ.2, δ.1.apply_symm_apply]; exact hy, δ.1.apply_symm_apply y⟩⟩
  have hxT : x ∈ T := show p x ∈ m.sides from hxz ▸ hzT
  have hv : st.deck.symm δ • u ∈ Vs := ⟨_, rfl, hpl ▸ ⟨x, ⟨hx, hxT⟩, rfl⟩⟩
  refine ⟨(γ (st.deck.symm δ • u))⁻¹ * st.deck.symm δ, ?_, ?_⟩
  · rw [mul_smul, inv_smul_eq_iff, (hγ _ hv).1]
  · rw [map_mul, map_inv, st.deck.apply_symm_apply, mul_smul, hδ]
    exact mem_iUnion₂.2 ⟨_, hv, x, hx, rfl⟩

omit [T2Space X] [CompactSpace X] [LocallyCompactSpace W] [LocallyPathConnectedSpace W] in
/-- **A link follows the surface or avoids it.** -/
theorem link_side {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')
    (st : Stage m p G D) (hp : IsUniversalCover p) (hb : IsClosed (boundary 3 X)) {u v : F}
    (h : D.Adj u v) :
    st.link u v \ (st.place u ∪ st.place v) ⊆ p ⁻¹' c.C.surface ∨
      Disjoint (st.link u v \ (st.place u ∪ st.place v)) (p ⁻¹' c.C.surface) := by
  set L := st.link u v \ (st.place u ∪ st.place v)
  have hLb : ∀ z ∈ L, p z ∈ boundary 3 X := fun z hz =>
    closure_minimal sdiff_subset hb (st.link_subset u v h hz.1)
  rcases st.link_trace u v h with htr | htr
  · refine or_iff_not_imp_right.2 fun hd => ?_
    obtain ⟨z, hz, hzS⟩ := not_disjoint_iff.1 hd
    have hsub : p '' L ⊆ m.traces \ m.vertices := image_subset_iff.2 fun y hy =>
      ⟨htr hy.1, fun hyV => hy.2 (st.link_vertices u v h htr ⟨hy.1, hyV⟩)⟩
    exact fun y hy => c.rim_branch _ ⟨hzS, hLb z hz⟩ (hsub ⟨z, hz, rfl⟩).2
      (((st.isPreconnected_link_diff u v h).image p
        hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
          ⟨z, hz, rfl⟩ hsub ⟨y, hy, rfl⟩)
  · exact .inr (disjoint_left.2 fun z hz hzS =>
      hz.2 (htr ⟨hz.1, c.rim_subset ⟨hzS, hLb z hz⟩⟩))

variable [ConnectedSpace X]

/-- **The skeleton of a stage under a cut.** -/
def skeleton {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')
    (st : Stage m p G D) (hp : IsUniversalCover p) (w₀ : W) (hX : IsTopologicalManifold 3 X) :
    letI := vertexAction c.C hp w₀ st.deck
    Skeleton G D (Piece (p w₀) c.C.surfaceᶜ) :=
  letI := vertexAction c.C hp w₀ st.deck
  haveI := hX.pathConnectedSpace
  haveI := hX.locallyPathConnectedSpace
  haveI := c.locallyConnectedSpace_sides
  haveI := hp.simplyConnectedSpace
  haveI : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hb : IsClosed (boundary 3 X) := by
    obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hX
    rw [boundary_eq_modelBoundary]
    exact Brouwer.isClosed_manifoldBoundary (modelWithCornersEuclideanHalfSpace 3)
  skeletonOfCut c.C hp w₀ (IsSplitting.exists_nhds_loops_null hX) st.deck (fun _ _ => rfl) st.place
    st.link st.isSurfacePattern.invariant st.torsionFree st.isSurfacePattern.exists_colouring
    st.isSurfacePattern.finite_faces st.isSurfacePattern.finite_adj
    (fun g u => st.place_smul g u) st.place_nonempty st.isPreconnected_place
    (st.exists_isCompact_place hp c.isClosed_sides)
    (fun u v h => ⟨st.isPreconnected_link u v h,
      (st.isClosed_link u v h).inter (st.isClosed_place hp c.isClosed_sides u),
      (st.isClosed_link u v h).inter (st.isClosed_place hp c.isClosed_sides v), st.link_meets u v h,
      st.link_comm v u ▸ st.link_meets v u h.symm, st.isPreconnected_link_diff u v h,
      st.link_side c hp hb h⟩)
    fun u v h => (st.adj_point u v h).imp (fun ⟨_, hw⟩ => hw ▸ isCompact_singleton)
      fun ⟨_, hw⟩ => hw ▸ isCompact_singleton

/-- **A face at both ends of an edge crosses its surface**, and conversely. -/
theorem mem_skeleton_ends_iff {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')
    (st : Stage m p G D) (hp : IsUniversalCover p) (w₀ : W) (hX : IsTopologicalManifold 3 X)
    (u : F)
    (e : Piece (p w₀) c.C.surface) :
    letI := vertexAction c.C hp w₀ st.deck
    u ∈ (st.skeleton c hp w₀ hX).S (c.C.minus e) ∧
        u ∈ (st.skeleton c hp w₀ hX).S (c.C.plus e) ↔
      (st.place u ∩ hp.pieceSet w₀ e).Nonempty := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  exact (c.C.inter_pieceSet_nonempty_iff hp w₀ (IsSplitting.exists_nhds_loops_null hX)
    (st.isPreconnected_place u) e).symm

end Stage

end Manifold3.Pattern

end
