/-
The vertices met by a connected set in the universal cover of a cut space.
-/
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Region
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The vertices met by a connected set

In a universal cover of a space with a collared set every point lies in a closed region, in two
exactly over the set, and near a point there are no other regions than those at it.  So the
vertices whose regions meet a preconnected subset span a subtree, an edge of which is spanned
exactly when the subset meets the lifted piece of the set of that edge.  This is how a lifted face
of a patterned piece is spread over the tree of a cut.

## Main definitions

* `Canon.TwoSidedCut.vertexSet`: the vertices whose regions meet a set.

## Main results

* `Canon.TwoSidedCut.preconnected_induce_vertexSet`: they span a connected subgraph.
* `Canon.TwoSidedCut.inter_pieceSet_nonempty_iff`: the edges of this subgraph.
* `Canon.TwoSidedCut.vertexSet_smul`: equivariance.
* `Canon.TwoSidedCut.exists_smul_eq`: one orbit of edges for a connected set.
-/

noncomputable section

open Set Topology Filter

namespace Canon.TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W)

/-- The vertices whose closed regions meet a set. -/
def vertexSet (U : Set W) : Set (Piece (p w₀) C.surfaceᶜ) :=
  {v | (U ∩ C.region hp w₀ v).Nonempty}

/-- Every point lies in a closed region. -/
theorem exists_mem_region (w : W) : ∃ v, w ∈ C.region hp w₀ v := by
  by_cases hw : p w ∈ C.surface
  · exact ⟨_, .inr ⟨hw, .inl rfl⟩⟩
  · exact ⟨_, .inl ⟨hw, rfl⟩⟩

/-- Off the set a point lies in one region, over it in those of the two ends of its piece. -/
theorem mem_region_iff {w : W} {v : Piece (p w₀) C.surfaceᶜ} :
    w ∈ C.region hp w₀ v ↔
      (∃ h : p w ∈ C.surfaceᶜ, hp.pieceAt w₀ C.surfaceᶜ w h = v) ∨
      ∃ e, w ∈ hp.pieceSet w₀ e ∧ (C.minus e = v ∨ C.plus e = v) :=
  ⟨Or.imp id fun ⟨h, hv⟩ => ⟨_, ⟨h, rfl⟩, hv⟩,
    Or.imp id fun ⟨_, ⟨h, he⟩, hv⟩ => ⟨h, he ▸ hv⟩⟩

/-- A piece of the set lies in the regions of its ends. -/
theorem pieceSet_subset_region {e : Piece (p w₀) C.surface} {v : Piece (p w₀) C.surfaceᶜ}
    (h : C.minus e = v ∨ C.plus e = v) : hp.pieceSet w₀ e ⊆ C.region hp w₀ v :=
  fun _ hw => (C.mem_region_iff hp w₀).2 (.inr ⟨e, hw, h⟩)

variable [LocallyPathConnectedSpace W] [T2Space M]

/-- Near a point there are no regions but those at the point. -/
theorem eventually_mem_region (w : W) :
    ∀ᶠ z in 𝓝 w, ∀ v, z ∈ C.region hp w₀ v → w ∈ C.region hp w₀ v := by
  by_cases hS : p w ∈ C.surface
  · filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
      ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩ v hv
    exact .inr ⟨hS, ((C.mem_region_iff_of_mem_slab hp w₀ hz hze).1 hv).imp And.right And.right⟩
  · filter_upwards [hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl hS]
      with z ⟨hz, hze⟩ v hv
    rcases hv with ⟨_, h⟩ | ⟨h, -⟩
    · exact .inl ⟨hS, hze.symm.trans h⟩
    · exact absurd h hz

/-- The graph of the edges whose pieces a set meets. -/
private def crossed (U : Set W) : SimpleGraph (Piece (p w₀) C.surfaceᶜ) :=
  SimpleGraph.fromRel fun a b =>
    ∃ e, (U ∩ hp.pieceSet w₀ e).Nonempty ∧ C.minus e = a ∧ C.plus e = b

omit [LocallyPathConnectedSpace W] [T2Space M] in
private theorem reachable_crossed {U : Set W} {w : W} (hw : w ∈ U)
    {a b : Piece (p w₀) C.surfaceᶜ} (ha : w ∈ C.region hp w₀ a) (hb : w ∈ C.region hp w₀ b) :
    (C.crossed hp w₀ U).Reachable a b := by
  rcases ha with ⟨h, rfl⟩ | ⟨h, ha⟩ <;> rcases hb with ⟨h', hb⟩ | ⟨h', hb⟩
  · exact hb ▸ .refl _
  · exact absurd h' h
  · exact absurd h h'
  set e := hp.pieceAt w₀ C.surface w h
  by_cases hab : a = b
  · exact hab ▸ .refl _
  have hne : (U ∩ hp.pieceSet w₀ e).Nonempty := ⟨w, hw, h, rfl⟩
  refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, ?_⟩)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.symm.trans hb) hab
  · exact .inl ⟨e, hne, ha, hb⟩
  · exact .inr ⟨e, hne, hb, ha⟩
  · exact absurd (ha.symm.trans hb) hab

private theorem reachable_of_isPreconnected {U : Set W} (hU : IsPreconnected U)
    {a b : Piece (p w₀) C.surfaceᶜ} (ha : a ∈ C.vertexSet hp w₀ U)
    (hb : b ∈ C.vertexSet hp w₀ U) : (C.crossed hp w₀ U).Reachable a b := by
  have := isPreconnected_iff_preconnectedSpace.1 hU
  choose f hf using C.exists_mem_region hp w₀
  obtain ⟨z, hz, hza⟩ := ha
  obtain ⟨z', hz', hzb⟩ := hb
  have hlc : IsLocallyConstant fun w : U =>
      (C.crossed hp w₀ U).connectedComponentMk (f w) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (C.eventually_mem_region hp w₀ w)] with y hy
    exact SimpleGraph.ConnectedComponent.sound
      (C.reachable_crossed hp w₀ w.2 (hy _ (hf y)) (hf w))
  have h := SimpleGraph.ConnectedComponent.exact
    (hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z', hz'⟩)
  exact ((C.reachable_crossed hp w₀ hz hza (hf z)).trans h).trans
    (C.reachable_crossed hp w₀ hz' (hf z') hzb)

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **The vertices met by a preconnected set span a connected subgraph of the tree.** -/
theorem preconnected_induce_vertexSet {U : Set W} (hU : IsPreconnected U) :
    ((C.graph (p w₀)).induce (C.vertexSet hp w₀ U)).Preconnected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨P⟩ := C.reachable_of_isPreconnected hp w₀ hU ha hb
  induction P with
  | nil => rfl
  | @cons a c b hac _ ih =>
    obtain ⟨-, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hac
    have hc : c ∈ C.vertexSet hp w₀ U := by
      rcases h with ⟨e, ⟨w, hw, he⟩, -, h2⟩ | ⟨e, ⟨w, hw, he⟩, h1, -⟩
      · exact ⟨w, hw, C.pieceSet_subset_region hp w₀ (.inr h2) he⟩
      · exact ⟨w, hw, C.pieceSet_subset_region hp w₀ (.inl h1) he⟩
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hc hb)
    show (C.graph (p w₀)).Adj a c
    exact (C.graph_adj_iff hloc).2 (h.imp (fun ⟨e, _, h1, h2⟩ => ⟨e, h1, h2⟩)
      fun ⟨e, _, h1, h2⟩ => ⟨e, h1, h2⟩)

/-- **A preconnected set spans an edge exactly when it meets the piece of the edge.** -/
theorem inter_pieceSet_nonempty_iff {U : Set W} (hU : IsPreconnected U)
    (e : Piece (p w₀) C.surface) :
    (U ∩ hp.pieceSet w₀ e).Nonempty ↔
      C.minus e ∈ C.vertexSet hp w₀ U ∧ C.plus e ∈ C.vertexSet hp w₀ U := by
  refine ⟨fun ⟨w, hw, he⟩ => ⟨⟨w, hw, C.pieceSet_subset_region hp w₀ (.inl rfl) he⟩,
    ⟨w, hw, C.pieceSet_subset_region hp w₀ (.inr rfl) he⟩⟩, fun ⟨ha, hb⟩ => ?_⟩
  by_contra hno
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 (C.isTree_graph hloc).2
    (C.adj_ends hloc e)
  refine SimpleGraph.isBridge_iff.1 hbridge
    ((C.reachable_of_isPreconnected hp w₀ hU ha hb).mono fun a c hac => ?_)
  obtain ⟨-, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hac
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨(C.graph_adj_iff hloc).2 (h.imp (fun ⟨e, _, h1, h2⟩ => ⟨e, h1, h2⟩)
    fun ⟨e, _, h1, h2⟩ => ⟨e, h1, h2⟩), fun hs => ?_⟩
  rcases h with ⟨e', hne, h1, h2⟩ | ⟨e', hne, h1, h2⟩ <;>
    rcases Sym2.eq_iff.1 (mem_singleton_iff.1 hs) with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact hno (C.ends_injective hloc (h1.trans g1) (h2.trans g2) ▸ hne)
  · exact C.minus_ne_plus hloc e' e ⟨h1.trans g1, h2.trans g2⟩
  · exact C.minus_ne_plus hloc e' e ⟨h1.trans g2, h2.trans g1⟩
  · exact hno (C.ends_injective hloc (h1.trans g2) (h2.trans g1) ▸ hne)

omit hloc [PathConnectedSpace M] [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace W]
  [T2Space M] in
/-- A homeomorphism over the base moves regions as its loop. -/
theorem smul_mem_smul_region_iff (δ : deckTransformations p) {w : W}
    {v : Piece (p w₀) C.surfaceᶜ} :
    δ • w ∈ C.region hp w₀ (hp.deckLoop w₀ δ • v) ↔ w ∈ C.region hp w₀ v := by
  have hδ : p (δ • w) = p w := δ.2 w
  by_cases hS : p w ∈ C.surface
  · have hS' : p (δ • w) ∈ C.surface := hδ.symm ▸ hS
    simp only [region, mem_union, mem_ofPred_eq, IsUniversalCover.pieceSet, mem_compl_iff, hS,
      hS', not_true_eq_false, IsEmpty.exists_iff, false_or, exists_true_left]
    rw [hp.pieceAt_deck w₀ δ w hS hS', C.minus_smul, C.plus_smul, smul_left_cancel_iff,
      smul_left_cancel_iff]
  · have hS' : p (δ • w) ∈ C.surfaceᶜ := hδ.symm ▸ hS
    constructor
    · rintro (⟨h, he⟩ | ⟨h, -⟩)
      · refine .inl ⟨hS, smul_left_cancel (hp.deckLoop w₀ δ) ?_⟩
        rw [← hp.pieceAt_deck w₀ δ w hS hS', he]
      · exact absurd h hS'
    · rintro (⟨h, rfl⟩ | ⟨h, -⟩)
      · exact .inl ⟨hS', hp.pieceAt_deck w₀ δ w h hS'⟩
      · exact absurd h hS

omit hloc [PathConnectedSpace M] [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace W]
  [T2Space M] in
/-- The vertices of a moved set are the moved vertices. -/
theorem vertexSet_smul (δ : deckTransformations p) (U : Set W) :
    C.vertexSet hp w₀ ((δ • ·) '' U) = (hp.deckLoop w₀ δ • ·) '' C.vertexSet hp w₀ U := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    refine ⟨(hp.deckLoop w₀ δ)⁻¹ • v, ⟨w, hw, ?_⟩, smul_inv_smul _ _⟩
    rwa [← C.smul_mem_smul_region_iff hp w₀ δ, smul_inv_smul]
  · rintro ⟨v, ⟨w, hw, h⟩, rfl⟩
    exact ⟨δ • w, mem_image_of_mem _ hw, (C.smul_mem_smul_region_iff hp w₀ δ).2 h⟩

omit hloc [PathConnectedSpace M] [LocallyPathConnectedSpace M] [T2Space M] in
include hp in
/-- For a path connected set the loops are transitive on its pieces. -/
theorem exists_smul_eq [PathConnectedSpace C.surface] (e e' : Piece (p w₀) C.surface) :
    ∃ g : FundamentalGroup M (p w₀), g • e = e' := by
  have := hp.simplyConnectedSpace
  obtain ⟨w, hw, rfl⟩ := hp.exists_pieceAt_eq w₀ e
  obtain ⟨w', hw', rfl⟩ := hp.exists_pieceAt_eq w₀ e'
  let γ : Path (⟨p w, hw⟩ : C.surface) ⟨p w', hw'⟩ := PathConnectedSpace.somePath _ _
  set Γ := hp.isCoveringMap.liftPath (γ.map continuous_subtype_val) w
    (γ.map continuous_subtype_val).source
  have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.isCoveringMap.liftPath_lifts ..)
  have h1 : p w' = p (Γ 1) := by rw [hΓ, γ.target]
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap h1
  have h1S : p (Γ 1) ∈ C.surface := h1 ▸ hw'
  have hsame : hp.pieceAt w₀ C.surface w hw = hp.pieceAt w₀ C.surface (Γ 1) h1S :=
    (hp.pieceAt_eq_iff w₀ hw h1S).2
      ⟨⟨Γ, hp.isCoveringMap.liftPath_zero .., rfl⟩, fun t =>
        show p (Γ t) ∈ C.surface by rw [hΓ]; exact (γ t).2⟩
  refine ⟨hp.deckLoop w₀ δ, ?_⟩
  have key := hp.pieceAt_deck w₀ δ _ h1S (show p (δ • Γ 1) ∈ C.surface by rw [hδ]; exact hw')
  rw [hsame, ← key]
  simp only [hδ]

end Canon.TwoSidedCut

end
