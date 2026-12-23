/-
The crossed faces of a cut stage are sides.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspSides
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Lemmas.Manifold3.Pattern.CutRegionTie

/-!
# Crossed faces of a cut stage

Two kept faces between which the rim crosses a cusp are lifted sides of one lifted cusp component
and cross one lifted surface.  The component has no other side, so the face across is unique; and
both meet the traces at vertices, so two adjacent faces are not both crossed.  Hence the corner
sign of a stage is tied to the cut region as soon as it is so at the rim.

## Main results

* `Manifold3.Pattern.Cut.eq_of_crosses`: one face across.
* `Manifold3.Pattern.Cut.not_crosses_of_adj`: adjacent faces are not both crossed.
* `Manifold3.Pattern.Cut.isCornerSign_childAdj_of_rim`: the corner sign of the children.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Cut

attribute [local instance] FinePattern.Region.decEq FinePattern.Region.decEqColour
  FinePattern.Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (hp : Canon.IsUniversalCover p) [T2Space X] [ConnectedSpace X]
  [LocallyPathConnectedSpace W] (hX : IsTopologicalManifold 3 X) (w₀ : W)
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] (st : Stage m p G D) {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (hσT : σ.T = c.C.graph (p w₀)) {S : CutRegion σ L}
  (htouch : ∀ (n : S.New) (k k' : σ.Kept), S.newFaces.childAdj.Adj (.inl k) (.inr n) →
    S.newFaces.childAdj.Adj (.inl k') (.inr n) → k.1.2 ≠ k'.1.2 → ¬ D.Adj k.1.2 k'.1.2 →
    ∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)

include hp hX hσS hσT htouch in
/-- **A crossed face** is a side of a cusp component with that of the face across, crosses a lifted
surface, and has a point at a vertex. -/
theorem side_of_crosses {k j : σ.Kept} (h : S.Crosses k j) :
    k.1.2 ≠ j.1.2 ∧ ∃ (w : W) (e : Canon.Piece (p w₀) c.C.surface),
      st.place k.1.2 ∪ st.place j.1.2 ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
      (st.place k.1.2 ∩ hp.pieceSet w₀ e).Nonempty ∧
      ¬ Disjoint (st.place k.1.2) (p ⁻¹' m.vertices) := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨hne, hD, n, hn, hn'⟩ := id h
  have hne' : k.1.2 ≠ j.1.2 := fun e => hne (Subtype.ext (Prod.ext h.vertex_eq e))
  obtain ⟨w, hw⟩ := htouch n k j hn hn' hne' hD
  obtain ⟨hv, ht⟩ := S.newFaces.childAdj_inl_inr.1 hn
  obtain ⟨h₁, h₂⟩ := S.mem_of_touch ht
  obtain ⟨e, he⟩ : ∃ e, k.1.2 ∈ σ.S (c.C.minus e) ∧ k.1.2 ∈ σ.S (c.C.plus e) := by
    have hadj := S.adj_newEdge n
    rw [hσT] at hadj
    rcases (c.C.graph_adj_iff hloc).1 hadj with ⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩
    exacts [⟨e, e₁ ▸ h₁, e₂ ▸ h₂⟩, ⟨e, e₁ ▸ h₂, e₂ ▸ h₁⟩]
  obtain ⟨z, hz, hze⟩ := (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
    (st.isPreconnected_place k.1.2) e).2 ⟨(hσS _ _).1 he.1, (hσS _ _).1 he.2⟩
  exact ⟨hne', w, e, hw, ⟨z, hz, hze⟩, not_disjoint_iff.2 ⟨z, hz, st.sides_traces
    ⟨(hw (.inl hz)).1, c.rim_subset ⟨hze.1, c.cusp_subset (c.sides_subset (hw (.inl hz)).1)⟩⟩⟩⟩

include hp hX hσS hσT htouch in
/-- **One face lies across a crossed face.** -/
theorem eq_of_crosses {k j j' : σ.Kept} (h : S.Crosses k j) (h' : S.Crosses k j') : j = j' := by
  obtain ⟨hne, w, e, hw, hke, -⟩ := c.side_of_crosses hp hX w₀ st hσS hσT htouch h
  obtain ⟨hne', w', -, hw', -, -⟩ := c.side_of_crosses hp hX w₀ st hσS hσT htouch h'
  obtain ⟨hw₁, hw₂⟩ := union_subset_iff.1 hw
  obtain ⟨-, -, honly, -⟩ := st.crossed_cusp c hp hX w₀ hne hw₁ hw₂ hke
  obtain ⟨z, hz⟩ := st.place_nonempty k.1.2
  have hwz : connectedComponentIn (p ⁻¹' m.cusp) w' = connectedComponentIn (p ⁻¹' m.cusp) w :=
    (connectedComponentIn_eq (hw' (.inl hz)).2).trans (connectedComponentIn_eq (hw₁ hz).2).symm
  refine Subtype.ext (Prod.ext (h.vertex_eq.symm.trans h'.vertex_eq) ?_)
  exact ((honly j'.1.2 (hwz ▸ (union_subset_iff.1 hw').2)).resolve_left hne'.symm).symm

include hp hX hσS hσT htouch in
/-- **Adjacent kept faces are not both crossed.** -/
theorem not_crosses_of_adj {k k' j j' : σ.Kept}
    (hadj : S.newFaces.childAdj.Adj (.inl k) (.inl k')) (h : S.Crosses k j) :
    ¬ S.Crosses k' j' := fun h' => by
  obtain ⟨-, -, -, -, -, hv⟩ := c.side_of_crosses hp hX w₀ st hσS hσT htouch h
  obtain ⟨-, -, -, -, -, hv'⟩ := c.side_of_crosses hp hX w₀ st hσS hσT htouch h'
  exact (st.adj_vertices _ _ (S.newFaces.childAdj_inl_inl.1 hadj).2).elim hv hv'

include hp hX hσS hσT htouch in
/-- **A corner sign of the stage gives one of the children** when each band triangle at a link in
the rim is opposite to a parent triangle beside it. -/
theorem isCornerSign_childAdj_of_rim (hS : S.IsCellular) (hor : S.IsOriented)
    {τ : F → F → F → SignType} (hτ : IsCornerSign D st.sign τ)
    (hrim : ∀ (k k' : σ.Kept) (n : S.New), S.newFaces.childAdj.Adj (.inl k) (.inl k') →
      S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ∃ j : σ.Kept, S.newFaces.childAdj.Adj (.inl k) (.inl j) ∧
        S.newFaces.childAdj.Adj (.inl k') (.inl j) ∧
        st.sign k.1.2 k'.1.2 j.1.2 = -S.childSign st.sign (.inl k) (.inl k') (.inr n)) :
    S.IsTied τ st.sign ∧
      IsCornerSign S.newFaces.childAdj (S.childSign st.sign) (S.cornerSign τ st.sign) ∧
      ∀ v, IsCornerSign (S.graphAt v) (fun a b d => S.childSign st.sign a.1 b.1 d.1)
        fun a b d => S.cornerSign τ st.sign a.1 b.1 d.1 := by
  have hT := hS.isTied hor hτ hrim (fun _ _ _ => c.eq_of_crosses hp hX w₀ st hσS hσT htouch)
    fun _ _ _ _ => c.not_crosses_of_adj hp hX w₀ st hσS hσT htouch
  have h := hT.isCornerSign_childAdj hor hS
  exact ⟨hT, h, fun v => h.comap Subtype.val_injective⟩

end Manifold3.Pattern.Cut

end
