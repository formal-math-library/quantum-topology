/-
A cut stage has no accidental parabolics.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildCusp
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspFacts
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Hyperbolic
import Canon.Lemmas.Manifold3.Pattern.Step.NoAccidental

/-!
# No accidental parabolics at a cut

An element of a child that keeps the lifted surface of an edge and belongs to a cusp keeps a
lifted component of the cusp part, hence, as there is no accidental annulus, a new side on that
surface, and so fixes the new face there.  Two faces crossing the edge that are sides of one cusp
of the child are sides of one lifted cusp component of the parent: this is so if an element fixes
both, if one of their common neighbours is new, and if they are opposite in a square of the
parent, as a face that crosses a lifted surface meets the traces.  There the rim crosses the cusp.

## Main results

* `Manifold3.Pattern.Cut.exists_crossing`: a face at both ends of an edge crosses its surface.
* `Manifold3.Pattern.Cut.exists_fixed_newFace`: the new side kept by a cusp element.
* `Manifold3.Pattern.Cut.subset_sides_of_hasCuspPair`: the sides of one cusp crossing one edge.
* `Manifold3.Pattern.Cut.noAccidental`: the condition for a cut stage.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Cut

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] (c : Cut m m') (hX : IsTopologicalManifold 3 X)
  (hp : IsUniversalCover p) (w₀ : W) (st : Stage m p G D)
  [MulAction G (Piece (p w₀) c.C.surfaceᶜ)]
  (hsmul : ∀ g (v : Piece (p w₀) c.C.surfaceᶜ), g • v = hp.deckLoop w₀ (st.deck g) • v)
  {K N : Type} [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D st.sign (Piece (p w₀) c.C.surfaceᶜ) K N)
  (hT : 𝒯.T = c.C.graph (p w₀))
  (hfaces : ∀ x u, u ∈ 𝒯.parentFaces x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))

include hX hT hfaces in
/-- **A face at both ends of an edge crosses its surface** at a point over the traces. -/
theorem exists_crossing {e : Piece (p w₀) c.C.surfaceᶜ × Piece (p w₀) c.C.surfaceᶜ}
    (he : 𝒯.T.Adj e.1 e.2) :
    ∃ (z : W) (hz : p z ∈ c.C.surface),
      ((c.C.minus (hp.pieceAt w₀ c.C.surface z hz) = e.1 ∧
          c.C.plus (hp.pieceAt w₀ c.C.surface z hz) = e.2) ∨
        (c.C.minus (hp.pieceAt w₀ c.C.surface z hz) = e.2 ∧
          c.C.plus (hp.pieceAt w₀ c.C.surface z hz) = e.1)) ∧
      ∀ u ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2,
        (st.place u ∩ connectedComponentIn (p ⁻¹' c.C.surface) z ∩ p ⁻¹' m.traces).Nonempty := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨x, hx⟩ : ∃ x, (c.C.minus x = e.1 ∧ c.C.plus x = e.2) ∨
      (c.C.minus x = e.2 ∧ c.C.plus x = e.1) := by
    rw [hT] at he
    rcases (c.C.graph_adj_iff hloc).1 he with ⟨x, h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    exacts [⟨x, .inl ⟨h₁, h₂⟩⟩, ⟨x, .inr ⟨h₁, h₂⟩⟩]
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ x
  refine ⟨z, hz, hx, fun u ⟨hu₁, hu₂⟩ => ?_⟩
  rw [hfaces] at hu₁ hu₂
  have hends : c.C.minus (hp.pieceAt w₀ c.C.surface z hz) ∈ c.C.vertexSet hp w₀ (st.place u) ∧
      c.C.plus (hp.pieceAt w₀ c.C.surface z hz) ∈ c.C.vertexSet hp w₀ (st.place u) := by
    rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [⟨hu₁, hu₂⟩, ⟨hu₂, hu₁⟩]
  obtain ⟨y, hyu, hye⟩ :=
    (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place u) _).2 hends
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  exact ⟨y, ⟨hyu, c.C.connectedComponentIn_preimage_surface hp w₀ hz ▸ hye⟩,
    c.rim_subset ⟨hye.1, closure_minimal sdiff_subset hb (st.place_subset u hyu)⟩⟩

include hX hsmul hT hfaces in
/-- **What keeps the surface of an edge and a cusp fixes a new face of the edge**, when the child
at the first end is a stage in which the place of a kept face is in that of its parent and the
place of a new face on the lifted surface of its edge. -/
theorem exists_fixed_newFace [CompactSpace X] [T2Space X'] [CompactSpace X']
    {e : Piece (p w₀) c.C.surfaceᶜ × Piece (p w₀) c.C.surfaceᶜ} (he : 𝒯.T.Adj e.1 e.2)
    {U : Set X'} {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {e.1}) → ↥U}
    (hπq : ∀ y, (π y : X') = y.1.1.1)
    (st' : Stage (m'.restrict U) π (MulAction.stabilizer G e.1) (𝒯.childGraph e.1))
    (hdeck : ∀ (g : MulAction.stabilizer G e.1)
      (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {e.1})),
      (st'.deck g • y).1.1.2 = st.deck (g : G) • y.1.1.2)
    (hkept : ∀ k : 𝒯.Kept e.1, ∀ y ∈ st'.place (𝒯.keptFace e.1 k),
      y.1.1.2 ∈ st.place (𝒯.old k.1))
    (hnew : ∀ n (hn : (𝒯.edge n).1 = e.1), ∀ y ∈ st'.place ⟨.inr n, hn⟩,
      ∃ ε, y.1.1.2 ∈ hp.pieceSet w₀ ε ∧
        (𝒯.edge n = (c.C.minus ε, c.C.plus ε) ∨ 𝒯.edge n = (c.C.plus ε, c.C.minus ε)))
    (g : MulAction.stabilizer G e.1) (hg : g ≠ 1) (hg₂ : (g : G) • e.2 = e.2) {v : W}
    (hv : p v ∈ m.cusp)
    (hP : st.deck (g : G) • connectedComponentIn (p ⁻¹' m.cusp) v =
      connectedComponentIn (p ⁻¹' m.cusp) v) :
    ∃ n, 𝒯.edge n = e ∧ (g : G) • n = n := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hg' : (g : G) ≠ 1 := fun h => hg (Subtype.ext h)
  obtain ⟨z, hz, hx, -⟩ := c.exists_crossing hX hp w₀ st 𝒯 hT hfaces he
  set ε := hp.pieceAt w₀ c.C.surface z hz with hε
  have hends : st.deck (g : G) • connectedComponentIn (p ⁻¹' c.C.surface) z =
      connectedComponentIn (p ⁻¹' c.C.surface) z := by
    refine (c.C.smul_ends_eq_iff hp w₀ hloc _ hz).1 ?_
    rw [← hsmul, ← hsmul]
    rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [⟨g.2, hg₂⟩, ⟨hg₂, g.2⟩]
  obtain ⟨w, ⟨hwz, hwP⟩, hgK, hdis⟩ := st.exists_newSide_of_smul_eq c hp hg' hz hv hends hP
  set L := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w with hL
  have hwc : w ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) z hwz,
      connectedComponentIn_subset (p ⁻¹' m.cusp) v hwP⟩
  have hwε : w ∈ hp.pieceSet w₀ ε := c.C.connectedComponentIn_preimage_surface hp w₀ hz ▸ hwz
  have hwv : w ∈ c.C.region hp w₀ e.1 := by
    rcases hx with ⟨h₁, -⟩ | ⟨-, h₁⟩
    exacts [c.C.pieceSet_subset_region hp w₀ (.inl h₁) hwε,
      c.C.pieceSet_subset_region hp w₀ (.inr h₁) hwε]
  -- the new side through the point is the place of a face of the child
  have hLnew : L ⊆ p ⁻¹' (m.sides ∪ c.newSides) := fun y hy => Or.inr
    (c.mem_newSides_of_disjoint hp hX (connectedComponentIn_subset _ w hy)
      (connectedComponentIn_eq hy ▸ hdis))
  have hgw : st.deck (g : G) • w ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w :=
    (isPreconnected_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp))
      (x := w)).subset_connectedComponentIn (mem_connectedComponentIn hwc) hLnew
        (hgK.le (smul_mem_smul_set (mem_connectedComponentIn hwc)))
  set r := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc e.1
  have hy : (r.symm ⟨w, hwv⟩).1.1.2 = w := congrArg Subtype.val (r.apply_symm_apply ⟨w, hwv⟩)
  have hys : r.symm ⟨w, hwv⟩ ∈ π ⁻¹' (m'.restrict U).sides := by
    rw [c.preimage_restrict_sides hp w₀ hπq]
    show p (r.symm ⟨w, hwv⟩).1.1.2 ∈ m.sides ∪ c.newSides
    rw [hy]
    exact hLnew (mem_connectedComponentIn hwc)
  obtain ⟨a, ha⟩ := st'.exists_side _ hys
  have hmem : r.symm ⟨w, hwv⟩ ∈ st'.place a := ha ▸ mem_connectedComponentIn hys
  have hgmem : st'.deck g • r.symm ⟨w, hwv⟩ ∈ st'.place a := by
    rw [ha, c.connectedComponentIn_child_sides hX hp w₀ hπq hys, hy]
    show (st'.deck g • r.symm ⟨w, hwv⟩).1.1.2 ∈ connectedComponentIn _ w
    rw [hdeck, hy]
    exact hgw
  have hga : g • a = a := by
    by_contra hne
    exact disjoint_left.1 (st'.disjoint_place _ _ hne)
      (st'.place_smul g a ▸ smul_mem_smul_set hmem) hgmem
  obtain ⟨k | n, hka⟩ := a
  · have hold := hkept ⟨k, hka⟩ _ hmem
    rw [hy] at hold
    exact absurd (Or.inr (st.place_subset _ hold))
      (disjoint_left.1 hdis (mem_connectedComponentIn hwc))
  · change (𝒯.edge n).1 = e.1 at hka
    obtain ⟨ε', hε', hn⟩ := hnew n hka _ hmem
    rw [hy] at hε'
    obtain rfl : ε' = ε := hε'.2.symm.trans hwε.2
    refine ⟨n, ?_, Sum.inr_injective (congrArg Subtype.val hga)⟩
    have hne : e.1 ≠ e.2 := he.ne
    rcases hn with hn | hn <;> rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hn
    · exact hn
    · exact absurd (hka.symm.trans (congrArg Prod.fst hn)) hne
    · exact absurd (hka.symm.trans (congrArg Prod.fst hn)) hne
    · exact hn

include hX hT hfaces in
/-- **Sides of one cusp of a child that cross one edge** are sides of one lifted cusp component,
when two faces at one new face that are not adjacent are. -/
theorem subset_sides_of_hasCuspPair
    (htouch : ∀ n k k', 𝒯.D'.Adj (.inl k) (.inr n) → 𝒯.D'.Adj (.inl k') (.inr n) →
      𝒯.old k ≠ 𝒯.old k' → ¬ D.Adj (𝒯.old k) (𝒯.old k') →
      ∃ w, st.place (𝒯.old k) ∪ st.place (𝒯.old k') ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Piece (p w₀) c.C.surfaceᶜ × Piece (p w₀) c.C.surfaceᶜ} (he : 𝒯.T.Adj e.1 e.2)
    {k k' : 𝒯.Kept e.1} (hk : 𝒯.old k.1 ∈ 𝒯.parentFaces e.2)
    (h : TreeOfPieces.HasCuspPair (MulAction.stabilizer G e.1) (𝒯.childGraph e.1)
      (𝒯.keptFace e.1 k) (𝒯.keptFace e.1 k')) :
    ∃ w, st.place (𝒯.old k.1) ∪ st.place (𝒯.old k'.1) ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w := by
  obtain ⟨hne, hnadj, hcase⟩ := h
  have hold : ∀ {a b : 𝒯.Kept e.1}, 𝒯.keptFace e.1 a ≠ 𝒯.keptFace e.1 b →
      𝒯.old a.1 ≠ 𝒯.old b.1 := fun {a b} hne h =>
    hne (congrArg _ (Subtype.ext (𝒯.old_injective (a.2.trans b.2.symm) h)))
  have hadj : ∀ {a b : 𝒯.Kept e.1}, (𝒯.childGraph e.1).Adj (𝒯.keptFace e.1 a)
      (𝒯.keptFace e.1 b) ↔ D.Adj (𝒯.old a.1) (𝒯.old b.1) :=
    fun {a b} => 𝒯.adj_old (a.2.trans b.2.symm)
  rcases hcase with ⟨g, hg, hgk, hgk'⟩ | ⟨b, d, hbd, hnbd, hkb, hkd, hk'b, hk'd⟩
  · have hg' : (g : G) ≠ 1 := fun h => hg (Subtype.ext h)
    have hfix : ∀ {a : 𝒯.Kept e.1}, g • 𝒯.keptFace e.1 a = 𝒯.keptFace e.1 a →
        (g : G) • 𝒯.old a.1 = 𝒯.old a.1 := fun {a} h => by
      rw [← 𝒯.old_smul]
      exact congrArg 𝒯.old (Sum.inl_injective (congrArg Subtype.val h))
    obtain ⟨w, hw, hu, hwP⟩ := st.exists_side_of_smul_face hp c.sides_subset hg' (hfix hgk)
    obtain ⟨w', hw', hu', hwP'⟩ := st.exists_side_of_smul_face hp c.sides_subset hg' (hfix hgk')
    have hPP := st.malnormal _ hg' w (c.sides_subset hw) w' (c.sides_subset hw') hwP hwP'
    refine ⟨w, union_subset ?_ ?_⟩
    · rw [hu]
      exact subset_inter (connectedComponentIn_subset _ _)
        (connectedComponentIn_mono _ (preimage_mono c.sides_subset))
    · rw [hu', hPP]
      exact subset_inter (connectedComponentIn_subset _ _)
        (connectedComponentIn_mono _ (preimage_mono c.sides_subset))
  obtain ⟨kb | n, hb⟩ := b
  swap
  · exact htouch n k.1 k'.1 hkb hk'b (hold hne) fun h => hnadj (hadj.2 h)
  obtain ⟨kd | n, hd⟩ := d
  swap
  · exact htouch n k.1 k'.1 hkd hk'd (hold hne) fun h => hnadj (hadj.2 h)
  have hsquare : IsSquare D (𝒯.old k.1) (𝒯.old kb) (𝒯.old k'.1) (𝒯.old kd) :=
    ⟨(hadj (b := ⟨kb, hb⟩)).1 hkb, (hadj (a := ⟨kb, hb⟩)).1 hk'b.symm,
      (hadj (b := ⟨kd, hd⟩)).1 hk'd, (hadj (a := ⟨kd, hd⟩)).1 hkd.symm, hold hne,
      hold (a := ⟨kb, hb⟩) (b := ⟨kd, hd⟩) hbd, fun h => hnadj (hadj.2 h),
      fun h => hnbd ((hadj (a := ⟨kb, hb⟩) (b := ⟨kd, hd⟩)).2 h)⟩
  obtain ⟨z, hz, -, hcr⟩ := c.exists_crossing hX hp w₀ st 𝒯 hT hfaces he
  obtain ⟨y, ⟨hyu, -⟩, hyt⟩ := hcr _ ⟨⟨k.1, k.2, rfl⟩, hk⟩
  rcases st.square_cases _ _ _ _ hsquare with ⟨w, hw⟩ | ⟨w, hw | hw⟩
  · exact absurd hyt (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w
      (hw _ (.inl rfl) hyu)).2
  · exact ⟨w, hw.1⟩
  · exact absurd hyt (disjoint_left.1 hw.2 (.inl hyu))

include hX hp hsmul hT hfaces in
/-- **No accidental parabolics at a cut of a stage**, when the children are stages over the lifted
pieces, with the place of a kept face in that of its parent and the place of a new face on the
lifted surface of its edge, two faces at one new face that are not adjacent are sides of one
lifted cusp component, and such sides crossing one edge are at one new face of it. -/
theorem noAccidental [CompactSpace X] [T2Space X'] [CompactSpace X']
    (hD : CoxeterExtension.IsInvariant G D)
    (hchild : ∀ v : Piece (p w₀) c.C.surfaceᶜ, ∃ (U : Set X')
      (π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥U),
      IsUniversalCover π ∧ (∀ y, (π y : X') = y.1.1.1) ∧
        ∃ st' : Stage (m'.restrict U) π (MulAction.stabilizer G v) (𝒯.childGraph v),
          (∀ (g : MulAction.stabilizer G v)
            (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})),
            (st'.deck g • y).1.1.2 = st.deck (g : G) • y.1.1.2) ∧
          (∀ k : 𝒯.Kept v, ∀ y ∈ st'.place (𝒯.keptFace v k), y.1.1.2 ∈ st.place (𝒯.old k.1)) ∧
          ∀ n (hn : (𝒯.edge n).1 = v), ∀ y ∈ st'.place ⟨.inr n, hn⟩,
            ∃ ε, y.1.1.2 ∈ hp.pieceSet w₀ ε ∧
              (𝒯.edge n = (c.C.minus ε, c.C.plus ε) ∨ 𝒯.edge n = (c.C.plus ε, c.C.minus ε)))
    (htouch : ∀ n k k', 𝒯.D'.Adj (.inl k) (.inr n) → 𝒯.D'.Adj (.inl k') (.inr n) →
      𝒯.old k ≠ 𝒯.old k' → ¬ D.Adj (𝒯.old k) (𝒯.old k') →
      ∃ w, st.place (𝒯.old k) ∪ st.place (𝒯.old k') ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hstrip : ∀ k k', 𝒯.kv k = 𝒯.kv k' → 𝒯.old k ≠ 𝒯.old k' →
      ∀ y, 𝒯.T.Adj (𝒯.kv k) y → 𝒯.old k ∈ 𝒯.parentFaces y → 𝒯.old k' ∈ 𝒯.parentFaces y →
      (∃ w, st.place (𝒯.old k) ∪ st.place (𝒯.old k') ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
      ∃ n, 𝒯.edge n = (𝒯.kv k, y) ∧ 𝒯.D'.Adj (.inl k) (.inr n) ∧ 𝒯.D'.Adj (.inl k') (.inr n))
    {e : Piece (p w₀) c.C.surfaceᶜ × Piece (p w₀) c.C.surfaceᶜ} (he : 𝒯.T.Adj e.1 e.2)
    {h : CoxeterExtension.Ext hD} (hh : h ∈ 𝒯.edgeGroup hD e) (hinf : ¬IsOfFinOrder h)
    (hcusp : 𝒯.IsCuspidal hD e.1 h) :
    ∃ (r₀ r : CoxeterExtension.Ext hD) (a b : ℤ), r₀ ∈ 𝒯.edgeGroup hD e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      r₀ * h ^ a * r₀⁻¹ = r ^ b ∧
      ((∃ (γ : G) (n : N), 𝒯.edge n = e ∧ γ • e.1 = e.1 ∧ γ • e.2 = e.2 ∧ γ • n = n ∧
          r = CoxeterExtension.incl hD γ) ∨
        ∃ (n : N) (k k' : K), 𝒯.edge n = e ∧ k ≠ k' ∧ 𝒯.D'.Adj (.inl k) (.inr n) ∧
          𝒯.D'.Adj (.inl k') (.inr n) ∧ ¬ 𝒯.D'.Adj (.inl k) (.inl k') ∧
          r = CoxeterExtension.gen hD (𝒯.old k) * CoxeterExtension.gen hD (𝒯.old k')) := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨U, π, hπ, hπq, st', hdeck, hkept, hnew⟩ := hchild e.1
  have hsides : (m'.restrict U).sides ⊆ (m'.restrict U).cusp := fun x hx => by
    show (x : X') ∈ m'.cusp
    rw [c.cusp_eq]
    have hx' : (x : X') ∈ m'.sides := hx
    rw [c.sides_eq] at hx'
    exact c.sides_union_newSides_subset hx'
  obtain ⟨z, hz, hx, hcr⟩ := c.exists_crossing hX hp w₀ st 𝒯 hT hfaces he
  have hmeet : ∀ {u}, u ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 →
      (st.place u ∩ p ⁻¹' m.traces).Nonempty := fun hu =>
    (hcr _ hu).imp fun _ hy => ⟨hy.1.1, hy.2⟩
  refine 𝒯.noAccidental_of_cusps hD e st'.isSurfacePattern
    (fun f hf q u hu => st'.eq_one_of_smul_face hπ hsides f hf q u hu) st'.fixed_le_two
    ?_ ?_ ?_ ?_ hh hinf hcusp
  · intro g hg hg₁ hg₂ u hu hgu
    refine hg (st.eq_one_of_smul_eq c hp ((c.C.smul_ends_eq_iff hp w₀ hloc _ hz).1 ?_) hgu
      ((hcr u hu).imp fun _ hy => hy.1))
    rw [← hsmul, ← hsmul]
    rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [⟨hg₁, hg₂⟩, ⟨hg₂, hg₁⟩]
  · intro g hg hg₂ hcase
    obtain ⟨v, hv, hP⟩ : ∃ v, p v ∈ m.cusp ∧ st.deck (g : G) •
        connectedComponentIn (p ⁻¹' m.cusp) v = connectedComponentIn (p ⁻¹' m.cusp) v := by
      rcases hcase with ⟨φ, hφ, hgφ⟩ | ⟨a, _, -, -, ha, -⟩
      · obtain ⟨v, hv, -, hH⟩ := st.peripheral
          ((MulAction.stabilizer G e.1).subtype.comp φ).range
          ⟨(MonoidHom.ofInjective (Subtype.val_injective.comp hφ)).symm⟩
        obtain ⟨q, rfl⟩ := hgφ
        exact ⟨v, hv, hH _ ⟨q, rfl⟩⟩
      · obtain ⟨y, hy, -, hyP⟩ := st'.exists_side_of_smul_face hπ hsides hg
          (show g • a = a from Subtype.ext ha)
        refine ⟨y.1.1.2, ?_, c.smul_parent_cusp hp w₀ hX hπq _ _ (hdeck g) (hsides hy) hyP⟩
        have := hsides hy
        rwa [← mem_preimage, c.preimage_restrict_cusp hp w₀ hπq] at this
    obtain ⟨n, hn, hfix⟩ := c.exists_fixed_newFace hX hp w₀ st hsmul 𝒯 hT hfaces he hπq st'
      hdeck hkept hnew g hg hg₂ hv hP
    exact ⟨1, n, one_ne_zero, hn, by rw [pow_one]; exact hfix⟩
  · intro k k' hk hk' hpair
    obtain ⟨n, hn, h₁, h₂⟩ := hstrip k.1 k'.1 (k.2.trans k'.2.symm)
      (fun h => hpair.1 (congrArg _ (Subtype.ext (𝒯.old_injective (k.2.trans k'.2.symm) h))))
      e.2 (k.2.symm ▸ he) hk hk'
      (c.subset_sides_of_hasCuspPair hX hp w₀ st 𝒯 hT hfaces htouch he hk hpair)
    exact ⟨n, hn.trans (by rw [k.2]), h₁, h₂⟩
  · intro a b c' d hsquare ha hb _ _
    rcases st.square_cases _ _ _ _ hsquare with ⟨w, hw⟩ | ⟨w, hw | hw⟩
    · obtain ⟨y, hyu, hyt⟩ := hmeet ha
      exact (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w
        (hw _ (.inl rfl) hyu)).2 hyt
    · obtain ⟨y, hyu, hyt⟩ := hmeet hb
      exact disjoint_left.1 hw.2 (.inl hyu) hyt
    · obtain ⟨y, hyu, hyt⟩ := hmeet ha
      exact disjoint_left.1 hw.2 (.inl hyu) hyt

end Manifold3.Pattern.Cut

end
