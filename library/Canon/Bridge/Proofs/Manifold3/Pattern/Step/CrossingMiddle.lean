/-
The kept middle of a crossed cusp in a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedCells
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimTriangles
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Strips
import Canon.Lemmas.Manifold3.Pattern.CutRegionCells

/-!
# The kept middle of a crossed cusp

Where the rim crosses a lifted cusp component between two sides, a kept face of the child next to
both lies off the traces.  If the crossing is in the region of a cell, the cell is a square and
the face is one of the two opposite the sides.  Otherwise the component is not compact, so its
piece has no end in the patterned part and a second surface crosses it there: the new face of
that surface and the first one are the two common neighbours of the sides, and no kept face is.

## Main results

* `Manifold3.Pattern.Cut.disjoint_traces_of_crossing`: the middle is off the traces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Cut

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (hp : Canon.IsUniversalCover p) [T2Space X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
  (hX : IsTopologicalManifold 3 X) (w₀ : W)
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] (st : Stage m p G D) {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (hσT : σ.T = c.C.graph (p w₀)) {S : CutRegion σ L} (hS : S.IsCellular)
  (hstrip : ∀ k k' : σ.Kept, k.1.1 = k'.1.1 → k.1.2 ≠ k'.1.2 → ∀ y, σ.T.Adj k.1.1 y →
    k.1.2 ∈ σ.S y → k'.1.2 ∈ σ.S y →
    (∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
    ∃ n : S.New, S.newFaces.edge n = (k.1.1, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inr n))

include hp hX hσS hσT hS hstrip in
/-- **A kept face between two crossed sides is off the traces.** -/
theorem disjoint_traces_of_crossing {k k' j : σ.Kept} {n : S.New} (hkk : k ≠ k')
    (hnadj : ¬ D.Adj k.1.2 k'.1.2) {w : W}
    (hw : st.place k.1.2 ∪ st.place k'.1.2 ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hn : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hn' : S.newFaces.childAdj.Adj (.inl k') (.inr n))
    (hj : S.newFaces.childAdj.Adj (.inl k) (.inl j))
    (hj' : S.newFaces.childAdj.Adj (.inl k') (.inl j)) :
    Disjoint (st.place j.1.2) (p ⁻¹' m.traces) := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have := c.locallyConnectedSpace_sides
  have hvn := (S.newFaces.childAdj_inl_inr.1 hn)
  have hvn' := (S.newFaces.childAdj_inl_inr.1 hn')
  have hkv : k.1.1 = k'.1.1 := hvn.1.trans hvn'.1.symm
  have hne : k.1.2 ≠ k'.1.2 := fun h => hkk (Subtype.ext (Prod.ext hkv h))
  -- the surface of the new face meets both places
  obtain ⟨-, hky, hadj⟩ : k.1.2 ∈ σ.S (S.newEdge n).1 ∧ k.1.2 ∈ σ.S (S.newEdge n).2 ∧
      σ.T.Adj (S.newEdge n).1 (S.newEdge n).2 :=
    ⟨(S.mem_of_touch hvn.2).1, (S.mem_of_touch hvn.2).2, S.adj_newEdge n⟩
  obtain ⟨ε, hε⟩ : ∃ ε, (c.C.minus ε = k.1.1 ∧ c.C.plus ε = (S.newEdge n).2) ∨
      (c.C.minus ε = (S.newEdge n).2 ∧ c.C.plus ε = k.1.1) := by
    rw [hσT] at hadj
    rcases (c.C.graph_adj_iff hloc).1 hadj with ⟨ε, h₁, h₂⟩ | ⟨ε, h₁, h₂⟩
    exacts [⟨ε, .inl ⟨h₁.trans hvn.1.symm, h₂⟩⟩, ⟨ε, .inr ⟨h₁, h₂.trans hvn.1.symm⟩⟩]
  have hmeet : ∀ {ε : Canon.Piece (p w₀) c.C.surface} {u : F},
      u ∈ σ.S (c.C.minus ε) → u ∈ σ.S (c.C.plus ε) →
      (st.place u ∩ hp.pieceSet w₀ ε).Nonempty := fun h₁ h₂ =>
    (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place _) _).2
      ⟨(hσS _ _).1 h₁, (hσS _ _).1 h₂⟩
  have hk'y : k'.1.2 ∈ σ.S (S.newEdge n).2 := (S.mem_of_touch hvn'.2).2
  obtain ⟨za, hzak, hza⟩ : (st.place k.1.2 ∩ hp.pieceSet w₀ ε).Nonempty := by
    rcases hε with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [hmeet (e₁ ▸ k.2) (e₂ ▸ hky), hmeet (e₁ ▸ hky) (e₂ ▸ k.2)]
  obtain ⟨zb, hzbk, hzb⟩ : (st.place k'.1.2 ∩ hp.pieceSet w₀ ε).Nonempty := by
    rcases hε with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [hmeet (e₁ ▸ hkv ▸ k'.2) (e₂ ▸ hk'y), hmeet (e₁ ▸ hk'y) (e₂ ▸ hkv ▸ k'.2)]
  obtain ⟨hzas, hzaP⟩ := hw (.inl hzak)
  obtain ⟨hzbs, hzbP⟩ := hw (.inr hzbk)
  -- both are ends of one arc
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) za
  have hzaZ₀ : za ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hza.1, c.sides_subset hzas⟩
  have hzaZ : za ∈ Z := mem_connectedComponentIn hzaZ₀
  have hzbZ : zb ∈ Z := by
    have h : ∀ {y}, y ∈ hp.pieceSet w₀ ε →
        y ∈ connectedComponentIn (p ⁻¹' c.C.surface) za := fun {y} hy => by
      rw [c.C.connectedComponentIn_preimage_surface hp w₀ hza.1, hza.2]
      exact hy
    have hT' : zb ∈ connectedComponentIn (p ⁻¹' c.C.surface) za ∩
        connectedComponentIn (p ⁻¹' m.cusp) za := ⟨h hzb, (connectedComponentIn_eq hzaP).subset hzbP⟩
    refine (c.once W p hp za za).subset_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp))
      (x := za) ⟨h hza, mem_connectedComponentIn (F := p ⁻¹' m.cusp) hzaZ₀.2⟩ (fun y hy => ?_) hT'
    exact ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) za hy.1,
      connectedComponentIn_subset (p ⁻¹' m.cusp) za hy.2⟩
  have hzab : za ≠ zb := fun e =>
    (st.disjoint_place _ _ hne).notMem_of_mem_left hzak (e ▸ hzbk)
  have hab : Z ∩ p ⁻¹' m.sides = {za, zb} := by
    obtain ⟨a', b', hZ, -⟩ := (c.span W p hp za hzaZ₀).resolve_left fun h =>
      h.notMem_of_mem_left hzaZ (.inl hzas)
    have ha : za ∈ ({a', b'} : Set W) := hZ.subset ⟨hzaZ, hzas⟩
    have hb : zb ∈ ({a', b'} : Set W) := hZ.subset ⟨hzbZ, hzbs⟩
    refine hZ.trans ?_
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hzab
    · obtain rfl : zb = b' := hb; rfl
    · obtain rfl : za = b' := ha; exact Set.pair_comm _ _
    · exact absurd (ha.trans hb.symm) hzab
  obtain ⟨z, hzZ, hzs⟩ : (Z \ p ⁻¹' m.sides).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hZeq : Z = {za, zb} := Subset.antisymm
      (fun y hy => hab ▸ ⟨hy, by_contra fun h => he.subset ⟨hy, h⟩⟩)
      (hab ▸ inter_subset_left)
    obtain ⟨y, hy, h₁, h₂⟩ := isPreconnected_connectedComponentIn
      (F := p ⁻¹' (c.C.surface ∩ m.cusp)) (x := za) {za}ᶜ {zb}ᶜ isOpen_compl_singleton
      isOpen_compl_singleton
      (fun y _ => (em (y = za)).symm.imp id fun h e => hzab (h.symm.trans e))
      ⟨zb, hzbZ, Ne.symm hzab⟩ ⟨za, hzaZ, hzab⟩
    rcases hZeq.subset hy with e | e
    exacts [h₁ e, h₂ e]
  have hzZ₀ : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := connectedComponentIn_subset _ _ hzZ
  have hzweb : z ∉ web D st.place st.link univ := fun h =>
    hzs (c.rim_frontier ⟨hzZ₀, st.web_subset univ h⟩)
  have hzr₀ : z ∈ p ⁻¹' boundary 3 X \ web D st.place st.link univ :=
    ⟨c.cusp_subset hzZ₀.2, hzweb⟩
  set r := connectedComponentIn (p ⁻¹' boundary 3 X \ web D st.place st.link univ) z
  have hr : r ∈ regions p D st.place st.link := ⟨z, hzr₀, rfl⟩
  have hzr : z ∈ r := mem_connectedComponentIn hzr₀
  have hjD : D.Adj k.1.2 j.1.2 := (S.newFaces.childAdj_inl_inl.1 hj).2
  have hjD' : D.Adj k'.1.2 j.1.2 := (S.newFaces.childAdj_inl_inl.1 hj').2
  have hZ' : connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z = Z :=
    (connectedComponentIn_eq hzZ).symm
  rcases st.region_cases r hr with ⟨s, hs, hcell⟩ | ⟨v, -, hnc, hrv⟩
  · -- the cell is a square and the face is a middle
    obtain ⟨a, b, x, y, hsq, -, hside, hoff, harc⟩ := c.exists_crossed_square st hp
      hr hs hcell hzr hzZ₀.1
    obtain ⟨-, ⟨ya, hya, hya'⟩, ⟨yb, hyb, hyb'⟩, -⟩ := harc z hzr hzZ₀.1
    rw [hZ'] at hya hyb
    have key : ∀ {u : F} {t : W}, t ∈ st.place u → t ∈ Z → t ∈ p ⁻¹' m.sides →
        u = k.1.2 ∨ u = k'.1.2 := fun {u t} htu htZ hts => by
      rcases hab.subset ⟨htZ, hts⟩ with rfl | rfl
      · exact .inl (by_contra fun h => (st.disjoint_place _ _ h).notMem_of_mem_left htu hzak)
      · exact .inr (by_contra fun h => (st.disjoint_place _ _ h).notMem_of_mem_left htu hzbk)
    have hne' : a ≠ b := hsq.2.2.2.2.1
    have hmid : D.Adj a j.1.2 ∧ D.Adj b j.1.2 := by
      rcases key hya' hya (hside (.inl hya')).1 with e₁ | e₁ <;>
        rcases key hyb' hyb (hside (.inr hyb')).1 with e₂ | e₂
      · exact absurd (e₁.trans e₂.symm) hne'
      · exact ⟨e₁ ▸ hjD, e₂ ▸ hjD'⟩
      · exact ⟨e₁ ▸ hjD', e₂ ▸ hjD⟩
      · exact absurd (e₁.trans e₂.symm) hne'
    rcases st.isSurfacePattern.eq_or_eq_of_adj a x b y hsq j.1.2 hmid.1 hmid.2 with e | e
    · exact e ▸ hoff.mono_left subset_union_left
    · exact e ▸ hoff.mono_left subset_union_right
  -- in a component that is not compact two surfaces cross and no kept face is next to both sides
  exfalso
  set P := connectedComponentIn (p ⁻¹' m.cusp) za
  have hPv : connectedComponentIn (p ⁻¹' m.cusp) v = P := by
    have h₁ : z ∈ connectedComponentIn (p ⁻¹' m.cusp) v := (hrv.subset hzr).1
    have h₂ : z ∈ P := connectedComponentIn_mono za (preimage_mono inter_subset_right) hzZ
    exact (connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm
  obtain ⟨u₀, hu₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ k.1.1
  have hcl : closure (hp.pieceSet w₀ k.1.1) = c.C.region hp w₀ k.1.1 :=
    c.C.closure_pieceSet_compl hp w₀ _
  have hzaR : za ∈ c.C.region hp w₀ k.1.1 :=
    c.C.pieceSet_subset_region hp w₀ (hε.imp And.left And.right) hza
  obtain ⟨-, hcross⟩ := c.crossing W p hp u₀ za hu₀ hzaZ₀.2
  rw [hR, hcl] at hcross
  obtain ⟨-, hEs, -, hend, hT⟩ := hcross
    ⟨za, ⟨⟨mem_connectedComponentIn (F := p ⁻¹' m.cusp) hzaZ₀.2, hzaR⟩, hzas⟩, hza.1⟩
  have hzaE : za ∈ P ∩ c.C.region hp w₀ k.1.1 ∩ p ⁻¹' c.C.surface :=
    ⟨⟨mem_connectedComponentIn (F := p ⁻¹' m.cusp) hzaZ₀.2, hzaR⟩, hza.1⟩
  obtain ⟨z', hz', hz'ε⟩ : ∃ z' ∈ P ∩ c.C.region hp w₀ k.1.1 ∩ p ⁻¹' c.C.surface,
      z' ∉ hp.pieceSet w₀ ε := by
    by_contra! hall
    obtain ⟨y, hyQ, hyp, hyn⟩ := hend za hzaE fun y hy => by
      rw [c.C.connectedComponentIn_preimage_surface hp w₀ hza.1, hza.2]
      exact hall y hy
    have hclosed : IsClosed P := Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) za
    have hyP : y ∈ P := closure_minimal (fun t ht => ht.1.1) hclosed hyQ
    have hnc' : ¬ IsCompact P := by rwa [← hPv]
    exact hyn (.inl (c.cusp_sides W p hp za hzaZ₀.2 hnc' ⟨hyP, hyp⟩))
  set ε' := hp.pieceAt w₀ c.C.surface z' hz'.2
  have hz'p : z' ∈ hp.pieceSet w₀ ε' := ⟨hz'.2, rfl⟩
  have hz'0 : z' ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    ⟨hz'.2, connectedComponentIn_subset (p ⁻¹' m.cusp) za hz'.1.1⟩
  have hend' := c.C.eq_end_of_mem_region hp w₀ hz'p hz'.1.2
  have hvmem : c.C.minus ε' = k.1.1 ∨ c.C.plus ε' = k.1.1 := hend'
  obtain ⟨a', b', hZab, hsd⟩ := (c.span W p hp z' hz'0).resolve_left fun h =>
    hEs z' hz' (h.mono_right (preimage_mono subset_union_left))
  -- the ends of its arc are on the two sides
  set Z' := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z'
  have hsub : ∀ {y}, y ∈ Z' → y ∈ hp.pieceSet w₀ ε' ∧ y ∈ P := fun {y} hy => by
    refine ⟨?_, ?_⟩
    · rw [← c.C.connectedComponentIn_preimage_surface hp w₀ hz'.2]
      exact connectedComponentIn_mono z' (preimage_mono inter_subset_left) hy
    · show y ∈ connectedComponentIn (p ⁻¹' m.cusp) za
      rw [connectedComponentIn_eq hz'.1.1]
      exact connectedComponentIn_mono z' (preimage_mono inter_subset_right) hy
  have hend_side : ∀ y ∈ ({a', b'} : Set W),
      y ∈ connectedComponentIn (p ⁻¹' m.sides) za ∨
        y ∈ connectedComponentIn (p ⁻¹' m.sides) zb := by
    intro y hy
    obtain ⟨hyZ, hys⟩ : y ∈ Z' ∩ p ⁻¹' m.sides := hZab.symm ▸ hy
    have mk : ∀ {t : W}, t ∈ P → t ∈ c.C.region hp w₀ k.1.1 → t ∈ p ⁻¹' m.sides →
        t ∈ P ∩ c.C.region hp w₀ k.1.1 ∩ p ⁻¹' m.sides := fun h₁ h₂ h₃ => ⟨⟨h₁, h₂⟩, h₃⟩
    rcases hT za (mk hzaE.1.1 hzaR hzas)
        zb (mk ((connectedComponentIn_eq hzaP).subset hzbP)
          (c.C.pieceSet_subset_region hp w₀ (hε.imp And.left And.right) hzb) hzbs)
        y (mk (hsub hyZ).2 (c.C.pieceSet_subset_region hp w₀ hvmem (hsub hyZ).1) hys)
      with h | h | h
    · exfalso
      have hpl := (st.place_subset_sides c hzak hzas)
      obtain ⟨u, hu⟩ := st.exists_side za hzas
      have e₁ : u = k.1.2 := by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left
        (hu ▸ mem_connectedComponentIn hzas) hzak
      exact (st.disjoint_place _ _ hne).notMem_of_mem_left (e₁ ▸ hu ▸ h) hzbk
    · exact .inl h
    · exact .inr h
  have hplace : ∀ {t : W} {u : F}, t ∈ st.place u → p t ∈ m.sides →
      connectedComponentIn (p ⁻¹' m.sides) t ⊆ st.place u := fun {t u} ht hts => by
    obtain ⟨u', hu'⟩ := st.exists_side t hts
    have e : u' = u := by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left
      (hu' ▸ mem_connectedComponentIn hts) ht
    exact (e ▸ hu').ge
  have hboth : (st.place k.1.2 ∩ hp.pieceSet w₀ ε').Nonempty ∧
      (st.place k'.1.2 ∩ hp.pieceSet w₀ ε').Nonempty := by
    have ha : a' ∈ Z' ∩ p ⁻¹' m.sides := hZab.symm ▸ mem_insert a' {b'}
    have hb : b' ∈ Z' ∩ p ⁻¹' m.sides := hZab.symm ▸ mem_insert_of_mem a' rfl
    rcases hend_side a' (mem_insert a' {b'}) with h₁ | h₁ <;>
      rcases hend_side b' (mem_insert_of_mem a' rfl) with h₂ | h₂
    · exact absurd ((connectedComponentIn_eq h₁).symm.trans (connectedComponentIn_eq h₂)) hsd
    · exact ⟨⟨a', hplace hzak hzas h₁, (hsub ha.1).1⟩, b', hplace hzbk hzbs h₂, (hsub hb.1).1⟩
    · exact ⟨⟨b', hplace hzak hzas h₂, (hsub hb.1).1⟩, a', hplace hzbk hzbs h₁, (hsub ha.1).1⟩
    · exact absurd ((connectedComponentIn_eq h₁).symm.trans (connectedComponentIn_eq h₂)) hsd
  have hends : ∀ {u : F}, (st.place u ∩ hp.pieceSet w₀ ε').Nonempty →
      u ∈ σ.S (c.C.minus ε') ∧ u ∈ σ.S (c.C.plus ε') := fun h =>
    ((c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place _) _).1 h).imp
      (hσS _ _).2 (hσS _ _).2
  obtain ⟨y, hy, hyne⟩ : ∃ y, ((c.C.minus ε' = k.1.1 ∧ c.C.plus ε' = y) ∨
      (c.C.minus ε' = y ∧ c.C.plus ε' = k.1.1)) ∧ y ≠ (S.newEdge n).2 := by
    have hεne : ε' ≠ ε := fun e => hz'ε (e ▸ hz'p)
    have hinj : ∀ {d d' : Canon.Piece (p w₀) c.C.surface}, c.C.minus d = c.C.minus d' →
        c.C.plus d = c.C.plus d' → d = d' := fun h h' => c.C.ends_injective hloc h h'
    rcases hvmem with h | h
    · refine ⟨_, .inl ⟨h, rfl⟩, fun e => ?_⟩
      rcases hε with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hεne (hinj (h.trans e₁.symm) (e.trans e₂.symm))
      · exact c.C.minus_ne_plus hloc ε' ε ⟨h.trans e₂.symm, e.trans e₁.symm⟩
    · refine ⟨_, .inr ⟨rfl, h⟩, fun e => ?_⟩
      rcases hε with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact c.C.minus_ne_plus hloc ε' ε ⟨e.trans e₂.symm, h.trans e₁.symm⟩
      · exact hεne (hinj (e.trans e₁.symm) (h.trans e₂.symm))
  have hTy : σ.T.Adj k.1.1 y := by
    rw [hσT]
    rcases hy with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
    exacts [c.C.adj_ends hloc ε', (c.C.adj_ends hloc ε').symm]
  obtain ⟨hky', hk'y'⟩ : k.1.2 ∈ σ.S y ∧ k'.1.2 ∈ σ.S y := by
    rcases hy with ⟨-, e⟩ | ⟨e, -⟩ <;> rw [← e]
    exacts [⟨(hends hboth.1).2, (hends hboth.2).2⟩, ⟨(hends hboth.1).1, (hends hboth.2).1⟩]
  obtain ⟨n', hn'e, hnk, hnk'⟩ := hstrip k k' hkv hne y hTy hky' hk'y' ⟨w, hw⟩
  have hnn : n' ≠ n := by
    rintro rfl
    exact hyne (congrArg Prod.snd hn'e).symm
  have h3 : ({.inr n, .inr n', .inl j} : Set (σ.Kept ⊕ S.New)).encard = 3 := by
    rw [encard_insert_of_notMem (by simp [hnn.symm]), encard_pair (by simp)]
    rfl
  have h3' := encard_le_encard (show ({.inr n, .inr n', .inl j} : Set (σ.Kept ⊕ S.New)) ⊆
      {d | S.newFaces.childAdj.Adj (.inl k) d ∧ S.newFaces.childAdj.Adj (.inl k') d} by
    rintro d (rfl | rfl | rfl)
    exacts [⟨hn, hn'⟩, ⟨hnk, hnk'⟩, ⟨hj, hj'⟩])
  rw [h3, hS.crossed n k k' hkk hn hn' hnadj] at h3'
  norm_num at h3'

end Manifold3.Pattern.Cut

end
