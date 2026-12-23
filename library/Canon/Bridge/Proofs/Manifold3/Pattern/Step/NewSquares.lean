/-
The squares with new faces in the children of a cut stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossingMiddle
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Lemmas.Manifold3.Pattern.CutRegionSpare
import Canon.Lemmas.Manifold3.Pattern.CutRegionSquares

/-!
# Squares with new faces

A square with a new face is about a crossed cusp, with the sides opposite and two middles off the
traces of the child, or is that of a chosen edge, whose four faces are drawn in one part off the
traces.

## Main results

* `Manifold3.Pattern.Cut.square_cases_new`: the condition on squares of a good drawing.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open scoped Pointwise

namespace Manifold3.Pattern.Cut

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (hp : Canon.IsUniversalCover p) [T2Space X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
  (hX : IsTopologicalManifold 3 X) (w₀ : W)
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] (st : Stage m p G D) {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}

omit [T2Space X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] in
/-- The traces after a cut lie over the old ones and the surface. -/
theorem traces_subset_preimage (x : X') (hx : x ∈ m'.traces) :
    c.q x ∈ m.traces ∪ c.C.surface := by
  obtain ⟨_, _, _, e, _, _, -, -, -, hT, -⟩ := c.exists_triangulation
  rw [hT] at hx
  rcases hx with hx | ⟨_, ⟨w, -, rfl⟩, hw⟩
  · exact Or.inl (closure_minimal (fun y hy => hy.1) c.isClosed_trace
      (map_mem_closure c.splitting.continuous hx fun y hy => hy))
  · exact Or.inr (hw ▸ Subtype.prop _)

variable (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (hσT : σ.T = c.C.graph (p w₀)) {S : CutRegion σ L} (hS : S.IsCellular)
  (htouch : ∀ (n : S.New) (k k' : σ.Kept), S.newFaces.childAdj.Adj (.inl k) (.inr n) →
    S.newFaces.childAdj.Adj (.inl k') (.inr n) → k.1.2 ≠ k'.1.2 → ¬ D.Adj k.1.2 k'.1.2 →
    ∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
  (hstrip : ∀ k k' : σ.Kept, k.1.1 = k'.1.1 → k.1.2 ≠ k'.1.2 → ∀ y, σ.T.Adj k.1.1 y →
    k.1.2 ∈ σ.S y → k'.1.2 ∈ σ.S y →
    (∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
      p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
    ∃ n : S.New, S.newFaces.edge n = (k.1.1, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inr n))
  (place : S.New → Set W)
  (hmiddle : ∀ (k k' : σ.Kept) (n : S.New) v, k ≠ k' → ¬ D.Adj k.1.2 k'.1.2 →
    S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
    (S.newEdge n).1 = v → Disjoint {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ place n}
      {z | z.1.1.1 ∈ m'.traces})
  (hchosen : ∀ (side : Bool) (a b a' b' : S.region.Face)
    (t : Finset S.region.fineRegion.Vert) (x x' y : S.region.fineRegion.Vert) v,
    s(a, a') ∈ S.ideal → a.1 = .inner t x → a'.1 = .inner t x' → x ≠ x' → b.1 = .inner t y →
    b'.1 = .mid {x, x'} → (S.newEdge ((.inr a, side) : S.New)).1 = v →
    ∃ z₀, ∀ q, q = a ∨ q = b ∨ q = a' ∨ q = b' →
      {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ place ((.inr q, side) : S.New)} ⊆
        connectedComponentIn {z : c.LiftedPiece hp w₀ v |
          p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} z₀)

include hX hσS hσT hS htouch hstrip hmiddle hchosen in
omit [CompactSpace X'] in
/-- **A square with a new face** lies about a crossed cusp, or in one part off the traces. -/
theorem square_cases_new (v : Canon.Piece (p w₀) c.C.surfaceᶜ) (a b c' d : S.FaceAt v)
    (hsq : IsSquare (S.graphAt v) a b c' d)
    (hr : a.1.isRight ∨ b.1.isRight ∨ c'.1.isRight ∨ d.1.isRight) :
    (∃ y, ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d →
      {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place u.1} ⊆
        connectedComponentIn {z : c.LiftedPiece hp w₀ v |
          p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y) ∨
    ∃ w,
      (st.childPlace place a.1 ∪ st.childPlace place c'.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place b.1 ∪ st.childPlace place d.1}
          {z | z.1.1.1 ∈ m'.traces}) ∨
      (st.childPlace place b.1 ∪ st.childPlace place d.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place a.1 ∪ st.childPlace place c'.1}
          {z | z.1.1.1 ∈ m'.traces}) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
  have hsq' : IsSquare S.newFaces.childAdj a.1 b.1 c'.1 d.1 :=
    ⟨h₁, h₂, h₃, h₄, fun e => h₅ (Subtype.ext e), fun e => h₆ (Subtype.ext e), h₇, h₈⟩
  -- opposite sides and middles off the traces
  have cross : ∀ {a b c' d : S.FaceAt v}, IsSquare S.newFaces.childAdj a.1 b.1 c'.1 d.1 →
      S.IsCrossingPair a.1 b.1 c'.1 d.1 → ∃ w,
        st.childPlace place a.1 ∪ st.childPlace place c'.1 ⊆
            p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
          Disjoint {z : c.LiftedPiece hp w₀ v |
              z.1.1.2 ∈ st.childPlace place b.1 ∪ st.childPlace place d.1}
            {z | z.1.1.1 ∈ m'.traces} := by
    rintro a b c' d hsq ⟨k, k', ha, hc, hkk, hnD, n, -, hn, hn'⟩
    obtain ⟨g₁, g₂, g₃, g₄, -⟩ := hsq
    rw [ha] at g₁ g₄
    rw [hc] at g₂ g₃
    have hne : k.1.2 ≠ k'.1.2 := fun e => hkk (Subtype.ext (Prod.ext
      ((S.childAdj_iff_model.1 hn).1.trans (S.childAdj_iff_model.1 hn').1.symm) e))
    obtain ⟨w, hw⟩ := htouch n k k' hn hn' hne hnD
    have mid : ∀ {e : S.FaceAt v}, S.newFaces.childAdj.Adj (.inl k) e.1 →
        S.newFaces.childAdj.Adj (.inl k') e.1 →
        Disjoint {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place e.1}
          {z | z.1.1.1 ∈ m'.traces} := by
      intro e he he'
      obtain ⟨j | i, hev⟩ := e
      · refine disjoint_left.2 fun z hz hzt => ?_
        have hoff := c.disjoint_traces_of_crossing hp hX w₀ st hσS hσT hS hstrip hkk hnD hw hn
          hn' he he'
        refine hoff.notMem_of_mem_left (hz : z.1.1.2 ∈ st.place j.1.2) ?_
        have hb : p z.1.1.2 ∈ boundary 3 X := closure_minimal sdiff_subset
          (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
          (st.place_subset _ hz)
        show p z.1.1.2 ∈ m.traces
        have hzz : c.q z.1.1.1 = p z.1.1.2 := z.1.2
        rcases c.traces_subset_preimage _ hzt with h | h
        · exact hzz ▸ h
        · exact c.rim_subset ⟨hzz ▸ h, hb⟩
      · exact hmiddle k k' i v hkk hnD he he' hev
    refine ⟨w, ?_, ?_⟩
    · rw [ha, hc]
      exact hw.trans (inter_subset_inter_left _ (preimage_mono subset_union_left))
    · refine disjoint_left.2 fun z hz hzt => ?_
      exact hz.elim (fun h => (mid g₁ g₂.symm).notMem_of_mem_left h hzt)
        fun h => (mid g₄.symm g₃).notMem_of_mem_left h hzt
  -- the square of a chosen edge
  have chosen : ∀ {a b c' d : S.FaceAt v} {q q' : S.region.Face},
      IsSquare S.newFaces.childAdj a.1 b.1 c'.1 d.1 → s(q, q') ∈ S.ideal →
      S.base a.1 = .inr q → S.base c'.1 = .inr q' →
      ∃ y, ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d →
        {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place u.1} ⊆
          connectedComponentIn {z : c.LiftedPiece hp w₀ v |
            p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y := by
    intro a b c' d q q' hsq hE ha hc
    obtain ⟨g₁, g₂, g₃, g₄, -⟩ := id hsq
    obtain ⟨p₀, q₀, t, x, x', he, hp₀, hq₀, hxx⟩ := S.sparse.1 _ hE
    obtain ⟨k | ⟨l | q₁, side⟩, hav⟩ := a
    · exact absurd ha Sum.inl_ne_inr
    · exact absurd ha Sum.inl_ne_inr
    obtain rfl : q₁ = q := Sum.inr_injective ha
    have hq' : ∃ y y', q₁.1 = .inner t y ∧ q'.1 = .inner t y' ∧ y ≠ y' := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨x, x', hp₀, hq₀, hxx⟩, ⟨x', x, hq₀, hp₀, hxx.symm⟩]
    obtain ⟨y, y', hy, hy', hyy⟩ := hq'
    obtain ⟨r, r', ⟨e, -, -, -, hr⟩, hr', ⟨hiso, -⟩, hedge⟩ := S.exists_isIsolated hE hy hy' hyy side
    obtain ⟨i₁, i₂, i₃, i₄, -⟩ := id hiso
    have hcs : c'.1 = S.sideFace side q' := by
      refine S.base_injective ?_ (hc.trans rfl)
      have e₁ : (S.newEdge ((.inr q', side) : S.New)).1 = v :=
        (congrArg Prod.fst (hedge q' (.inr (.inl rfl)))).trans hav
      exact c'.2.trans e₁.symm
    have hmem : ∀ {u : S.FaceAt v}, S.newFaces.childAdj.Adj (S.sideFace side q₁) u.1 →
        S.newFaces.childAdj.Adj (S.sideFace side q') u.1 →
        u.1 = S.sideFace side r ∨ u.1 = S.sideFace side r' := fun h h' =>
      hS.eq_or_eq_of_square hiso h h'
    obtain ⟨z₀, hz₀⟩ := hchosen side q₁ r q' r' t y y' e v hE hy hy' hyy hr hr' hav
    refine ⟨z₀, fun u hu => ?_⟩
    have hu' : ∃ q, (q = q₁ ∨ q = r ∨ q = q' ∨ q = r') ∧ u.1 = S.sideFace side q := by
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨_, .inl rfl, rfl⟩
      · rcases hmem g₁ (hcs ▸ g₂.symm) with h | h
        exacts [⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr (.inr rfl)), h⟩]
      · exact ⟨_, .inr (.inr (.inl rfl)), hcs⟩
      · rcases hmem g₄.symm (hcs ▸ g₃) with h | h
        exacts [⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr (.inr rfl)), h⟩]
    obtain ⟨q, hq, huq⟩ := hu'
    rw [huq]
    exact hz₀ q hq
  rcases hS.square_new_cases hsq' hr with h | h | ⟨q, q', r, r', hE, ⟨ha, hc, -⟩ | ⟨hb, hd, -⟩⟩
  · exact .inr ((cross hsq' h).imp fun w hw => .inl hw)
  · obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩ := hsq'
    obtain ⟨w, hw, hoff⟩ := cross (a := b) (b := c') (c' := d) (d := a)
      ⟨g₂, g₃, g₄, g₁, g₆, g₅.symm, g₈, fun e => g₇ e.symm⟩ h
    exact .inr ⟨w, .inr ⟨hw, by rwa [union_comm (st.childPlace place a.1)]⟩⟩
  · exact .inl (chosen hsq' hE ha hc)
  · obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩ := hsq'
    obtain ⟨y, hy⟩ := chosen (a := b) (b := c') (c' := d) (d := a)
      ⟨g₂, g₃, g₄, g₁, g₆, g₅.symm, g₈, fun e => g₇ e.symm⟩ hE hb hd
    exact .inl ⟨y, fun u hu => hy u (by tauto)⟩

end Manifold3.Pattern.Cut

end
