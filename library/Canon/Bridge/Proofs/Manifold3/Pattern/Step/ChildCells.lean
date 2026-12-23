/-
The regions of a child that reach off the surface and their cells.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildCrossed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimTriangles

/-!
# Regions of a child off the surface

A region of a child with a point off the surface is a parent cell lifted whole, a crossed cell
with new faces at its arcs, or a non-compact lifted cusp of the child without the web.  A cell
determines such a region, and there is one for each cell of kept faces and one at each crossing
arc, with the two kept faces and the face of the arc.

## Main results

* `Manifold3.Pattern.Cut.child_component_cases`: the three kinds of regions.
* `Manifold3.Pattern.Cut.child_cell_component_unique`: a cell has one such region.
* `Manifold3.Pattern.Cut.exists_child_cell_of_arc`: the region at a crossing arc.
* `Manifold3.Pattern.Cut.exists_child_cell_of_kept`: the region of a cell of kept faces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F F' : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [LocallyPathConnectedSpace W] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cut m m') (st : Stage m p G D)
  (hp : Canon.IsUniversalCover p) (w₀ : W) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  {D' : SimpleGraph F'} {place : F' → Set (c.LiftedPiece hp w₀ v)}
  {link : F' → F' → Set (c.LiftedPiece hp w₀ v)}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')
  (hmem : ∀ (u : F') (s : Set F'), ∀ y ∈ place u, y ∈ web D' place link s → u ∈ s)

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hmem in
/-- A place at the closure of a component of a child off its web is that of a face of its cell. -/
theorem child_mem_of_mem_closure {B : Set (c.LiftedPiece hp w₀ v)} {y : c.LiftedPiece hp w₀ v}
    {s : Set F'}
    (h : IsCellRegion D' place link s (connectedComponentIn (B \ web D' place link univ) y))
    {u : F'} {z : c.LiftedPiece hp w₀ v} (hzu : z ∈ place u)
    (hz : z ∈ closure (connectedComponentIn (B \ web D' place link univ) y)) : u ∈ s :=
  hmem u s z hzu (h.frontier_subset ⟨hz, fun hzC =>
    (connectedComponentIn_subset _ _ hzC).2 (.inl (mem_iUnion₂.2 ⟨u, mem_univ u, hzu⟩))⟩)

variable [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  (hX : IsTopologicalManifold 3 X)
  (hf : ∀ u, place (f u) = {y | y.1.1.2 ∈ st.place u.1})
  (hl : ∀ u u', D.Adj u.1 u'.1 → link (f u) (f u') = {y | y.1.1.2 ∈ st.link u.1 u'.1})
  (hweb' : ∀ u ∈ web D' place link univ, p u.1.1.2 ∉ c.C.surface →
    u.1.1.2 ∈ web D st.place st.link univ)
  (hnew : ∀ u : c.LiftedPiece hp w₀ v, p u.1.1.2 ∈ c.newSides → u ∈ web D' place link univ)
  (hlink : ∀ u u', D'.Adj u u' → ∃ x ∈ link u u', p x.1.1.2 ∉ m.sides ∪ c.newSides)
  (face : W → F')
  (hband : ∀ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, a ≠ b →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty →
      ∃ B : CrossingBand c st hp w₀ z a b D' place link f, B.face = face z)
  (hsep : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → face z = face z' →
      z' ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
  (hnadj : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z →
      ¬ D'.Adj (face z) (face z'))

include hX hf hl hweb' hnew hband hsep hnadj in
/-- **Regions of a child off the surface**: a parent cell lifted whole, a crossed cell, or a
non-compact lifted cusp of the child without the web, over the surface on new sides only. -/
theorem child_component_cases {y : c.LiftedPiece hp w₀ v}
    (hy : y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ) (hyS : p y.1.1.2 ∉ c.C.surface) :
    let C := connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ) y
    (∃ s, IsCell D' s ∧ IsCellRegion D' place link s C ∧
      ((s ⊆ range f ∧ IsCell D (Subtype.val '' (f ⁻¹' s)) ∧ ∃ r ∈ regions p D st.place st.link,
          IsCellRegion D st.place st.link (Subtype.val '' (f ⁻¹' s)) r ∧
            C = {u | u.1.1.2 ∈ r}) ∨
        c.IsCrossedRegion st hp w₀ f face s C)) ∨
      ∃ w ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp,
        ¬ IsCompact (connectedComponentIn
            ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) w) ∧
          C = connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) w \
            web D' place link univ ∧
          ∀ x ∈ connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) w,
            (p x.1.1.2 ∈ c.C.surface → p x.1.1.2 ∈ c.newSides) ∧
              (x ∈ web D' place link univ → p x.1.1.2 ∈ m.sides ∪ c.newSides) := by
  intro C
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  have hyW : y.1.1.2 ∉ web D st.place st.link univ := fun h => hy.2 (hweb h)
  have hyb : p y.1.1.2 ∈ boundary 3 X := by
    have h := hy.1
    rw [c.preimage_boundary hp w₀] at h
    exact h.resolve_right hyS
  have hyv := c.mem_pieceSet_of_notMem hp w₀ hX hyS
  have hyA : y.1.1.2 ∈ p ⁻¹' boundary 3 X \ web D st.place st.link univ := ⟨hyb, hyW⟩
  obtain ⟨r, hr, hyr⟩ : ∃ r ∈ regions p D st.place st.link, y.1.1.2 ∈ r :=
    ⟨_, ⟨_, hyA, rfl⟩, mem_connectedComponentIn hyA⟩
  rcases st.region_cases r hr with ⟨t, ht, hcell⟩ | ⟨w, hw, hnc, rfl⟩
  · by_cases hd : Disjoint r (p ⁻¹' c.C.surface)
    swap
    · obtain ⟨z₀, hz₀, hz₀S⟩ := not_disjoint_iff.1 hd
      obtain ⟨s, hs, hsC, hsX⟩ := c.exists_crossed_of_cell st hp w₀ hX f hf hl hweb' face hband
        hy hsep hnadj hyS ht hr hcell hyr hz₀ hz₀S
      exact .inl ⟨s, hs, hsC, .inr hsX⟩
    have hrv : r ⊆ c.C.region hp w₀ v := by
      obtain ⟨w, -, rfl⟩ := id hr
      obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
        hd hyr
      obtain rfl : k = v := (hk hyr).2.symm.trans hyv.2
      exact fun t ht => .inl (hk ht)
    obtain ⟨htv, hs, hsC⟩ := c.child_isCellRegion_of_disjoint hp w₀ st hX f hf hl ht hcell hrv
    have hC : C = {u | u.1.1.2 ∈ r} :=
      c.child_component_of_disjoint hp w₀ st hX hweb hweb' hr hd hyr
    have heq : Subtype.val '' (f ⁻¹' (f '' (Subtype.val ⁻¹' t))) = t := by
      rw [preimage_image_eq _ f.injective, Subtype.image_preimage_coe]
      exact inter_eq_right.2 htv
    refine .inl ⟨_, hs, hC ▸ hsC, .inl ⟨image_subset_range _ _, ?_, r, hr, ?_, hC⟩⟩ <;>
      rwa [heq]
  set P := connectedComponentIn (p ⁻¹' m.cusp) w
  by_cases hcr : ∃ t ∈ P ∩ c.C.region hp w₀ v, p t ∈ c.C.surface ∧ p t ∈ m.sides
  · obtain ⟨t, htP, htS, hts⟩ := hcr
    obtain ⟨s, hs, hsC, hsX⟩ := c.exists_crossed_of_cusp st hp w₀ hX f hf hl hweb' face hband hy
      hsep hnadj hyS hr hnc hyr.1 htP htS hts
    exact .inl ⟨s, hs, hsC, .inr hsX⟩
  push Not at hcr
  obtain ⟨hKnc, hlines⟩ := c.not_isCompact_of_not_crossed hp w₀ hnc
    ⟨y.1.1.2, hyr.1, c.mem_region hp w₀ hX y⟩ hcr
  have hcs := c.cusp_sides W p hp w hw hnc
  have hPc : IsClosed P := Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) w
  have hR := c.cuspRegion_piece_eq st hp w₀ hr hnc (v := v) (y := y.1.1.2) ⟨hyr, hyv⟩
  have hC : C = {u | u.1.1.2 ∈ (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned} := by
    refine (c.child_component hp w₀ st hX hweb hweb' hy hyS hR.symm (empty_subset _) ?_ (by simp)
      (by simp) (by simp)).trans (union_empty _)
    intro u hu huS huW
    refine absurd (hnew u (hlines _ ⟨?_, c.mem_region hp w₀ hX u⟩ huS)) huW
    exact closure_minimal (fun s hs => hs.1.1) hPc hu
  have hset : (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp =
      {u | u.1.1.2 ∈ p ⁻¹' m.cusp} := by
    ext u
    rw [mem_preimage, c.cusp_eq, mem_preimage, u.1.2]
    rfl
  have hyc : p y.1.1.2 ∈ m.cusp := connectedComponentIn_subset (p ⁻¹' m.cusp) w hyr.1
  have hcomp : connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) y =
      {u | u.1.1.2 ∈ P} := by
    rw [hset, c.splitting.connectedComponentIn_vertex_preimage hp w₀ c.isManifold hloc v
      (p ⁻¹' m.cusp) hyc, c.connectedComponentIn_cusp_region hp w₀ hloc
      ⟨hyc, c.mem_region hp w₀ hX y⟩, ← connectedComponentIn_eq hyr.1]
    ext u
    exact ⟨fun h => h.1, fun h => ⟨h, c.mem_region hp w₀ hX u⟩⟩
  refine .inr ⟨y, hset ▸ hyc, fun hk => hKnc ?_, ?_, ?_⟩
  · rw [hcomp] at hk
    have hc : Continuous fun u : c.LiftedPiece hp w₀ v => u.1.1.2 := by fun_prop
    have himg : (fun u : c.LiftedPiece hp w₀ v => u.1.1.2) '' {u | u.1.1.2 ∈ P} =
        P ∩ c.C.region hp w₀ v := by
      refine Subset.antisymm (image_subset_iff.2 fun u hu => ⟨hu, c.mem_region hp w₀ hX u⟩) ?_
      rintro s ⟨hs, hsv⟩
      set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
      have hes : (e.symm ⟨s, hsv⟩).1.1.2 = s :=
        congrArg Subtype.val (e.apply_symm_apply ⟨s, hsv⟩)
      exact ⟨e.symm ⟨s, hsv⟩, mem_of_eq_of_mem (s := P) hes hs, hes⟩
    exact himg ▸ hk.image hc
  · rw [hcomp, hC]
    ext u
    refine ⟨fun hu => ⟨hu.1.1, fun h => hu.2 (st.web_subset univ (hweb' u h hu.1.2.1))⟩, ?_⟩
    rintro ⟨huP, huW⟩
    have huS : p u.1.1.2 ∉ c.C.surface := fun h =>
      huW (hnew u (hlines _ ⟨huP, c.mem_region hp w₀ hX u⟩ h))
    exact ⟨⟨huP, c.mem_pieceSet_of_notMem hp w₀ hX huS⟩,
      fun h => huW (hweb ((st.mem_web_iff_of_mem_cusp hcs huP).2 h))⟩
  · rw [hcomp]
    intro x hx
    refine ⟨hlines _ ⟨hx, c.mem_region hp w₀ hX x⟩, fun hxW => ?_⟩
    by_cases hxS : p x.1.1.2 ∈ c.C.surface
    · exact .inr (hlines _ ⟨hx, c.mem_region hp w₀ hX x⟩ hxS)
    · exact .inl (hcs ⟨hx, st.web_subset univ (hweb' x hxW hxS)⟩)

include hX hf hl hweb' hnew hlink hmem hband hsep hnadj in
/-- **The cell of a region off the surface** is kept or crossed. -/
theorem child_cell_component_cases {s : Set F'} (hs : IsCell D' s) {y : c.LiftedPiece hp w₀ v}
    (hy : y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ) (hyS : p y.1.1.2 ∉ c.C.surface)
    (h : IsCellRegion D' place link s (connectedComponentIn
      ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ) y)) :
    (s ⊆ range f ∧ IsCell D (Subtype.val '' (f ⁻¹' s)) ∧ ∃ r ∈ regions p D st.place st.link,
        IsCellRegion D st.place st.link (Subtype.val '' (f ⁻¹' s)) r ∧
          connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
            web D' place link univ) y = {u | u.1.1.2 ∈ r}) ∨
      c.IsCrossedRegion st hp w₀ f face s (connectedComponentIn
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  rcases c.child_component_cases st hp w₀ f hX hf hl hweb' hnew face hband hsep hnadj hy hyS with
    ⟨s', -, hs', hcase⟩ | ⟨w, -, -, hC, hW⟩
  · obtain rfl : s' = s := Subset.antisymm
      (fun u hu => let ⟨z, hz, hzu⟩ := hs'.meets_place u hu
        c.child_mem_of_mem_closure hp w₀ hmem h hzu hz)
      (fun u hu => let ⟨z, hz, hzu⟩ := h.meets_place u hu
        c.child_mem_of_mem_closure hp w₀ hmem hs' hzu hz)
    exact hcase
  exfalso
  obtain ⟨u, hu, u', hu', hadj⟩ : ∃ u ∈ s, ∃ u' ∈ s, D'.Adj u u' := by
    rcases hs with ⟨a, b, d, hab, -, -, rfl⟩ | ⟨a, b, d, e, hsq, rfl⟩
    · exact ⟨a, by simp, b, by simp, hab⟩
    · exact ⟨a, by simp, b, by simp, hsq.1⟩
  obtain ⟨x, hx, hxn⟩ := hlink u u' hadj
  refine hxn ((hW x ?_).2 (.inr (mem_iUnion₂.2 ⟨u, mem_univ u, mem_iUnion₂.2
    ⟨u', mem_univ u', mem_iUnion.2 ⟨hadj, hx⟩⟩⟩)))
  refine closure_minimal ?_ (Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed ?_ w)
    (h.link_subset u hu u' hu' hadj hx)
  · exact hC.trans_subset sdiff_subset
  · rw [c.cusp_eq]
    exact (c.isClosed_cusp.preimage c.splitting.continuous).preimage (by fun_prop)

include hX hf hl hweb' hnew hlink hmem hband hsep hnadj in
/-- **A cell has one region off the surface.** -/
theorem child_cell_component_unique {s : Set F'} (hs : IsCell D' s)
    {y₁ y₂ : c.LiftedPiece hp w₀ v}
    (hy₁ : y₁ ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ) (hyS₁ : p y₁.1.1.2 ∉ c.C.surface)
    (hy₂ : y₂ ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ) (hyS₂ : p y₂.1.1.2 ∉ c.C.surface)
    (h₁ : IsCellRegion D' place link s (connectedComponentIn
      ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ) y₁))
    (h₂ : IsCellRegion D' place link s (connectedComponentIn
      ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ) y₂)) :
    connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y₁ =
      connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y₂ := by
  set A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ
  have key := fun (y : c.LiftedPiece hp w₀ v) hy hyS h => c.child_cell_component_cases st hp w₀ f
    hmem hX hf hl hweb' hnew hlink face hband hsep hnadj hs (y := y) hy hyS h
  rcases key y₁ hy₁ hyS₁ h₁ with
      ⟨hs₁, ht, r₁, hr₁, hc₁, he₁⟩ | ⟨-, ⟨n, hn, hnr⟩, hall₁⟩ <;>
    rcases key y₂ hy₂ hyS₂ h₂ with
      ⟨hs₂, -, r₂, hr₂, hc₂, he₂⟩ | ⟨-, ⟨n', hn', hnr'⟩, hall₂⟩
  · rw [he₁, he₂, (st.cell_region _ ht).unique ⟨hr₁, hc₁⟩ ⟨hr₂, hc₂⟩]
  · exact absurd (hs₁ hn') hnr'
  · exact absurd (hs₂ hn) hnr
  obtain ⟨z₁, hzv₁, hz₁, hn₁, hQ₁⟩ := hall₁ n hn hnr
  obtain ⟨z₂, hzv₂, hz₂, hn₂, hQ₂⟩ := hall₂ n hn hnr
  have hmono := connectedComponentIn_mono z₁ (preimage_mono inter_subset_right)
    (hsep z₁ hzv₁ z₂ hzv₂ hz₁ hz₂ (hn₁.symm.trans hn₂))
  rw [← connectedComponentIn_eq hmono] at hQ₂
  have hzc : p z₁ ∈ m.cusp := by
    obtain ⟨t, ht, -⟩ := not_disjoint_iff.1 hz₁.2.2
    exact ((connectedComponentIn_nonempty_iff (F := p ⁻¹' (c.C.surface ∩ m.cusp))).1 ⟨t, ht⟩).2
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1
    ⟨z₁, c.mem_closure_cuspPiece hp w₀ hX (c.cusp_subset hzc) hz₁.2.1 hzv₁⟩
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hqv : q ∈ c.C.region hp w₀ v := .inl hq.1.2
  have heq : (e.symm ⟨q, hqv⟩).1.1.2 = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hqv⟩)
  have hy' := hq
  rw [← heq] at hy'
  rw [connectedComponentIn_eq (hQ₁ hy'), ← connectedComponentIn_eq (hQ₂ hy')]

include hX hf hl hweb' hnew hmem hband hsep hnadj in
/-- **The region at a crossing arc** has the two kept faces and the face of the arc in its
cell. -/
theorem exists_child_cell_of_arc {z : W} (hzv : z ∈ c.C.region hp w₀ v)
    (hz : c.IsCrossingPoint p z) {a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}} (hab : a ≠ b)
    (ha : (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty)
    (hb : (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty) :
    ∃ y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ,
      p y.1.1.2 ∉ c.C.surface ∧ ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧ f a ∈ s ∧ f b ∈ s ∧ face z ∈ s := by
  set A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ
  set Q := (connectedComponentIn (p ⁻¹' m.cusp) z ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned
  have hzc : p z ∈ m.cusp := ((connectedComponentIn_nonempty_iff
    (F := p ⁻¹' (c.C.surface ∩ m.cusp))).1 (ha.mono inter_subset_left)).2
  have hzQ : z ∈ closure Q :=
    c.mem_closure_cuspPiece hp w₀ hX (c.cusp_subset hzc) hz.2.1 hzv
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨z, hzQ⟩
  have hQv : Q ⊆ c.C.region hp w₀ v := fun t ht => .inl ht.1.2
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  set y := e.symm ⟨q, hQv hq⟩
  have hyq : y.1.1.2 = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hQv hq⟩)
  have hyS : p y.1.1.2 ∉ c.C.surface := by rw [hyq]; exact hq.1.2.1
  have hyW : y.1.1.2 ∉ web D st.place st.link univ := by
    rw [hyq]; exact fun h => hq.2 (st.web_subset univ h)
  have hy : y ∈ A := by
    refine ⟨?_, fun h => hyW (hweb' y h hyS)⟩
    rw [c.preimage_boundary hp w₀, mem_ofPred_eq, hyq]
    exact .inl (c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) z hq.1.1))
  -- the band hangs on the component
  obtain ⟨B, hB⟩ := hband z hzv hz a b hab ha hb
  set x := e.symm ⟨z, hzv⟩
  have hxz : x.1.1.2 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv⟩)
  have hxB : x ∈ B.set := B.arc_subset <| by
    rw [mem_ofPred_eq, hxz]
    refine ⟨mem_connectedComponentIn ⟨hz.1, hzc⟩, fun h => hz.2.1 ?_⟩
    obtain ⟨u, hu⟩ := st.exists_side z h
    exact st.place_subset u (hu ▸ mem_connectedComponentIn h)
  have hBA : B.set ⊆ A := fun u hu =>
    ⟨(c.preimage_boundary hp w₀).symm ▸ .inr (B.set_subset hu).1, (B.set_subset hu).2⟩
  have hQC : {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ Q} ⊆ connectedComponentIn A y := by
    refine fun u hu => c.preimage_component_subset st hp w₀ hX hweb' hy hyS hyW ?_
    refine c.cuspPiece_subset st hp w₀ (c.isPreconnected_cuspPiece hp w₀ hzc v) ?_ hu
    rw [hyq]
    exact hq
  have hxC : x ∈ connectedComponentIn A y := by
    have hxcl : x ∈ closure (connectedComponentIn A y) := closure_mono hQC <| by
      rw [c.closure_preimage_region hp w₀ hX hQv, mem_ofPred_eq, hxz]
      exact hzQ
    refine (isPreconnected_connectedComponentIn.subset_closure (subset_insert x _)
      (insert_subset hxcl subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem x (mem_connectedComponentIn hy))
        (insert_subset (hBA hxB) (connectedComponentIn_subset A y)) (mem_insert x _)
  have hBC : B.set ⊆ connectedComponentIn A y := by
    rw [connectedComponentIn_eq hxC]
    exact B.isPreconnected.subset_connectedComponentIn hxB hBA
  rcases c.child_component_cases st hp w₀ f hX hf hl hweb' hnew face hband hsep hnadj hy hyS with
    ⟨s, hs, hsC, -⟩ | ⟨w, -, -, hC, hW⟩
  · have hface : ∀ u ∈ ({f a, f b, B.face} : Set F'), u ∈ s := fun u hu =>
      let ⟨t, ht, htu⟩ := B.meets_place u hu
      c.child_mem_of_mem_closure hp w₀ hmem hsC htu (closure_mono hBC ht)
    exact ⟨y, hy, hyS, s, hs, hsC, hface _ (by simp), hface _ (by simp),
      hB ▸ hface _ (by simp)⟩
  · exact absurd (hnew x ((hW x (hC.le hxC).1).1 (hxz.symm ▸ hz.1))) (hBA hxB).2

include hX hf hl hweb' in
/-- **The region of a cell of kept faces.** -/
theorem exists_child_cell_of_kept {t : Set F} (ht : IsCell D t)
    (htv : ∀ u ∈ t, v ∈ c.C.vertexSet hp w₀ (st.place u)) :
    ∃ y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ,
      p y.1.1.2 ∉ c.C.surface ∧ IsCellRegion D' place link (f '' (Subtype.val ⁻¹' t))
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  obtain ⟨r, ⟨hr, hcell⟩, -⟩ := st.cell_region t ht
  have hd : Disjoint r (p ⁻¹' c.C.surface) := disjoint_left.2 fun z₀ hz₀ hz₀S => by
    obtain ⟨a, b, x, x', hsq, rfl, hab, hoff, hgate⟩ :=
      c.exists_crossed_square st hp hr ht hcell hz₀ hz₀S
    have hxoff : Disjoint (st.place x) (p ⁻¹' m.traces) := hoff.mono_left subset_union_left
    obtain ⟨q, hq, hqx⟩ := hcell.meets_place x (by simp)
    obtain ⟨q', hq', hqr⟩ := mem_closure_iff_nhds.1 hq _
      ((c.C.isOpen_pieceSet_compl hp w₀ v).mem_nhds
      (c.mem_pieceSet_of_disjoint st hp w₀ hX hxoff (htv x (by simp)) hqx))
    obtain ⟨_, -, -, -, ⟨-, hiff⟩ | ⟨_, -, -, -, -, -, hxv, -⟩⟩ :=
      c.crossed_piece_cases st hp w₀ hX hr hcell hsq hab hoff hz₀ hz₀S
        (fun z h h' => ⟨(hgate z h h').1, (hgate z h h').2.1, (hgate z h h').2.2.1⟩)
        (v := v) ⟨q', hqr, hq'⟩
    · exact hiff.1 (htv x (by simp)) (htv x' (by simp))
    · exact hxv (htv x (by simp))
  obtain ⟨w, hw, rfl⟩ := id hr
  have hwr := mem_connectedComponentIn hw
  obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
    hd hwr
  have htk : ∀ u ∈ t, k ∈ c.C.vertexSet hp w₀ (st.place u) := fun u hu => by
    obtain ⟨q, hq, hqu⟩ := hcell.meets_place u hu
    exact ⟨q, hqu, closure_minimal (fun s hs => .inl (hk hs)) (c.C.isClosed_region hp w₀ k) hq⟩
  obtain rfl : k = v := by
    by_contra hkv
    have hone : ∀ u ∈ t, ¬ Disjoint (st.place u) (p ⁻¹' m.traces) := fun u hu h =>
      hkv (c.eq_of_mem_vertexSet_of_disjoint st hp w₀ hX h (htk u hu) (htv u hu))
    rcases ht with ⟨a, b, d, hab, hbd, hda, rfl⟩ | ⟨a, b, d, e, hsq, rfl⟩
    · -- three faces at both vertices cross the first edge between them
      obtain ⟨P, hP⟩ := ((c.C.isTree_graph hloc).existsUnique_path k v).exists
      have hmid : ∀ u ∈ ({a, b, d} : Set F), P.getVert 1 ∈ c.C.vertexSet hp w₀ (st.place u) :=
        fun u hu => by
        classical
        obtain ⟨Q⟩ := c.C.preconnected_induce_vertexSet hp w₀ hloc (st.isPreconnected_place u)
          ⟨k, htk u hu⟩ ⟨v, htv u hu⟩
        set Q' := Q.map (SimpleGraph.Embedding.induce _).toHom
        have hQP : Q'.bypass = P :=
          ((c.C.isTree_graph hloc).existsUnique_path k v).unique Q'.bypass_isPath hP
        have hmem' := Q'.support_bypass_subset_support
          (hQP.symm ▸ P.getVert_mem_support 1 : P.getVert 1 ∈ Q'.bypass.support)
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem'
        obtain ⟨⟨j, hj⟩, -, hje⟩ := hmem'
        exact hje ▸ hj
      have hadj : (c.C.graph (p w₀)).Adj k (P.getVert 1) :=
        P.adj_snd (SimpleGraph.Walk.not_nil_of_ne hkv)
      obtain ⟨e, he⟩ : ∃ e, ∀ u ∈ ({a, b, d} : Set F),
          (st.place u ∩ hp.pieceSet w₀ e).Nonempty := by
        rcases (c.C.graph_adj_iff hloc).1 hadj with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
        · exact ⟨e, fun u hu => (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
            (st.isPreconnected_place u) e).2 ⟨h1 ▸ htk u hu, h2 ▸ hmid u hu⟩⟩
        · exact ⟨e, fun u hu => (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
            (st.isPreconnected_place u) e).2 ⟨h1 ▸ hmid u hu, h2 ▸ htk u hu⟩⟩
      exact st.not_three_crossing c hp hX w₀ hab hbd hda (he a (by simp)) (he b (by simp))
        (he d (by simp))
    · rcases st.square_cases a b d e hsq with ⟨w', hw'⟩ | ⟨w', ⟨-, hoff⟩ | ⟨-, hoff⟩⟩
      · exact hone a (by simp) (disjoint_left.2 fun s hs => (connectedComponentIn_subset
          (p ⁻¹' (m.patterned \ m.traces)) w' (hw' a (.inl rfl) hs)).2)
      · exact hone b (by simp) (hoff.mono_left subset_union_left)
      · exact hone a (by simp) (hoff.mono_left subset_union_left)
  obtain ⟨-, -, hsC⟩ := c.child_isCellRegion_of_disjoint hp w₀ st hX f hf hl ht hcell
    fun s hs => .inl (hk hs)
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc k
  have hwv : w ∈ c.C.region hp w₀ k := .inl (hk hwr)
  have hyw : (e.symm ⟨w, hwv⟩).1.1.2 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwv⟩)
  have hyS : p (e.symm ⟨w, hwv⟩).1.1.2 ∉ c.C.surface := by rw [hyw]; exact (hk hwr).1
  refine ⟨e.symm ⟨w, hwv⟩, ⟨?_, fun h => hw.2 (hyw ▸ hweb' _ h hyS)⟩, hyS, ?_⟩
  · rw [c.preimage_boundary hp w₀, mem_ofPred_eq, hyw]
    exact .inl hw.1
  · rw [c.child_component_of_disjoint hp w₀ st hX hweb hweb' hr hd (by rw [hyw]; exact hwr)]
    exact hsC

end Manifold3.Pattern.Cut

end
