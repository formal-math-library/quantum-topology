/-
The triangulation on which a network of the prescription is placed.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Bands
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Fitting
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Shrunk

/-!
# The triangulation of a network

A deformation which takes the coupons of a network of the prescription to their places takes its
planar part to a triangulation, on which the prescription places this network.

## Main results

* `DefectTQFT.FRS.Network.IsFitting.exists_placement`
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons} {r : Fin N.graph.ribbons}

/-- At every vertex of the triangulation an edge ends. -/
theorem IsAssembled.exists_end (hA : N.IsAssembled)
    {b : N.TEdge → Bool → Fin N.graph.ribbons × Bool}
    {v : N.TEdge → Bool → Fin N.graph.coupons} (hb : ∀ e i, N.IsEnd e i (b e i))
    (hv : ∀ e i, ∃ top, b e i ∈ N.graph.legs (v e i) top) (hc : N.IsCorner c) :
    ∃ e i, v e i = c := by
  have h : Nat.card {ε : N.TEdge × Bool // v ε.1 ε.2 = c} ≠ 0 := by
    rw [hA.card_ends hb hv hc, hA.ncard_lines hc]
    split <;> decide
  obtain ⟨⟨ε, h⟩⟩ := (Nat.card_ne_zero.1 h).1
  exact ⟨ε.1, ε.2, h⟩

variable {d : X.carrier → ℝ} {π : X.carrier → X.carrier} {t : X.carrier → ℝ}
  {H : ℝ → X.carrier → X.carrier} {b : N.TEdge → Bool → Fin N.graph.ribbons × Bool}
  {v : N.TEdge → Bool → Fin N.graph.coupons} {g : N.TEdge → ℝ → X.carrier}
  {σ : N.TEdge → ℝ → N.Piece} (hA : N.IsAssembled) (hP : N.IsPlacedIn t)
  (hS : N.IsShiftedBoundary d π) (hH : N.IsShrinking d H)
  (hE : N.IsEdgeSystem (N.place H) b v g σ)

namespace IsEdgeSystem

include hE

/-- The coupon at which an edge ends. -/
theorem eq_coupon {e : N.TEdge} {i top : Bool} {β : Fin N.graph.ribbons × Bool}
    (h : N.IsEnd e i β) (hc : β ∈ N.graph.legs c top) : v e i = c := by
  obtain ⟨top', h'⟩ := hE.mem_legs e i
  exact (legs_eq_of_mem ((hE.isEnd e i).unique h ▸ h') hc).1

theorem eq_level (e : N.TEdge) (i : Bool) : g e (level i) = N.place H (.inr (v e i)) := by
  cases i
  exacts [(hE.isCourse e).zero, (hE.isCourse e).one]

/-- The vertex at which a ribbon of a module ends or starts. -/
theorem edge_outer (m : {r // N.EndsAsModule r}) {i top : Bool}
    (hc : (m.1, i) ∈ N.graph.legs c top) : g (.inr m) (level i) = N.place H (.inr c) := by
  rw [hE.eq_level, hE.eq_coupon (e := .inr m) (i := i) rfl hc]

include hA hP hS hH

/-- The pieces inside an edge. -/
theorem mem_image_iff {a : N.Piece} (ha : a ∈ N.pieces) (e : N.TEdge) :
    N.place H a ∈ g e '' Ioo 0 1 ↔ a ∈ N.edgePieces e := by
  rw [(hE.isCourse e).image_eq]
  refine ⟨fun ⟨a', ha', h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  exact hH.injOn_place hA hP hS (hA.edgePieces_subset e ha') ha h ▸ ha'

/-- **The union of the edges** is the image of the shadow. -/
theorem mem_iUnion_iff (hc : IsCollar d π) {x : X.carrier} (hx : 1 ≤ d x) :
    H 1 x ∈ ⋃ e, g e '' Icc 0 1 ↔ x ∈ N.shadow := by
  rw [← hH.mem_image_place_iff hA hP hS hx hc, mem_iUnion]
  constructor
  · rintro ⟨e, t, ht, h⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨_, inr_mem_pieces (v e false), (hE.eq_level e false).symm.trans h⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact ⟨_, inr_mem_pieces (v e true), (hE.eq_level e true).symm.trans h⟩
    obtain ⟨a, ha, h'⟩ := (hE.isCourse e).image_eq.subset ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨a, hA.edgePieces_subset e ha, h'.trans h⟩
  · have key : ∀ {a e}, a ∈ N.edgePieces e → N.place H a = H 1 x →
        ∃ e, H 1 x ∈ g e '' Icc 0 1 := fun {a e} ha h =>
      ⟨e, h ▸ image_mono Ioo_subset_Icc_self
        ((hE.mem_image_iff hA hP hS hH (hA.edgePieces_subset e ha) e).2 ha)⟩
    rintro ⟨⟨r, s⟩ | c, ha, h⟩
    · obtain ⟨hr, hs⟩ := ha r s rfl
      obtain ⟨e, he⟩ := hA.exists_mem_edgePieces hr
      exact key (he ⟨s, hs, rfl⟩) h
    · by_cases hcc : N.IsCorner c
      · obtain ⟨e, i, rfl⟩ := hA.exists_end hE.isEnd hE.mem_legs hcc
        exact ⟨e, level i, by cases i <;> simp [level], (hE.eq_level e i).trans h⟩
      · obtain ⟨e, he⟩ := hA.exists_mem_edgePieces_of_not_isCorner hcc
        exact key he h

/-- **The valences** of the triangulation. -/
theorem card_eq (hc : N.IsCorner c) :
    Nat.card {ε : N.TEdge × Bool // g ε.1 (level ε.2) = N.place H (.inr c)} =
      match N.kind c with
      | .bulkField _ => 2
      | .boundaryField _ => 2
      | _ => 3 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun ε => ?_)).trans
    ((hA.card_ends hE.isEnd hE.mem_legs hc).trans (hA.ncard_lines hc))
  rw [hE.eq_level]
  exact ⟨fun h => Sum.inr_injective (hH.injOn_place hA hP hS (inr_mem_pieces _)
    (inr_mem_pieces _) h), fun h => by rw [h]⟩

/-- **The edges on the boundary** cover it. -/
theorem boundary_eq : (𝓡∂ 2).boundary X.carrier =
    ⋃ r : {r // N.EndsAsModule r}, g (.inr r) '' Icc 0 1 := by
  refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun r => ?_)
  · have hcp : ∀ {x}, d x = 1 → ∀ c, N.IsOuter c → x ∈ N.plaque c '' unitSquare →
        H 1 x ∈ ⋃ r : {r // N.EndsAsModule r}, g (.inr r) '' Icc 0 1 := by
      intro x hx c hc hxc
      obtain ⟨m, hm, hmc⟩ : ∃ m, N.EndsAsModule m ∧ (m, true) ∈ N.graph.legs c false := by
        rcases hc with ⟨y, hk⟩ | ⟨b, hk⟩
        · obtain ⟨m, -, -, hl, -, hm, -⟩ := hA.legs_boundaryVertex hk
          exact ⟨m, hm, by simp [hl]⟩
        · obtain ⟨m, u, -, hl, -, hm, -⟩ := hA.legs_boundaryField hk
          exact ⟨m, hm, by simp [hl]⟩
      refine mem_iUnion.2 ⟨⟨m, hm⟩, 1, by simp, ?_⟩
      rw [hH.eq_place hA hP hS hxc hx.ge, ← hE.eq_coupon (e := .inr ⟨m, hm⟩) (i := true) rfl hmc]
      exact hE.eq_level _ true
    obtain ⟨x, hx, rfl⟩ := hH.boundary.superset hz
    have hx : d x = 1 := hx
    rcases hS.1 x hx with ⟨r, hr, s, hs, rfl⟩ | ⟨c, hc, hxc⟩
    · obtain ⟨c, hc⟩ := hA.exists_root hr.isLine
      obtain ⟨c', hc'⟩ := hA.exists_tip r
      rcases hs.1.eq_or_lt with rfl | h0
      · exact hcp hx c (hA.isOuter_of_root hr hc) (N.strand_mem_plaque hc)
      rcases hs.2.eq_or_lt with rfl | h1
      · exact hcp hx c' (hr.isOuter hc') (N.strand_mem_plaque hc')
      · exact mem_iUnion.2 ⟨⟨r, hr⟩, image_mono Ioo_subset_Icc_self ((hE.mem_image_iff hA hP hS hH
          (inl_mem_pieces hr.isLine ⟨h0, h1⟩) (.inr ⟨r, hr⟩)).2 ⟨s, ⟨h0, h1⟩, rfl⟩)⟩
    · exact hcp hx c hc hxc
  · have hv : ∀ i, g (.inr r) (level i) ∈ (𝓡∂ 2).boundary X.carrier := by
      intro i
      rw [hE.eq_level, hH.place_mem_boundary_iff hA hP hS]
      obtain ⟨c, hc⟩ := hA.exists_root r.2.isLine
      obtain ⟨c', hc'⟩ := hA.exists_tip r.1
      cases i
      · exact hE.eq_coupon (e := .inr r) (i := false) rfl hc ▸ hA.isOuter_of_root r.2 hc
      · exact hE.eq_coupon (e := .inr r) (i := true) rfl hc' ▸ r.2.isOuter hc'
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hv false
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hv true
    · obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := (hE.isCourse (.inr r)).image_eq.subset ⟨t, ⟨h0, h1⟩, rfl⟩
      rw [← h', ← hH.boundary]
      exact mem_image_of_mem _ (hS.2.1 r.1 r.2 s (Ioo_subset_Icc_self hs))

end IsEdgeSystem

section Fitting

variable {D : Double X} (h : N.IsFitting d π H) (hN : N.IsAssembled) (hp : N.IsPlacedIn D.height)
  (hs : N.IsShiftedBoundary d π)

include h in
/-- Where the field of a bulk insertion goes. -/
theorem IsFitting.place_bulkField {p : X.Bulk} (hk : N.kind c = .bulkField p) :
    N.place H (.inr c) = X.bulkPt p :=
  h.bulkPt c p hk 0 zero_mem_unitSquare

include h hN hp hs

/-- Where a coupon on the boundary goes. -/
theorem IsFitting.place_boundaryVertex {y} (hk : N.kind c = .boundaryVertex y) :
    N.place H (.inr c) = y := by
  obtain ⟨x, hx, hd, e, -⟩ := h.bdryTrack c y (.inl ⟨y, hk, rfl⟩)
  exact (h.isShrinking.eq_place hN hp hs hx hd.ge).symm.trans e

/-- Where the field of a boundary insertion goes. -/
theorem IsFitting.place_boundaryField {p : X.Bdry} (hk : N.kind c = .boundaryField p) :
    N.place H (.inr c) = X.bdryPt p := by
  obtain ⟨x, hx, hd, e, -⟩ := h.bdryTrack c _ (.inr ⟨p, hk, rfl⟩)
  exact (h.isShrinking.eq_place hN hp hs hx hd.ge).symm.trans e

include hE

/-- At an insertion two edges end. -/
theorem IsEdgeSystem.card_of_mark {x : X.carrier} (hx : x ∈ range X.bulkPt ∪ range X.bdryPt) :
    Nat.card {ε : N.TEdge × Bool // g ε.1 (level ε.2) = x} = 2 := by
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨c, hk, -⟩ := hN.2.1 p
    rw [← h.place_bulkField hk]
    exact (hE.card_eq hN hp hs h.isShrinking ⟨by simp [hk], by simp [hk]⟩).trans (by simp [hk])
  · obtain ⟨c, hk, -⟩ := hN.2.2.2.1 p
    rw [← h.place_boundaryField hN hp hs hk]
    exact (hE.card_eq hN hp hs h.isShrinking ⟨by simp [hk], by simp [hk]⟩).trans (by simp [hk])

/-- At every other vertex three edges end. -/
theorem IsEdgeSystem.card_of_not_mark {ε : N.TEdge × Bool}
    (hε : g ε.1 (level ε.2) ∉ range X.bulkPt ∪ range X.bdryPt) :
    Nat.card {ε' : N.TEdge × Bool // g ε'.1 (level ε'.2) = g ε.1 (level ε.2)} = 3 := by
  rw [hE.eq_level ε.1 ε.2] at hε ⊢
  refine (hE.card_eq hN hp hs h.isShrinking (hE.isCorner _ _)).trans ?_
  split
  · next p hk => exact absurd (.inl ⟨p, (h.place_bulkField hk).symm⟩) hε
  · next p hk => exact absurd (.inr ⟨p, (h.place_boundaryField hN hp hs hk).symm⟩) hε
  · rfl

variable {half : {c // N.kind c = .edge} × Bool → Fin N.graph.ribbons}
  {link : X.Bulk → Fin N.graph.ribbons} {column : X.Bulk → Bool → Fin N.graph.ribbons}
  {leg : X.Bdry → Fin N.graph.ribbons} {ahead behind : X.Bulk → {c // N.kind c = .edge} × Bool}
  (hB : N.IsBandSystem half link column leg ahead behind)

include hB

omit h hN hp hs in
/-- The vertex at which a half of an inner edge starts. -/
theorem IsEdgeSystem.edge_inner (e : {c // N.kind c = .edge} × Bool)
    (hc : (half e, false) ∈ N.graph.legs c true) (hk : ∀ p, N.kind c ≠ .pair p) :
    g (.inl e.1) (level e.2) = N.place H (.inr c) := by
  rw [hE.eq_level, hE.eq_coupon (e := .inl e.1) (i := e.2)
    ⟨half e, hB.getElem?_half e, .inl ⟨rfl, ?_⟩⟩ hc]
  rintro r' ⟨q, p, hq, hl⟩
  exact hk p ((legs_eq_of_mem (c := q) (top := true) (by simp [hl]) hc).1 ▸ hq)

/-- **The germs of the bulk insertions** are covered. -/
theorem IsEdgeSystem.germ (p : X.Bulk) : ∃ f, IsBulkArc p f ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1, |s - level (ahead p).2| < 1 / 2 ∧
      g (.inl (ahead p).1) s = f t) ∧
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1, |s - level (behind p).2| < 1 / 2 ∧
      g (.inl (behind p).1) s = f t := by
  have harm : ∀ (e : {c // N.kind c = .edge} × Bool), ∀ a ∈ N.armPieces (half e),
      ∃ s ∈ Icc (0 : ℝ) 1, |s - level e.2| < 1 / 2 ∧ g (.inl e.1) s = N.place H a := by
    intro e a ha
    obtain ⟨t, ⟨ht, hlt⟩, rfl⟩ := hE.arm e.1 e.2 _ (hB.getElem?_half e) ha
    exact ⟨t, Ioo_subset_Icc_self ht, hlt, (hE.isCourse _).eq t ht⟩
  have hlev : ∀ i, level i ∈ Icc (0 : ℝ) 1 := by simp [level]
  have hlink := hB.endsAtBulk hN p
  obtain ⟨c, hk, -⟩ := hN.2.1 p
  obtain ⟨hl, hl'⟩ := hB.bulkField p c hk
  have hal : (half (ahead p), false) ∈ N.graph.legs c true := by simp [hl']
  have hll : (link p, true) ∈ N.graph.legs c false := by simp [hl]
  obtain ⟨f, hf, h₁, h₂⟩ := h.germ p _ _ hlink ⟨c, hk, hal⟩
  refine ⟨f, hf, h₁.mono ?_, h₂.mono ?_⟩
  · rintro t ⟨s, hs', e⟩
    rcases hs'.1.eq_or_lt with rfl | h0
    · refine ⟨_, hlev _, by simp, (hE.edge_inner hB _ hal (by simp [hk])).trans (.trans ?_ e)⟩
      exact (h.isShrinking.eq_place hN hp hs (N.strand_mem_plaque hal)
        (hs.one_le_depth_line hN hp (hB.endsAtEdge _).isLine (hlev _))).symm
    · obtain ⟨s', hs'', hlt, e'⟩ := harm (ahead p) (.inl (half (ahead p), s))
        (.inl ⟨s, ⟨h0, by linarith [hs'.2]⟩, rfl⟩)
      exact ⟨s', hs'', hlt, e'.trans e⟩
  · rintro t ⟨s, hs', e⟩
    rcases hs'.2.eq_or_lt with rfl | h1
    · refine ⟨_, hlev (behind p).2, by simp, (hE.eq_level _ _).trans (.trans ?_ e)⟩
      rw [hE.eq_coupon (e := .inl (behind p).1) (i := (behind p).2)
        ⟨_, hB.getElem?_half (behind p), .inr ⟨link p, hB.isBefore hN p, rfl⟩⟩ hll]
      exact (h.isShrinking.eq_place hN hp hs (N.strand_mem_plaque hll)
        (hs.one_le_depth_line hN hp hlink.isLine (hlev _))).symm
    · obtain ⟨s', hs'', hlt, e'⟩ := harm (behind p) (.inl (link p, s))
        (.inr (.inl ⟨link p, hB.isBefore hN p, s, ⟨by linarith [hs'.1], h1⟩, rfl⟩))
      exact ⟨s', hs'', hlt, e'.trans e⟩

end Fitting

/-- **The triangulation of a network of the prescription**: it is placed on the triangulation to
which it shrinks. -/
theorem IsFitting.exists_placement {D : Double X} (h : N.IsFitting d π H) (hN : N.IsAssembled)
    (hp : N.IsPlacedIn D.height) (hd : IsCollar d π) (hs : N.IsShiftedBoundary d π)
    (hf : HasDiscFaces d N.shadow) : ∃ T : DualTriangulation X, Nonempty (T.Placement N D) := by
  have hH := h.isShrinking
  obtain ⟨half, link, column, leg, ahead, behind, hB⟩ := hN.exists_isBandSystem
  obtain ⟨b, v, g, σ, hE⟩ := hN.exists_isEdgeSystem (Φ := N.place H) fun r hr c c' =>
    hH.exists_isCourse hN hp hs hr
  let T : DualTriangulation X :=
    { Inner := {c // N.kind c = .edge}
      Outer := {r // N.EndsAsModule r}
      finite_inner := inferInstance
      finite_outer := inferInstance
      edge := g
      continuousOn_edge := fun e => (hE.isCourse e).continuousOn
      edge_injective := fun e e' s hs₁ s' hs₂ => IsCourse.injective hE.isCourse
        (hH.injOn_place hN hp hs) (fun e i => inr_mem_pieces _) hN.edgePieces_subset
        (fun e e' x => hN.eq_of_mem_edgePieces) (fun e i => (hE.isCorner e i).notMem_edgePieces)
        hs₁ hs₂
      card_of_mark := fun x => hE.card_of_mark h hN hp hs
      card_of_not_mark := fun ε => hE.card_of_not_mark h hN hp hs
      boundary_eq := hE.boundary_eq hN hp hs hH
      faces := fun z => hH.faces hs hd hf fun x => hE.mem_iUnion_iff hN hp hs hH hd
      ahead := ahead
      behind := behind
      germ := hE.germ h hN hp hs hB }
  have hF := hB.bijective hN (T := T) (.refl _) (.refl _)
  have hput : ∀ {c S}, N.place H (.inr c) ∈ S → N.IsPutOn d H c S := (hH.isPutOn_iff hN hp hs).2
  have hin : ∀ {a e}, a ∈ N.edgePieces (.inl e) → N.place H a ∈ g (.inl e) '' Ioo 0 1 := fun ha =>
    (hE.mem_image_iff hN hp hs hH (hN.edgePieces_subset _ ha) _).2 ha
  refine ⟨T, ⟨{
    ribbon := .ofBijective _ hF
    depth := d
    proj := π
    isCollar := hd
    deform := H
    isShrinking := hH
    shape := hN.1
    fragment := fun c => ?_
    free := fun y i => ?_
    carrier := fun x => hE.mem_iUnion_iff hN hp hs hH hd
    along := fun y e he s hs' => ?_
    crosses := fun c hc => ?_
    leg := fun p => ⟨fun s => hs.depth_boundaryLeg_lt_one hN hp hd
      ((hB.isBoundaryLeg_iff hN).2 rfl), fun x hx => ?_⟩
    bdryTrack := fun c y hy hc => ?_
    bulkTrack := fun p => ?_
    drawn := hp }⟩⟩
  · match hk : N.kind c with
    | .edge =>
      let e : {c // N.kind c = .edge} := ⟨c, hk⟩
      exact ⟨_, _, _, .edge (T := T) e false, hB.edge e, hput (hin (e := e) (.inl rfl))⟩
    | .vertex =>
      obtain ⟨r₁, r₂, r₃, hl, hl', hr₁, hr₂, hr₃⟩ := hN.legs_vertex hk
      obtain ⟨h₁, rfl⟩ := hB.exists_half r₁ hr₁
      obtain ⟨h₂, rfl⟩ := hB.exists_half r₂ hr₂
      obtain ⟨h₃, rfl⟩ := hB.exists_half r₃ hr₃
      refine ⟨{N.place H (.inr c)}, [], [.half h₁.1 h₁.2, .half h₂.1 h₂.2, .half h₃.1 h₃.2],
        .vertex (T := T) h₁ h₂ h₃ (.of_map (fun e => (half e, false)) ?_) _ fun e he => ?_,
        ⟨hl, hl'⟩, hput rfl⟩
      · have hn := N.graph.legs_nodup c true
        rwa [hl'] at hn
      · exact hE.edge_inner hB e (hl' ▸ List.mem_map_of_mem (f := fun e => (half e, false)) he)
          (by simp [hk])
    | .pair p =>
      refine ⟨_, _, _, .pair p, hB.pair p c hk, hput (hin ?_)⟩
      exact .inr ⟨_, List.mem_of_getElem? (hB.getElem?_half (behind p)), .inr (.inr ⟨c, p, rfl, hk,
        by simp [(hB.pair p c hk).2]⟩)⟩
    | .bulkField p =>
      exact ⟨_, _, _, .bulkField p, hB.bulkField p c hk, hput (h.place_bulkField hk)⟩
    | .boundaryVertex y =>
      have hy := h.place_boundaryVertex hN hp hs hk
      obtain ⟨m, a, m', hl, hl', hm, ha, hm'⟩ := hN.legs_boundaryVertex hk
      obtain ⟨e, rfl⟩ := hB.exists_half a ha
      let g₁ : {r // N.EndsAsModule r} := ⟨m, hm⟩
      let g₂ : {r // N.EndsAsModule r} := ⟨m', hm'⟩
      refine ⟨{y.1}, [.module g₁], [.half e.1 e.2, .module g₂], .boundaryVertex (T := T) y e
        ((hE.edge_inner hB e (by simp [hl']) (by simp [hk])).trans hy) (g₁, true) (g₂, false)
        (by simp) ?_, ⟨hl, hl'⟩, hput hy⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(hE.edge_outer g₁ (i := true) (top := false) (by simp [hl, g₁])).trans hy,
        (hE.edge_outer g₂ (i := false) (top := true) (by simp [hl', g₂])).trans hy⟩
    | .boundaryField p =>
      have hy := h.place_boundaryField hN hp hs hk
      obtain ⟨m, m', ⟨hl, hl'⟩, hm, hm'⟩ := hB.boundaryField p c hk
      let g₁ : {r // N.EndsAsModule r} := ⟨m, hm⟩
      let g₂ : {r // N.EndsAsModule r} := ⟨m', hm'⟩
      refine ⟨{X.bdryPt p}, [.module g₁, .leg p], [.module g₂], .boundaryField (T := T) p
        (g₁, true) (g₂, false) (by simp) ?_, ⟨hl, hl'⟩, hput hy⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(hE.edge_outer g₁ (i := true) (top := false) (by simp [hl, g₁])).trans hy,
        (hE.edge_outer g₂ (i := false) (top := true) (by simp [hl', g₂])).trans hy⟩
  · rw [hN.2.2.2.2.2]
    simp only [hB.isVertical_iff hN, hB.isBoundaryLeg_iff hN]
    exact and_congr_right fun _ => or_congr (exists₂_congr fun p above =>
      hF.1.eq_iff (b := .column p above)) (exists_congr fun p => hF.1.eq_iff (b := .leg p))
  · have key : ∀ {r a}, N.IsLine r → ¬ N.EndsAsModule r → .inl (r, s) ∈ N.edgePieces (.inl a) →
        H 1 (N.strand r s).1 ∈ g (.inl a) '' Ioo 0 1 ∧ 1 ≤ d (N.strand r s).1 ∧
          (d (N.strand r s).1 = 1 ↔ false = true) := fun {r a} hr hm ha => by
      have h1 := hs.one_lt_depth_line hN hp hr hm (Ioo_subset_Icc_self hs')
      exact ⟨hin ha, h1.le, by simp [h1.ne']⟩
    cases y with
    | half a i =>
      obtain rfl : Sum.inl a = e := Option.some_injective _ he
      exact key (hB.endsAtEdge (a, i)).isLine (fun h => h.not_endsAtEdge (hB.endsAtEdge _))
        (.inr ⟨_, List.mem_of_getElem? (hB.getElem?_half (a, i)), .inl ⟨s, hs', rfl⟩⟩)
    | module r =>
      obtain rfl : Sum.inr r = e := Option.some_injective _ he
      have h1 := hs.2.1 r.1 r.2 s (Ioo_subset_Icc_self hs')
      exact ⟨(hE.mem_image_iff hN hp hs hH (inl_mem_pieces r.2.isLine hs') (.inr r)).2
        ⟨s, hs', rfl⟩, h1.ge, by simpa using h1⟩
    | link p =>
      obtain rfl : Sum.inl (behind p).1 = e := Option.some_injective _ he
      have hp := hB.endsAtBulk hN p
      exact key hp.isLine (fun h => h.not_endsAtBulk hp) (.inr ⟨_, List.mem_of_getElem?
        (hB.getElem?_half _), .inr (.inl ⟨_, hB.isBefore hN p, s, hs', rfl⟩)⟩)
    | column p above => cases he
    | leg p => cases he
  · obtain ⟨x₀, hx₀, h, -⟩ := hs.2.2.1 c hc
    exact ⟨x₀, hx₀, h⟩
  · refine (hs.2.2.2.1 p x hx).imp_left ?_
    rintro ⟨r, hr, h⟩
    obtain rfl := (hB.isBoundaryLeg_iff hN).1 hr
    exact h
  · rw [hH.isPutOn_iff hN hp hs, mem_singleton_iff] at hc
    obtain ⟨x, hx, hdx, -, h⟩ := h.bdryTrack c y (by
      rcases (hH.place_mem_boundary_iff hN hp hs).1 (hc ▸ hy) with ⟨y', hk⟩ | ⟨p, hk⟩
      exacts [.inl ⟨y', hk, hc ▸ h.place_boundaryVertex hN hp hs hk⟩,
        .inr ⟨p, hk, hc ▸ h.place_boundaryField hN hp hs hk⟩])
    exact ⟨x, hx, hdx, h⟩
  · obtain ⟨U, hU, hU', hUp, hv, hc⟩ := h.bulkTrack p
    exact ⟨U, hU, hU', hUp, fun above => hv above _ ((hB.isVertical_iff hN).2 rfl), hc⟩

end DefectTQFT.FRS.Network

end
