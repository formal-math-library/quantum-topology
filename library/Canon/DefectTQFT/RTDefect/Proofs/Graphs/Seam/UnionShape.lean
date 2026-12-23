/-
The coupons and ribbons of a glued network.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.NearlyFRS
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionNetwork

/-!
# The combinatorics of a glued network

The coupons of a glued network are those of the pieces and of the bubbles.  The coupons of the
pieces keep their shapes, save those over the common circles, which are waiting squares of the
multiplication and of the comultiplication.  Module ribbons stay over one circle, so they run from
kept coupons to kept ones and from waiting squares to waiting squares, and a segment runs from a
bubble into the waiting square of a field.

## Main results

* `FieldTheoryResults.RTDefect.SeamPieces.shape_sideKind`: the shapes.
* `FieldTheoryResults.RTDefect.SeamFill.shape`, `FieldTheoryResults.RTDefect.SeamFill.target`,
  `FieldTheoryResults.RTDefect.SeamFill.free`: the rules of assembly up to waiting squares.
-/

open Set Function CategoryTheory MonoidalCategory MonObj ComonObj
open DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

namespace SeamPieces

variable (S : SeamPieces Y) {i : S.Index} {c : Fin (S.net i).graph.coupons}

/-- An edge stays one. -/
theorem sideKind_edge (h : (S.net i).kind c = .edge) : S.sideKind i c = .edge := by
  simp [sideKind, h]

/-- A coupon over a common circle is recorded as a vertex. -/
theorem sideKind_of_notMem {p : (S.sheet i).carrier} (hp : S.IsOver i c p)
    (h : p ∉ S.union.kept i) : S.sideKind i c = .vertex := by
  rcases hp with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩ <;> simp [sideKind, *]

/-- **The shapes of the coupons of a piece in the whole**: those of their kinds or of waiting
squares. -/
theorem shape_sideKind (i : S.Index) (c : Fin (S.net i).graph.coupons) :
    (((S.net i).kind c).bottom = (S.sideKind i c).bottom ∧
        ((S.net i).kind c).top = (S.sideKind i c).top ∧
        ((S.net i).kind c).morphism = (S.sideKind i c).morphism) ∨
      S.sideKind i c = .vertex ∧
        ((((S.net i).kind c).bottom = [A, A] ∧ ((S.net i).kind c).top = [A] ∧
            ((S.net i).kind c).morphism = Arrow.mk μ[A]) ∨
          (((S.net i).kind c).bottom = [A] ∧ ((S.net i).kind c).top = [A, A] ∧
            ((S.net i).kind c).morphism = Arrow.mk Δ[A])) := by
  match hk : (S.net i).kind c with
  | .pair b => exact isEmptyElim b
  | .bulkField b => exact isEmptyElim b
  | .vertex => exact Or.inl (by simp [sideKind, hk, CouponKind.bottom, CouponKind.top,
      CouponKind.morphism])
  | .edge => exact Or.inl (by simp [sideKind, hk, CouponKind.bottom, CouponKind.top,
      CouponKind.morphism])
  | .boundaryVertex y =>
    by_cases h : y.1 ∈ S.union.kept i
    · left
      simp only [sideKind, hk, dif_pos h, CouponKind.bottom, CouponKind.top, CouponKind.morphism]
      rw [(S.wall i).segmentLabel_eq, S.wall'.segmentLabel_eq]
      exact ⟨rfl, rfl, rfl⟩
    · right
      refine ⟨by simp [sideKind, hk, h], Or.inr ?_⟩
      simp only [CouponKind.bottom, CouponKind.top, CouponKind.morphism]
      rw [(S.wall i).segmentLabel_eq, boundaryVertexMorphism_regular]
      exact ⟨rfl, rfl, rfl⟩
  | .boundaryField b =>
    by_cases h : (S.sheet i).bdryPt b ∈ S.union.kept i
    · left
      simp only [sideKind, hk, dif_pos h, CouponKind.bottom, CouponKind.top, CouponKind.morphism]
      rw [(S.wall i).field_eq, S.wall'.field_eq, (S.wall i).source_eq, S.wall'.source_eq,
        (S.wall i).target_eq, S.wall'.target_eq, (S.wall i).colour_eq, S.wall'.colour_eq]
      exact ⟨rfl, rfl, rfl⟩
    · right
      refine ⟨by simp [sideKind, hk, h], Or.inl ?_⟩
      simp only [CouponKind.bottom, CouponKind.top, CouponKind.morphism]
      rw [(S.wall i).field_eq, (S.wall i).source_eq, (S.wall i).target_eq, (S.wall i).colour_eq]
      exact ⟨rfl, rfl, rfl⟩

/-- An end of a ribbon at a coupon is on its square. -/
theorem exists_end_plaque {r : Fin (S.net i).graph.ribbons} {e top : Bool}
    (h : (r, e) ∈ (S.net i).graph.legs c top) :
    ∃ q ∈ unitSquare, ((S.net i).strand r (level e)).1 = (S.net i).plaque c q := by
  obtain ⟨xs, -, hm, key⟩ := exists_attached_places c top
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨hj', he⟩ := key j _ hj
  exact ⟨_, ⟨Ioo_subset_Icc_self (hm _ (List.getElem_mem hj')), by cases top <;> simp [level]⟩, he⟩

/-- All points of a module ribbon are over the circle of the coupon into which it runs. -/
theorem proj_module_mem {r : Fin (S.net i).graph.ribbons}
    (hr : (r, true) ∈ (S.net i).graph.legs c false) (hm : (S.net i).EndsAsModule r)
    {p : (S.sheet i).carrier} (hp : S.IsOver i c p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    S.union.proj i ((S.net i).strand r s).1 ∈ S.union.kept i ↔ p ∈ S.union.kept i := by
  obtain ⟨q, hq, he⟩ := S.exists_end_plaque hr
  have hd := (S.shifted i).2.1 r hm
  rw [← S.proj_mem_of_isOver hp hq (he ▸ (hd (level true) (by simp [level])).le), ← he]
  refine S.mem_kept_iff_of_component (proj_mem_component (S.union.isCollar i)
    (isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn
      ((S.net i).strand_contMDiffOn r).continuousOn)) ?_
    (mem_image_of_mem (fun u => ((S.net i).strand r u).1) hs)
    (mem_image_of_mem (fun u => ((S.net i).strand r u).1) (show level true ∈ Icc (0 : ℝ) 1 by
      simp [level])))
  rintro _ ⟨u, hu, rfl⟩
  exact (hd u hu).le

/-- **A module ribbon joins coupons over one circle.** -/
theorem exists_module_target {r : Fin (S.net i).graph.ribbons} {top : Bool}
    (hr : (r, false) ∈ (S.net i).graph.legs c top) (hm : (S.net i).EndsAsModule r)
    {p : (S.sheet i).carrier} (hp : S.IsOver i c p) :
    ∃ c₁ p₁, S.IsOver i c₁ p₁ ∧ (p₁ ∈ S.union.kept i ↔ p ∈ S.union.kept i) ∧
      ((S.net i).graph.legs c₁ false)[0]? = some (r, true) := by
  obtain ⟨c₁, hc₁, h₁⟩ := id hm
  obtain ⟨p₁, hp₁⟩ := S.exists_isOver hc₁
  refine ⟨c₁, p₁, hp₁, ?_, h₁⟩
  obtain ⟨q, hq, he⟩ := S.exists_end_plaque hr
  have h0 : level false ∈ Icc (0 : ℝ) 1 := by simp [level]
  rw [← S.proj_module_mem (List.mem_of_getElem? h₁) hm hp₁ h0,
    ← S.proj_mem_of_isOver hp hq (he ▸ ((S.shifted i).2.1 r hm _ h0).le), he]

/-- A boundary leg which is not given up belongs to a kept insertion. -/
theorem mem_kept_of_leg {r : Fin (S.net i).graph.ribbons} (hr : r ∉ range (S.slotRibbon i))
    {b : (S.sheet i).Bdry} (hb : (S.net i).IsBoundaryLeg b r) :
    (S.sheet i).bdryPt b ∈ S.union.kept i := by
  refine (S.port_cases i b).resolve_right fun ⟨m, t, e⟩ => hr (S.mem_range_slotRibbon.2 ?_)
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  exact ⟨m, t, by rw [((S.boundaryLeg_unique (S.isBoundaryLeg_leg m t) hb).1 rfl)]⟩

/-- A leg of a kept insertion is not given up. -/
theorem notMem_range_of_leg {r : Fin (S.net i).graph.ribbons} {b : (S.sheet i).Bdry}
    (hb : (S.net i).IsBoundaryLeg b r) (h : (S.sheet i).bdryPt b ∈ S.union.kept i) :
    r ∉ range (S.slotRibbon i) := by
  rintro ⟨j, rfl⟩
  obtain ⟨b', hb', hn⟩ := S.slotRibbon_spec i j
  obtain rfl := (S.boundaryLeg_unique hb' hb).2 rfl
  exact hn h

/-- A module ribbon is not given up. -/
theorem notMem_range_of_module {r : Fin (S.net i).graph.ribbons}
    (h : (S.net i).EndsAsModule r) : r ∉ range (S.slotRibbon i) := by
  rintro ⟨j, rfl⟩
  obtain ⟨b, hb, -⟩ := S.slotRibbon_spec i j
  exact not_endsAsModule_leg hb h

end SeamPieces

namespace SeamFill

variable {S : SeamPieces Y} (F : SeamFill S)

/-- The coupon of a piece in the whole. -/
abbrev sideCoupon (i : S.Index) (c : Fin (S.net i).graph.coupons) :
    Fin F.network.graph.coupons :=
  F.gluing.couponEquiv ⟨Sum.inl i, c⟩

/-- The coupon of a bubble in the whole. -/
abbrev bubbleCoupon (l : S.Seam) (c : (F.bubble l).Coupon) : Fin F.network.graph.coupons :=
  F.gluing.couponEquiv ⟨Sum.inr l, c⟩

/-- The ribbon which carries on a ribbon of a piece. -/
def sideRibbon (i : S.Index) (r : Fin (S.net i).graph.ribbons) :
    Fin F.network.graph.ribbons :=
  F.gluing.ribbonEquiv (F.gluing.leg (Sum.inl i) (sideLeg (S.slotRibbon i) r))

/-- The ribbon at a leg of a bubble. -/
abbrev bubbleRibbon (l : S.Seam) (x : (F.bubble l).Inner ⊕ Fin 2) :
    Fin F.network.graph.ribbons :=
  F.gluing.ribbonEquiv (F.gluing.leg (Sum.inr l) x)

/-- The segment as a ribbon. -/
abbrev segRibbon (p : S.Seam × Bool) : Fin F.network.graph.ribbons :=
  F.gluing.ribbonEquiv (.inr p)

/-- The coupons of the whole. -/
theorem coupon_cases (K : Fin F.network.graph.coupons) :
    (∃ i c, F.sideCoupon i c = K) ∨ ∃ l c, F.bubbleCoupon l c = K := by
  obtain ⟨⟨i | l, c⟩, rfl⟩ := F.gluing.couponEquiv.surjective K
  exacts [Or.inl ⟨i, c, rfl⟩, Or.inr ⟨l, c, rfl⟩]

/-- The kind of a coupon of a piece. -/
theorem kind_side (i : S.Index) (c : Fin (S.net i).graph.coupons) :
    F.network.kind (F.sideCoupon i c) = S.sideKind i c :=
  F.gluing.network_kind (Sum.inl i) c

/-- The kind of a coupon of a bubble. -/
theorem kind_bubble (l : S.Seam) (c : (F.bubble l).Coupon) :
    F.network.kind (F.bubbleCoupon l c) = (F.bubble l).kind c :=
  F.gluing.network_kind (Sum.inr l) c

/-- The square of a coupon of a piece. -/
theorem plaque_side (i : S.Index) (c : Fin (S.net i).graph.coupons) :
    F.network.plaque (F.sideCoupon i c) = S.union.map i ∘ (S.net i).plaque c :=
  F.gluing.network_plaque (Sum.inl i) c

/-- The square of a coupon of a bubble. -/
theorem plaque_bubble (l : S.Seam) (c : (F.bubble l).Coupon) :
    F.network.plaque (F.bubbleCoupon l c) = (F.bubble l).plaque c :=
  F.gluing.network_plaque (Sum.inr l) c

/-- The ribbons of a piece at a coupon. -/
theorem legs_side (i : S.Index) (c : Fin (S.net i).graph.coupons) (top : Bool) :
    F.network.graph.legs (F.sideCoupon i c) top =
      ((S.net i).graph.legs c top).map fun b => (F.sideRibbon i b.1, !top) := by
  refine (F.gluing.graph_legs (Sum.inl i) c top).trans ?_
  exact List.map_map

/-- The ribbons at a coupon of a bubble. -/
theorem legs_bubble (l : S.Seam) (c : (F.bubble l).Coupon) (top : Bool) :
    F.network.graph.legs (F.bubbleCoupon l c) top =
      ((F.bubble l).legs c top).map fun x => (F.bubbleRibbon l x, !top) :=
  F.gluing.graph_legs (Sum.inr l) c top

/-- A slot stands for the segment of its circle and side. -/
theorem sideRibbon_slot (i : S.Index) (j : Fin (S.slotCount i)) :
    F.sideRibbon i (S.slotRibbon i j) = F.segRibbon (S.slotSeam i j) :=
  congrArg (fun x => F.gluing.ribbonEquiv (F.gluing.leg (Sum.inl i) x))
    ((sideLeg_eq_iff (S.slotRibbon_injective i) (S.slotRibbon i j) (.inr j)).2 rfl)

/-- The other ribbons stay. -/
theorem sideRibbon_inner {i : S.Index} {r : Fin (S.net i).graph.ribbons}
    (hr : r ∉ range (S.slotRibbon i)) :
    F.sideRibbon i r = F.gluing.ribbonEquiv (.inl ⟨Sum.inl i, ⟨r, hr⟩⟩) :=
  congrArg (fun x => F.gluing.ribbonEquiv (F.gluing.leg (Sum.inl i) x))
    ((sideLeg_eq_iff (S.slotRibbon_injective i) r (.inl ⟨r, hr⟩)).2 rfl)

/-- The leg over a common circle becomes its segment. -/
theorem sideRibbon_leg (l : S.Seam) (s : Bool) :
    F.sideRibbon _ (S.leg l s) = F.segRibbon (l, s) := by
  obtain ⟨j, hj, hj'⟩ := S.exists_slot l s
  rw [← hj, sideRibbon_slot, hj']

/-- Different ribbons of the pieces stay different. -/
theorem sideRibbon_injective {i i' : S.Index} {r : Fin (S.net i).graph.ribbons}
    {r' : Fin (S.net i').graph.ribbons} (h : F.sideRibbon i r = F.sideRibbon i' r') :
    (⟨i, r⟩ : Σ i, Fin (S.net i).graph.ribbons) = ⟨i', r'⟩ := by
  by_cases hr : r ∈ range (S.slotRibbon i) <;> by_cases hr' : r' ∈ range (S.slotRibbon i')
  · obtain ⟨j, rfl⟩ := hr
    obtain ⟨j', rfl⟩ := hr'
    rw [sideRibbon_slot, sideRibbon_slot] at h
    have e : S.slotSeam i j = S.slotSeam i' j' :=
      Sum.inr.inj (F.gluing.ribbonEquiv.injective h)
    exact ((S.leg_slotSeam i j).symm.trans (congrArg (fun p : S.Seam × Bool =>
      (⟨S.union.own p.1 p.2, S.leg p.1 p.2⟩ : Σ i, Fin (S.net i).graph.ribbons)) e)).trans
      (S.leg_slotSeam i' j')
  · obtain ⟨j, rfl⟩ := hr
    rw [sideRibbon_slot, sideRibbon_inner F hr'] at h
    exact absurd (F.gluing.ribbonEquiv.injective h) Sum.inr_ne_inl
  · obtain ⟨j', rfl⟩ := hr'
    rw [sideRibbon_slot, sideRibbon_inner F hr] at h
    exact absurd (F.gluing.ribbonEquiv.injective h) Sum.inl_ne_inr
  · rw [sideRibbon_inner F hr, sideRibbon_inner F hr'] at h
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (F.gluing.ribbonEquiv.injective h))
    obtain rfl := Sum.inl.inj e1
    exact congrArg (fun x : {r // r ∉ range (S.slotRibbon i)} =>
      (⟨i, x.1⟩ : Σ i, Fin (S.net i).graph.ribbons)) (eq_of_heq e2)

/-- A ribbon of a piece keeps its colour. -/
theorem colour_side (i : S.Index) (r : Fin (S.net i).graph.ribbons) :
    F.network.colouring.ribbon (F.sideRibbon i r) = (S.net i).colouring.ribbon r := by
  refine (F.gluing.network_colour _).trans ((F.gluing.colour_leg (Sum.inl i) _).trans ?_)
  conv_rhs => rw [← sideLeg_spec (S.slotRibbon i) r]
  show Sum.elim _ _ (sideLeg (S.slotRibbon i) r) = _
  generalize sideLeg (S.slotRibbon i) r = x
  cases x <;> rfl

/-- The ribbons of a bubble carry `A`. -/
theorem colour_bubble (l : S.Seam) (x : (F.bubble l).Inner ⊕ Fin 2) :
    F.network.colouring.ribbon (F.bubbleRibbon l x) = A := by
  refine (F.gluing.network_colour _).trans ((F.gluing.colour_leg (Sum.inr l) x).trans ?_)
  rcases x with r | j
  exacts [F.bubble_colour l r, rfl]

/-- A ribbon of a piece at a coupon of it. -/
theorem getElem?_legs_side {i : S.Index} {c : Fin (S.net i).graph.coupons} {top : Bool} {m : ℕ}
    {r : Fin (S.net i).graph.ribbons} (h : ((S.net i).graph.legs c top)[m]? = some (r, !top)) :
    (F.network.graph.legs (F.sideCoupon i c) top)[m]? = some (F.sideRibbon i r, !top) := by
  rw [legs_side, List.getElem?_map, h]
  rfl

/-- The ends of the ribbons at the coupons of the pieces. -/
theorem upward_side {i : S.Index} {c : Fin (S.net i).graph.coupons} {top e : Bool}
    {r : Fin (S.net i).graph.ribbons} (h : (r, e) ∈ (S.net i).graph.legs c top) : e = !top :=
  (S.isPlacedPiece i).upward c top _ h

/-- A ribbon of the whole at a coupon of a piece. -/
theorem exists_of_getElem?_side {i : S.Index} {c : Fin (S.net i).graph.coupons} {top : Bool}
    {m : ℕ} {z : Fin F.network.graph.ribbons × Bool}
    (h : (F.network.graph.legs (F.sideCoupon i c) top)[m]? = some z) :
    ∃ r, ((S.net i).graph.legs c top)[m]? = some (r, !top) ∧ z = (F.sideRibbon i r, !top) := by
  rw [legs_side, List.getElem?_map] at h
  obtain ⟨⟨r, e⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨r, upward_side (List.mem_of_getElem? hb) ▸ hb, rfl⟩

/-- **A coupon of the whole has its shape or waits.** -/
theorem shape (K : Fin F.network.graph.coupons) :
    F.network.HasShape K ∨ IsPendingCoupon F.network K := by
  rcases F.coupon_cases K with ⟨i, c, rfl⟩ | ⟨l, c, rfl⟩
  · obtain ⟨bot, top, ⟨hb, ht⟩, eb, et, em⟩ := (S.isFRS i).1.1 c
    have hl : F.network.LegsAre (F.sideCoupon i c) (bot.map (F.sideRibbon i))
        (top.map (F.sideRibbon i)) := by
      constructor <;> [rw [legs_side, hb]; rw [legs_side, ht]] <;>
        simp [List.map_map, Function.comp_def]
    have hbc : (bot.map (F.sideRibbon i)).map F.network.colouring.ribbon =
        ((S.net i).kind c).bottom := by
      simp [List.map_map, Function.comp_def, colour_side, ← eb]
    have htc : (top.map (F.sideRibbon i)).map F.network.colouring.ribbon =
        ((S.net i).kind c).top := by
      simp [List.map_map, Function.comp_def, colour_side, ← et]
    have hmc : Arrow.mk (F.network.colouring.coupon (F.sideCoupon i c)) =
        ((S.net i).kind c).morphism :=
      (F.gluing.network_coupon (Sum.inl i) c).trans em
    rcases S.shape_sideKind i c with ⟨h1, h2, h3⟩ | ⟨hk, h⟩
    · refine Or.inl ⟨_, _, hl, ?_, ?_, ?_⟩ <;> rw [kind_side]
      exacts [hbc.trans h1, htc.trans h2, hmc.trans h3]
    · refine Or.inr ⟨(F.kind_side i c).trans hk, _, _, hl, ?_⟩
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      exacts [Or.inl ⟨hbc.trans h1, htc.trans h2, hmc.trans h3⟩,
        Or.inr ⟨hbc.trans h1, htc.trans h2, hmc.trans h3⟩]
  · refine Or.inl ⟨((F.bubble l).legs c false).map (F.bubbleRibbon l),
      ((F.bubble l).legs c true).map (F.bubbleRibbon l), ?_, ?_⟩
    · constructor <;> rw [legs_bubble] <;> simp [List.map_map, Function.comp_def]
    have hm := F.gluing.network_coupon (Sum.inr l) c
    simp only [List.map_map, Function.comp_def, colour_bubble, List.map_const', kind_bubble]
    rcases F.bubble_shape l c with ⟨hk, h1, h2, h3⟩ | ⟨hk, h1, h2, h3⟩ <;>
      refine ⟨?_, ?_, hm.trans (h3.trans (by rw [hk]; rfl))⟩ <;>
      simp [hk, h1, h2, CouponKind.bottom, CouponKind.top, List.replicate]

/-- **Every insertion has one field.** -/
theorem field (b' : Y.Bdry) : ∃! K, F.network.kind K = .boundaryField b' := by
  obtain ⟨i, b, h, rfl⟩ := S.exists_insertion b'
  obtain ⟨c, hc, hu⟩ := (S.isFRS i).1.2.2.2.1 b
  refine ⟨F.sideCoupon i c, by simp [kind_side, SeamPieces.sideKind, hc, h], fun K hK => ?_⟩
  rcases F.coupon_cases K with ⟨j, d, rfl⟩ | ⟨l, d, rfl⟩
  · rw [kind_side] at hK
    obtain ⟨p, hp⟩ := S.exists_isOver (S.isBoundaryCoupon_of_sideKind (Or.inr ⟨_, hK⟩))
    rcases hp with ⟨y, hy, -⟩ | ⟨b₀, hb₀, -⟩
    · by_cases h₀ : y.1 ∈ S.union.kept j <;> simp [SeamPieces.sideKind, hy, h₀] at hK
    · by_cases h₀ : (S.sheet j).bdryPt b₀ ∈ S.union.kept j
      · simp [SeamPieces.sideKind, hb₀, h₀] at hK
        have e := congrArg Y.bdryPt hK
        rw [S.bdryPt_insertion, S.bdryPt_insertion] at e
        obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (S.union.eq_of_map_eq
          (p := ⟨j, (S.sheet j).bdryPt b₀⟩) (q := ⟨i, (S.sheet i).bdryPt b⟩) e
          ((S.union.mem_kept_iff _ _).1 h₀).2)
        obtain rfl := (S.sheet j).bdryPt_injective (eq_of_heq e')
        rw [hu d hb₀]
      · simp [SeamPieces.sideKind, hb₀, h₀] at hK
  · rw [kind_bubble] at hK
    rcases F.bubble_shape l d with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk] at hK

/-- **The legs of the fields.** -/
theorem isBoundaryLeg_side {i : S.Index} {b : (S.sheet i).Bdry}
    {r : Fin (S.net i).graph.ribbons} (hb : (S.net i).IsBoundaryLeg b r)
    (h : (S.sheet i).bdryPt b ∈ S.union.kept i) :
    F.network.IsBoundaryLeg (S.insertion i b h) (F.sideRibbon i r) := by
  obtain ⟨c, hc, hr⟩ := hb
  exact ⟨F.sideCoupon i c, by simp [kind_side, SeamPieces.sideKind, hc, h],
    F.getElem?_legs_side hr⟩

/-- Every leg of a field is one of a kept insertion of a piece. -/
theorem exists_of_isBoundaryLeg {b' : Y.Bdry} {R : Fin F.network.graph.ribbons}
    (h : F.network.IsBoundaryLeg b' R) :
    ∃ i b r hk, (S.net i).IsBoundaryLeg b r ∧ R = F.sideRibbon i r ∧ S.insertion i b hk = b' := by
  obtain ⟨K, hK, hR⟩ := h
  obtain ⟨i, b, hk, rfl⟩ := S.exists_insertion b'
  obtain ⟨c, hc, -⟩ := (S.isFRS i).1.2.2.2.1 b
  obtain rfl := (F.field (S.insertion i b hk)).unique hK
    (y₂ := F.sideCoupon i c) (by simp [kind_side, SeamPieces.sideKind, hc, hk])
  obtain ⟨r, hr, he⟩ := F.exists_of_getElem?_side hR
  exact ⟨i, b, r, hk, ⟨c, hc, hr⟩, (Prod.mk.inj he).1, rfl⟩

/-- The module ribbons into the kept coupons. -/
theorem endsAsModule_side {i : S.Index} {c : Fin (S.net i).graph.coupons}
    {r : Fin (S.net i).graph.ribbons} {p : (S.sheet i).carrier} (hp : S.IsOver i c p)
    (hk : p ∈ S.union.kept i) (hr : ((S.net i).graph.legs c false)[0]? = some (r, true)) :
    F.network.EndsAsModule (F.sideRibbon i r) := by
  exact ⟨F.sideCoupon i c, by simpa [kind_side] using (S.kept_coupon_iff hp).2 hk,
    F.getElem?_legs_side hr⟩

/-- Every module ribbon is one of a piece into a kept coupon. -/
theorem exists_of_endsAsModule {R : Fin F.network.graph.ribbons}
    (h : F.network.EndsAsModule R) :
    ∃ i c r p, S.IsOver i c p ∧ p ∈ S.union.kept i ∧ (S.net i).EndsAsModule r ∧
      ((S.net i).graph.legs c false)[0]? = some (r, true) ∧ R = F.sideRibbon i r := by
  obtain ⟨K, hK, hR⟩ := h
  rcases F.coupon_cases K with ⟨i, c, rfl⟩ | ⟨l, c, rfl⟩
  · simp only [kind_side] at hK
    have hcb := S.isBoundaryCoupon_of_sideKind hK
    obtain ⟨p, hp⟩ := S.exists_isOver hcb
    obtain ⟨r, hr, he⟩ := F.exists_of_getElem?_side hR
    exact ⟨i, c, r, p, hp, (S.kept_coupon_iff hp).1 hK, ⟨c, hcb, hr⟩, hr, (Prod.mk.inj he).1⟩
  · simp only [kind_bubble] at hK
    rcases F.bubble_shape l c with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk] at hK

/-- An edge of a piece still ends its ribbons. -/
theorem endsAtEdge_side {i : S.Index} {r : Fin (S.net i).graph.ribbons}
    (h : (S.net i).EndsAtEdge r) : F.network.EndsAtEdge (F.sideRibbon i r) := by
  obtain ⟨c, hc, hr⟩ := h
  exact ⟨F.sideCoupon i c, (F.kind_side i c).trans (S.sideKind_edge hc), by
    rw [legs_side]; exact List.mem_map.2 ⟨_, hr, rfl⟩⟩

/-- A coupon over a common circle waits, and what runs into it ends waiting. -/
theorem endsPending_side {i : S.Index} {c : Fin (S.net i).graph.coupons}
    {p : (S.sheet i).carrier} (hp : S.IsOver i c p) (hk : p ∉ S.union.kept i)
    {r : Fin (S.net i).graph.ribbons} (hr : (r, true) ∈ (S.net i).graph.legs c false) :
    EndsPending F.network (F.sideRibbon i r) := by
  refine ⟨F.sideCoupon i c, (F.shape _).resolve_left ?_, by
    rw [legs_side]; exact List.mem_map.2 ⟨_, hr, rfl⟩⟩
  intro hs
  obtain ⟨bot, top, ⟨hb, -⟩, eb, -, -⟩ := hs
  rw [kind_side, S.sideKind_of_notMem hp hk] at eb
  have hnil : bot = [] := by simpa [CouponKind.bottom] using eb
  rw [legs_side, hnil] at hb
  simp at hb
  rw [hb] at hr
  simp at hr

/-- A segment ends waiting. -/
theorem endsPending_seg (p : S.Seam × Bool) : EndsPending F.network (F.segRibbon p) := by
  obtain ⟨l, s⟩ := p
  obtain ⟨c, hc, hr⟩ := S.isBoundaryLeg_leg l s
  rw [← F.sideRibbon_leg]
  exact F.endsPending_side (Or.inr ⟨_, hc, rfl⟩) (S.port_notMem_kept l s)
    (List.mem_of_getElem? hr)

/-- **Ribbons end where they should or wait.** -/
theorem target (K : Fin F.network.graph.coupons) (m : ℕ) (R : Fin F.network.graph.ribbons)
    (hR : (F.network.graph.legs K true)[m]? = some (R, false)) :
    F.network.HasTarget K m R ∨
      IsEdgeBound (F.network.kind K) m ∧ EndsPending F.network R := by
  have hvert : ∀ n, IsEdgeBound (CouponKind.vertex : CouponKind Y) n := fun n =>
    ⟨fun b => by simp, fun ⟨y, hy⟩ => by simp at hy⟩
  rcases F.coupon_cases K with ⟨i, c, rfl⟩ | ⟨l, c, rfl⟩
  · obtain ⟨r, hr, he⟩ := F.exists_of_getElem?_side hR
    obtain rfl := (Prod.mk.inj he).1
    have ht := (S.isFRS i).1.2.2.2.2.1 c m r hr
    have hmem := List.mem_of_getElem? hr
    simp only [Network.HasTarget, kind_side] at ht ⊢
    match hk : (S.net i).kind c with
    | .pair b => exact isEmptyElim b
    | .bulkField b => exact isEmptyElim b
    | .vertex =>
      simp only [hk, SeamPieces.sideKind] at ht ⊢
      exact Or.inl (F.endsAtEdge_side ht)
    | .edge =>
      simp only [hk, SeamPieces.sideKind] at ht ⊢
      exact Or.inl (F.endsAtEdge_side ht)
    | .boundaryVertex y =>
      have hp : S.IsOver i c y.1 := Or.inl ⟨y, hk, rfl⟩
      rw [hk] at ht
      by_cases h : y.1 ∈ S.union.kept i
      · simp only [SeamPieces.sideKind, hk, dif_pos h]
        rcases m with _ | _ | m <;> simp only at ht ⊢
        · exact Or.inl (F.endsAtEdge_side ht)
        · obtain ⟨c₁, p₁, hp₁, hiff, h₁⟩ := S.exists_module_target hmem ht hp
          exact Or.inl (F.endsAsModule_side hp₁ (hiff.2 h) h₁)
        · exact Or.inl (F.endsAtEdge_side ht)
      · simp only [SeamPieces.sideKind, hk, dif_neg h]
        rcases m with _ | _ | m <;> simp only at ht ⊢
        · exact Or.inl (F.endsAtEdge_side ht)
        · obtain ⟨c₁, p₁, hp₁, hiff, h₁⟩ := S.exists_module_target hmem ht hp
          exact Or.inr ⟨hvert _,
            F.endsPending_side hp₁ (mt hiff.1 h) (List.mem_of_getElem? h₁)⟩
        · exact Or.inl (F.endsAtEdge_side ht)
    | .boundaryField b =>
      have hp : S.IsOver i c ((S.sheet i).bdryPt b) := Or.inr ⟨b, hk, rfl⟩
      rw [hk] at ht
      simp only at ht
      obtain ⟨c₁, p₁, hp₁, hiff, h₁⟩ := S.exists_module_target hmem ht hp
      by_cases h : (S.sheet i).bdryPt b ∈ S.union.kept i
      · simp only [SeamPieces.sideKind, hk, dif_pos h]
        exact Or.inl (F.endsAsModule_side hp₁ (hiff.2 h) h₁)
      · simp only [SeamPieces.sideKind, hk, dif_neg h]
        exact Or.inr ⟨hvert _, F.endsPending_side hp₁ (mt hiff.1 h) (List.mem_of_getElem? h₁)⟩
  · rw [legs_bubble, List.getElem?_map] at hR
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 hR
    obtain rfl := (Prod.mk.inj he).1
    simp only [Network.HasTarget, kind_bubble]
    rcases F.bubble_shape l c with ⟨hk, -, -, -⟩ | ⟨hk, -, h2, -⟩
    · rw [hk]
      rcases x with r | j
      · obtain ⟨-, c₂, hc₂, hr₂⟩ := F.bubble_inner l r
        refine Or.inl ⟨F.bubbleCoupon l c₂, (F.kind_bubble l c₂).trans hc₂, ?_⟩
        rw [legs_bubble]
        exact List.mem_map.2 ⟨_, hr₂, rfl⟩
      · exact Or.inr ⟨hvert _, F.endsPending_seg _⟩
    · simp [h2] at hx

/-- **The free ends.** -/
theorem free (R : Fin F.network.graph.ribbons) (e : Bool) :
    F.network.graph.IsFree (R, e) ↔ e = false ∧ ∃ b', F.network.IsBoundaryLeg b' R := by
  constructor
  · rintro ⟨-, hf⟩
    obtain ⟨⟨i | l, r⟩ | ⟨l, s⟩, rfl⟩ := F.gluing.ribbonEquiv.surjective R
    · obtain ⟨r, hr⟩ := r
      have hfree : (S.net i).graph.IsFree (r, e) := ⟨(S.net i).annular_eq r, fun c top h => by
        obtain rfl := upward_side h
        refine hf (F.sideCoupon i c) top ?_
        rw [legs_side]
        exact List.mem_map.2 ⟨_, h, Prod.ext (F.sideRibbon_inner hr) rfl⟩⟩
      obtain ⟨rfl, hb⟩ := ((S.isFRS i).1.2.2.2.2.2 r e).1 hfree
      obtain ⟨b, hb⟩ := hb.resolve_left fun ⟨p, _⟩ => isEmptyElim p
      exact ⟨rfl, _, F.sideRibbon_inner hr ▸ F.isBoundaryLeg_side hb (S.mem_kept_of_leg hr hb)⟩
    · obtain ⟨⟨c, hc⟩, c', -, hc'⟩ := F.bubble_inner l r
      cases e
      · refine absurd ?_ (hf (F.bubbleCoupon l c) true)
        rw [legs_bubble]
        exact List.mem_map.2 ⟨_, hc, rfl⟩
      · refine absurd ?_ (hf (F.bubbleCoupon l c') false)
        rw [legs_bubble]
        exact List.mem_map.2 ⟨_, hc', rfl⟩
    · cases e
      · obtain ⟨c, hc⟩ := (F.bubble l).slot_leg (sideSlot s)
        refine absurd ?_ (hf (F.bubbleCoupon l c) true)
        rw [legs_bubble]
        refine List.mem_map.2 ⟨_, hc, Prod.ext (congrArg F.gluing.ribbonEquiv ?_) rfl⟩
        exact congrArg Sum.inr (Prod.ext rfl
          (sideSlot_injective (exists_sideSlot (sideSlot s)).choose_spec))
      · obtain ⟨c, -, hc⟩ := S.isBoundaryLeg_leg l s
        refine absurd ?_ (hf (F.sideCoupon _ c) false)
        rw [legs_side]
        exact List.mem_map.2 ⟨_, List.mem_of_getElem? hc, Prod.ext (F.sideRibbon_leg l s) rfl⟩
  · rintro ⟨rfl, b', hb'⟩
    obtain ⟨i, b, r, hk, hb, rfl, -⟩ := F.exists_of_isBoundaryLeg hb'
    have hfree := ((S.isFRS i).1.2.2.2.2.2 r false).2 ⟨rfl, Or.inr ⟨b, hb⟩⟩
    refine ⟨rfl, fun K top h => ?_⟩
    rcases F.coupon_cases K with ⟨j, c, rfl⟩ | ⟨l, c, rfl⟩
    · rw [legs_side] at h
      obtain ⟨⟨r', e'⟩, hr', he⟩ := List.mem_map.1 h
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 (F.sideRibbon_injective (Prod.mk.inj he).1)
      obtain rfl := eq_of_heq e2
      obtain rfl : e' = false := (upward_side hr').trans (Prod.mk.inj he).2
      exact hfree.2 c top hr'
    · rw [legs_bubble] at h
      obtain ⟨x, -, he⟩ := List.mem_map.1 h
      rw [F.sideRibbon_inner (S.notMem_range_of_leg hb hk)] at he
      have e1 := F.gluing.ribbonEquiv.injective (Prod.mk.inj he).1
      rcases x with x | x
      · exact absurd (Sigma.mk.inj_iff.1 (Sum.inl.inj e1)).1 Sum.inr_ne_inl
      · exact absurd e1 Sum.inr_ne_inl

end SeamFill

end FieldTheoryResults.RTDefect

end
