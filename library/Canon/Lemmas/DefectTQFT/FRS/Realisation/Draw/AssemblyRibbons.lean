/-
The ribbons and coupons of the contents of discs joined along segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.AssemblyPoints

/-!
# The ribbons of joined contents

The inner ribbons and coupons of the parts keep their roles in the joined network; a segment
inside carries `A`, and one on the boundary is a module ribbon, run through forwards.

## Main results

* `DefectTQFT.FRS.Assembly.isPlanarNearBoundary`: the joined network is planar outside the zones.
* `DefectTQFT.FRS.Assembly.endsAsModule_cases`, `DefectTQFT.FRS.Assembly.boundaryLeg_cases`: its
  module ribbons and the ribbons of its boundary fields.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}
  {n : X.carrier → ℕ} {θ : ∀ q, Fin (n q) → ℝ → ℝ} {t : X.Bulk → ℝ → ℝ} {ε : ℝ}
  {K₁ : Network X}

omit [RightRigidCategory C] in
theorem CouponKind.isBoundary_iff {κ : CouponKind X} :
    κ.IsBoundary ↔ (∃ y, κ = .boundaryVertex y) ∨ ∃ b, κ = .boundaryField b := by
  cases κ <;> simp [CouponKind.IsBoundary]

namespace Assembly

variable (S : Assembly P G V E disc n θ t ε K₁)
include S

/-- The joined network's ribbon of an inner ribbon of a part. -/
def innerRibbon (i : ↥(V ∪ E)) (r : (S.content i).part.Inner) : Fin S.network.graph.ribbons :=
  S.gluing.ribbonEquiv (.inl ⟨i, r⟩)

/-- The joined network's ribbon of a segment. -/
def segRibbon (σ : Fin S.count) : Fin S.network.graph.ribbons :=
  S.gluing.ribbonEquiv (.inr σ)

/-- The joined network's coupon of a coupon of a part. -/
def partCoupon (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) : Fin S.network.graph.coupons :=
  S.gluing.couponEquiv ⟨i, c⟩

/-- The ribbon at a leg of a part. -/
def legRibbon (i : ↥(V ∪ E)) :
    (S.content i).part.Inner ⊕ Fin (n i.1) → Fin S.network.graph.ribbons :=
  Sum.elim (S.innerRibbon i) fun j => S.segRibbon (S.segEquiv ⟨i, j⟩).1

theorem ribbon_cases (r : Fin S.network.graph.ribbons) :
    (∃ i r₀, r = S.innerRibbon i r₀) ∨ ∃ σ, r = S.segRibbon σ := by
  obtain ⟨⟨i, r₀⟩ | σ, h⟩ := S.gluing.ribbonEquiv.surjective r
  · exact Or.inl ⟨i, r₀, h.symm⟩
  · exact Or.inr ⟨σ, h.symm⟩

theorem coupon_cases (c : Fin S.network.graph.coupons) : ∃ i c₀, c = S.partCoupon i c₀ := by
  obtain ⟨⟨i, c₀⟩, h⟩ := S.gluing.couponEquiv.surjective c
  exact ⟨i, c₀, h.symm⟩

theorem legs_partCoupon (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) (top : Bool) :
    S.network.graph.legs (S.partCoupon i c) top =
      ((S.content i).part.legs c top).map fun l => (S.legRibbon i l, !top) := by
  refine (S.gluing.graph_legs i c top).trans (List.map_congr_left fun l _ => ?_)
  cases l <;> rfl

theorem kind_partCoupon (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) :
    S.network.kind (S.partCoupon i c) = (S.content i).part.kind c :=
  S.gluing.network_kind i c

theorem plaque_partCoupon (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) :
    S.network.plaque (S.partCoupon i c) = (S.content i).part.plaque c :=
  S.gluing.network_plaque i c

theorem morph_partCoupon (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) :
    Arrow.mk (S.network.colouring.coupon (S.partCoupon i c)) = (S.content i).part.morph c :=
  S.gluing.network_coupon i c

theorem strand_innerRibbon (i : ↥(V ∪ E)) (r : (S.content i).part.Inner) (s : ℝ) :
    S.network.strand (S.innerRibbon i r) s = ((S.content i).part.core r s, 0) :=
  S.gluing.network_strand _ s

theorem strand_segRibbon (σ : Fin S.count) (s : ℝ) :
    S.network.strand (S.segRibbon σ) s = (P.push (S.γ σ s), 0) :=
  S.gluing.network_strand _ s

theorem strand_snd (r : Fin S.network.graph.ribbons) (s : ℝ) : (S.network.strand r s).2 = 0 :=
  rfl

theorem colour_legRibbon (i : ↥(V ∪ E)) (l : (S.content i).part.Inner ⊕ Fin (n i.1)) :
    S.network.colouring.ribbon (S.legRibbon i l) =
      Sum.elim (S.content i).part.colour (S.content i).col l := by
  refine Eq.trans ?_ (S.gluing.colour_leg i l)
  refine Eq.trans ?_ (S.gluing.network_colour _)
  cases l <;> rfl

theorem colour_innerRibbon (i : ↥(V ∪ E)) (r : (S.content i).part.Inner) :
    S.network.colouring.ribbon (S.innerRibbon i r) = (S.content i).part.colour r :=
  S.colour_legRibbon i (.inl r)

theorem colour_segRibbon (σ : Fin S.count) : S.network.colouring.ribbon (S.segRibbon σ) =
    (S.content (S.slot (σ, false)).1).col (S.slot (σ, false)).2 :=
  S.gluing.network_colour _

/-- The slot at an end of a segment gives back that segment. -/
theorem segEquiv_slot (σ : Fin S.count) (e : Bool) : S.segEquiv (S.slot (σ, e)) = (σ, e) :=
  (Equiv.ofBijective S.slot S.cuts.bijective).symm_apply_apply (σ, e)

/-- The coupons are vertices, edges, boundary vertices or boundary fields, in their shapes. -/
theorem partCoupon_shape (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) :
    ((S.content i).part.IsFanOrEdge c → S.network.IsFanOrEdge (S.partCoupon i c)) ∧
    ((S.content i).part.IsBoundaryFan c → S.network.IsBoundaryFan (S.partCoupon i c)) ∧
    ((S.content i).part.IsField c → S.network.IsBoundaryFieldCoupon (S.partCoupon i c)) := by
  have hlegs : ∀ bot top, (S.content i).part.legs c false = bot →
      (S.content i).part.legs c true = top →
      S.network.LegsAre (S.partCoupon i c) (bot.map (S.legRibbon i)) (top.map (S.legRibbon i)) := by
    rintro bot top rfl rfl
    exact ⟨by simp [S.legs_partCoupon, List.map_map, Function.comp_def],
      by simp [S.legs_partCoupon, List.map_map, Function.comp_def]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨m, -, hbot, htop, hm⟩ | ⟨a, b, -, hbot, htop, hm⟩)
    · exact Or.inl ⟨m, ((S.content i).part.legs c true).map (S.legRibbon i),
        by rw [List.length_map]; exact htop, by simpa using hlegs _ _ hbot rfl,
        (S.morph_partCoupon i c).trans hm⟩
    · exact Or.inr ⟨_, _, by simpa using hlegs _ _ hbot htop, (S.morph_partCoupon i c).trans hm⟩
  · rintro ⟨y, hk, m, m', top, hbot, htop, hm, hm', hA, hmor⟩
    refine ⟨y, (S.kind_partCoupon i c).trans hk, S.legRibbon i m, S.legRibbon i m',
      top.map (S.legRibbon i), by simpa using hlegs _ _ hbot htop,
      (S.colour_legRibbon i m).trans hm, (S.colour_legRibbon i m').trans hm', fun r hr => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact (S.colour_legRibbon i l).trans (hA l hl)
    · rw [List.length_map]
      exact (S.morph_partCoupon i c).trans hmor
  · rintro ⟨b, hk, m, u, m', hbot, htop, hcb, hct, hmor⟩
    refine ⟨b, (S.kind_partCoupon i c).trans hk, _, _, hlegs _ _ hbot htop, ?_, ?_, ?_⟩
    · rw [S.kind_partCoupon, hk]
      simpa [S.colour_legRibbon] using hcb
    · rw [S.kind_partCoupon, hk]
      simpa [S.colour_legRibbon] using hct
    · rw [S.kind_partCoupon, hk]
      exact (S.morph_partCoupon i c).trans hmor

theorem getElem?_legs (i : ↥(V ∪ E)) (c : (S.content i).part.Coupon) (m : ℕ) :
    (S.network.graph.legs (S.partCoupon i c) false)[m]? =
      ((S.content i).part.legs c false)[m]?.map fun l => (S.legRibbon i l, true) := by
  rw [S.legs_partCoupon, List.getElem?_map]
  rfl

/-- A module ribbon of a part ends as a module ribbon. -/
theorem endsAsModule_innerRibbon {i : ↥(V ∪ E)} {r : (S.content i).part.Inner}
    (h : (S.content i).part.IsModuleRibbon P r) :
    S.network.EndsAsModule (S.innerRibbon i r) := by
  obtain ⟨⟨c, hc, hget⟩, -⟩ := h
  refine ⟨S.partCoupon i c, ?_, ?_⟩
  · rw [S.kind_partCoupon]
    exact CouponKind.isBoundary_iff.1 hc
  · rw [S.getElem?_legs, hget]
    rfl

/-- A ribbon of a boundary field of a part is one of the network. -/
theorem isBoundaryLeg_innerRibbon {i : ↥(V ∪ E)} {r : (S.content i).part.Inner} {b : X.Bdry}
    (h : (S.content i).part.IsLegRibbon P b r) :
    S.network.IsBoundaryLeg b (S.innerRibbon i r) := by
  obtain ⟨⟨c, hc, hget⟩, -⟩ := h
  refine ⟨S.partCoupon i c, (S.kind_partCoupon i c).trans hc, ?_⟩
  rw [S.getElem?_legs, hget]
  rfl

/-- A segment is inside or on the boundary. -/
theorem seg_boundary {σ : Fin S.count} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : S.γ σ 0 ∉ (𝓡∂ 2).interior X.carrier) : S.γ σ s ∈ (𝓡∂ 2).boundary X.carrier := by
  rw [← ModelWithCorners.compl_interior]
  exact fun hi => h ((S.division.segment_interior_iff S.cuts σ hs).1 hi)

theorem seg_not_interior {σ : Fin S.count} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : S.γ σ s ∈ (𝓡∂ 2).boundary X.carrier) : S.γ σ 0 ∉ (𝓡∂ 2).interior X.carrier := fun hi => by
  rw [← ModelWithCorners.compl_interior] at h
  exact h ((S.division.segment_interior_iff S.cuts σ hs).2 hi)

/-- A segment inside carries `A`. -/
theorem colour_seg_interior {σ : Fin S.count} (h : S.γ σ 0 ∈ (𝓡∂ 2).interior X.carrier) :
    S.network.colouring.ribbon (S.segRibbon σ) = A := by
  rw [S.colour_segRibbon]
  refine ((S.content _).out_interior _ ?_).1
  rw [← S.cuts.point σ false]
  exact (S.division.segment_interior_iff S.cuts σ (level_mem_Icc false)).2 h

/-- A segment on the boundary has the colour of the boundary along it. -/
theorem colour_seg_boundary {σ : Fin S.count} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)) (hy : S.γ σ s = y.1) :
    S.network.colouring.ribbon (S.segRibbon σ) = (X.segmentLabel y).X := by
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, S.γ σ u ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
    fun u hu => ⟨S.seg_boundary hu (S.seg_not_interior hs (hy ▸ y.2.1)),
      fun h => (S.cuts.mem_sdiff σ hu).2 (Or.inl (S.division.marks (Or.inr h)))⟩
  let g : Icc (0 : ℝ) 1 → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) :=
    fun u => ⟨S.γ σ u, hb _ u.2⟩
  have hg : Continuous g := (S.cuts.smooth σ).continuousOn.domRestrict.subtype_mk _
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [S.colour_segRibbon]
  refine (((S.content _).out_boundary _ ?_).1 (g ⟨0, h0⟩) (S.cuts.point σ false)).trans ?_
  · rw [← S.cuts.point σ false]
    exact (hb _ (level_mem_Icc false)).1
  · rw [show y = g ⟨s, hs⟩ from Subtype.ext hy.symm]
    exact congrArg Mod.X
      ((X.isLocallyConstant_segmentLabel.comp_continuous hg).apply_eq_of_isPreconnected
        isPreconnected_univ (mem_univ _) (mem_univ _))

/-- A segment on the boundary ends as a module ribbon. -/
theorem endsAsModule_segRibbon {σ : Fin S.count} (h : S.γ σ 0 ∉ (𝓡∂ 2).interior X.carrier) :
    S.network.EndsAsModule (S.segRibbon σ) := by
  set i := (S.slot (σ, true)).1
  set j := (S.slot (σ, true)).2
  obtain ⟨c, hc, hget⟩ := (S.content i).module_slot j
    (S.cuts.point σ true ▸ S.seg_boundary (level_mem_Icc true) h) (S.out_slot σ true)
  refine ⟨S.partCoupon i c, ?_, ?_⟩
  · rw [S.kind_partCoupon]
    exact CouponKind.isBoundary_iff.1 hc
  · rw [S.getElem?_legs, hget]
    show some (S.segRibbon (S.segEquiv ⟨i, j⟩).1, true) = _
    rw [show (⟨i, j⟩ : Σ i : ↥(V ∪ E), Fin (n i.1)) = S.slot (σ, true) from rfl, S.segEquiv_slot]

/-- The module ribbons are those of the parts and the segments on the boundary. -/
theorem endsAsModule_cases {r : Fin S.network.graph.ribbons} (h : S.network.EndsAsModule r) :
    (∃ i r₀, r = S.innerRibbon i r₀ ∧ (S.content i).part.IsModuleRibbon P r₀) ∨
      ∃ σ, r = S.segRibbon σ ∧ S.γ σ 0 ∉ (𝓡∂ 2).interior X.carrier := by
  obtain ⟨c, hc, hget⟩ := h
  obtain ⟨i, c, rfl⟩ := S.coupon_cases c
  rw [S.kind_partCoupon, ← CouponKind.isBoundary_iff] at hc
  rw [S.getElem?_legs] at hget
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.1 hget
  have hm := (S.content i).module_bottom c l hc hl
  obtain ⟨rfl, -⟩ := Prod.mk.inj he
  rcases l with r₀ | j
  · exact Or.inl ⟨i, r₀, rfl, hm⟩
  · refine Or.inr ⟨(S.segEquiv ⟨i, j⟩).1, rfl, S.seg_not_interior
      (level_mem_Icc (S.segEquiv ⟨i, j⟩).2) ?_⟩
    rw [S.cuts.point, Prod.mk.eta, S.slot_segEquiv]
    exact hm

/-- The ribbons of boundary fields are those of the parts. -/
theorem boundaryLeg_cases {b : X.Bdry} {r : Fin S.network.graph.ribbons}
    (h : S.network.IsBoundaryLeg b r) :
    ∃ i r₀, r = S.innerRibbon i r₀ ∧ (S.content i).part.IsLegRibbon P b r₀ := by
  obtain ⟨c, hc, hget⟩ := h
  obtain ⟨i, c, rfl⟩ := S.coupon_cases c
  rw [S.kind_partCoupon] at hc
  rw [S.getElem?_legs] at hget
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.1 hget
  obtain ⟨r₀, rfl, hr⟩ := (S.content i).leg_bottom c b l hc hl
  exact ⟨i, r₀, (Prod.mk.inj he).1.symm, hr⟩

/-- The coupons are those of vertices and edges of the net. -/
theorem kind_ne (c : Fin S.network.graph.coupons) (b : X.Bulk) :
    S.network.kind c ≠ .pair b ∧ S.network.kind c ≠ .bulkField b := by
  obtain ⟨i, c, rfl⟩ := S.coupon_cases c
  rw [S.kind_partCoupon]
  rcases ((S.content i).coupon c).2 with ⟨⟨m, h, -⟩ | ⟨a, a', h, -⟩, -⟩ |
    ⟨⟨y, h, -⟩ | ⟨b', h, -⟩, -⟩ <;> simp [h]

theorem framing_eq (r : Fin S.network.graph.ribbons) (s : ℝ) : S.network.framing r s = (0, 1) :=
  rfl

/-- **The joined network is planar outside the zones.** -/
theorem isPlanarNearBoundary :
    S.network.IsPlanarNearBoundary P (⋃ b, (P.zone b).openPart)ᶜ where
  coupon c q hq _ := by
    obtain ⟨i, c, rfl⟩ := S.coupon_cases c
    rw [S.plaque_partCoupon]
    obtain ⟨h1, h2, h3⟩ := S.partCoupon_shape i c
    rcases ((S.content i).coupon c).2 with ⟨h, hd⟩ | ⟨h, x₀, hx₀, hcr, hproj, hd⟩
    · exact Or.inl ⟨h1 h, hd⟩
    · refine Or.inr ⟨h.imp h2 h3, x₀, hx₀, hcr, fun y hy => ?_, hd⟩
      exact hproj y ((S.kind_partCoupon i c).symm.trans hy)
  slice r s _ _ := S.strand_snd r s
  framing r s _ _ := S.framing_eq r s
  inner r s hs _ hd := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · rw [S.strand_innerRibbon] at hd
      rcases (S.content i).inner r₀ with h | h | ⟨b, h⟩
      · exact (S.colour_innerRibbon i r₀).trans h.1
      · exact absurd (h.2 s hs).1 hd.ne'
      · exact absurd (h.2.2.2.2 s hs).1 hd.not_gt
    · rw [S.strand_segRibbon] at hd
      refine S.colour_seg_interior (by_contra fun hi => hd.ne' ?_)
      exact (P.push_boundary _ (S.seg_boundary hs hi)).1
  line r s hs _ hd := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · rw [S.strand_innerRibbon] at hd ⊢
      rcases (S.content i).inner r₀ with h | h | ⟨b, h⟩
      · exact absurd hd (h.2 s hs).ne'
      · exact ⟨S.endsAsModule_innerRibbon h,
          fun y hy => (S.colour_innerRibbon i r₀).trans ((h.2 s hs).2.1 y hy)⟩
      · exact absurd hd (h.2.2.2.2 s hs).1.ne
    · rw [S.strand_segRibbon] at hd ⊢
      have hb := P.depth_push_eq_one_iff.1 hd
      refine ⟨S.endsAsModule_segRibbon (S.seg_not_interior hs hb),
        fun y hy => S.colour_seg_boundary hs y ?_⟩
      rw [← (P.push_boundary _ hb).2]
      exact hy
  outer r s hs _ hd := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · rw [S.strand_innerRibbon] at hd ⊢
      rcases (S.content i).inner r₀ with h | h | ⟨b, h⟩
      · exact absurd (h.2 s hs) hd.not_gt
      · exact absurd (h.2 s hs).1 hd.ne
      · exact ⟨b, S.isBoundaryLeg_innerRibbon h, (h.2.2.2.2 s hs).2⟩
    · rw [S.strand_segRibbon] at hd
      exact absurd hd (not_lt.2 (P.one_le_depth_push _))

/-- Free ends lie in the enlarged fixed part. -/
theorem free_mem_inside (b : Fin S.network.graph.ribbons × Bool)
    (hb : S.network.graph.IsFree b) :
    (S.network.strand b.1 (level b.2)).1 ∈ P.inside ε := by
  obtain ⟨r, e⟩ := b
  simp only [RibbonGraphB.IsFree, S.network.annular_eq, true_and] at hb
  rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
  · rcases (S.content i).free r₀ e with ⟨c, hc⟩ | h
    · refine absurd (?_ : (S.innerRibbon i r₀, e) ∈ _) (hb (S.partCoupon i c) (!e))
      rw [S.legs_partCoupon]
      exact List.mem_map.2 ⟨_, hc, by simp [legRibbon]⟩
    · rw [S.strand_innerRibbon]
      exact h
  · obtain ⟨c, hc⟩ := (S.content (S.slot (σ, e)).1).part.slot_leg (S.slot (σ, e)).2
    refine absurd (?_ : (S.segRibbon σ, e) ∈ _)
      (hb (S.partCoupon _ c) ((S.content _).out (S.slot (σ, e)).2))
    rw [S.legs_partCoupon]
    refine List.mem_map.2 ⟨_, hc, ?_⟩
    rw [S.out_slot, Bool.not_not]
    show (S.segRibbon (S.segEquiv ⟨(S.slot (σ, e)).1, (S.slot (σ, e)).2⟩).1, e) = _
    rw [Sigma.eta, S.segEquiv_slot]

/-- The module ribbons run on the line of depth `1`. -/
theorem depth_module {r : Fin S.network.graph.ribbons} (h : S.network.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.depth (S.network.strand r s).1 = 1 := by
  rcases S.endsAsModule_cases h with ⟨i, r₀, rfl, hr⟩ | ⟨σ, rfl, hσ⟩
  · rw [S.strand_innerRibbon]
    exact (hr.2 s hs).1
  · rw [S.strand_segRibbon]
    exact (P.push_boundary _ (S.seg_boundary hs hσ)).1

/-- They are run through forwards. -/
theorem forward_module {r : Fin S.network.graph.ribbons} (h : S.network.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (v : TangentSpace (𝓡∂ 2) (S.network.strand r s).1)
    (hv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (S.network.strand r s).1 v) < 0) :
    IsPositivePair X.orientation (S.network.strand r s).1 v
      (curveVelocity (S.network.strand r) s).1 := by
  rcases S.endsAsModule_cases h with ⟨i, r₀, rfl, hr⟩ | ⟨σ, rfl, hσ⟩
  · have hfun : S.network.strand (S.innerRibbon i r₀) =
        fun u => ((S.content i).part.core r₀ u, (0 : ℝ)) := funext (S.strand_innerRibbon i r₀)
    revert v hv
    rw [hfun]
    intro v hv
    rw [curveVelocity_slice hs
      (((S.content i).part.core_smooth r₀ s hs).mdifferentiableWithinAt (by simp))]
    exact (hr.2 s hs).2.2 v hv
  · have hfun : S.network.strand (S.segRibbon σ) =
        fun u => ((P.push ∘ S.γ σ) u, (0 : ℝ)) := funext (S.strand_segRibbon σ)
    revert v hv
    rw [hfun]
    intro v hv
    rw [curveVelocity_slice hs
      (((P.contMDiff_push.comp_contMDiffOn (S.cuts.smooth σ)) s hs).mdifferentiableWithinAt
        (by simp))]
    obtain ⟨τ, hτ, hp, hout⟩ := Content.exists_direction S.star S.cuts σ
      fun u hu => S.seg_boundary hu hσ
    obtain rfl : τ = 1 := hτ.resolve_right fun e => by
      have := hout false
      rw [S.out_slot, e] at this
      simp only [outward, Bool.not_false, Bool.false_eq_true, if_false, if_true] at this
      linarith
    have key := fun v' hv' => hp s hs v' hv'
    simp only [one_smul] at key
    exact key v hv

end Assembly

end DefectTQFT.FRS

end
