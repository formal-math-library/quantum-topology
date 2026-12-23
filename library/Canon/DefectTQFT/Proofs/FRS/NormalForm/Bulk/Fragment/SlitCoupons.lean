/-
The coupons of a splice with the pushed fragments and the ribbons which leave them.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitEnds

/-!
# Coupons of a splice with the pushed fragments

The coupons are those of the fragments and those of the network outside the frames, its pairs
turned to vertices; their outgoing ribbons end at edges, at the field of their pair or as module
ribbons.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.existsUnique_fragment`: the shapes.
* `DefectTQFT.FRS.Network.IsSlitSplice.target`: where the outgoing ribbons end.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- An outgoing leg of a copy comes from one of the original. -/
theorem Network.IsCopy.exists_leg {N H : Network X} {c : Fin H.graph.coupons}
    {c₀ : Fin N.graph.coupons} (h : IsCopy H c N c₀) {r : Fin H.graph.ribbons} {e top : Bool}
    (hr : (r, e) ∈ H.graph.legs c top) :
    ∃ (r₀ : Fin N.graph.ribbons) (i : ℕ), (N.graph.legs c₀ top)[i]? = some (r₀, e) ∧
      H.colouring.ribbon r = N.colouring.ribbon r₀ ∧
      H.strand r (level e) = N.strand r₀ (level e) := by
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hr
  have hl := (h.legs top).length_eq
  obtain ⟨e1, e2, e3⟩ := (h.legs top).get hi (hl ▸ hi)
  simp only [List.get_eq_getElem] at e1 e2 e3
  rw [hie] at e1 e2 e3
  refine ⟨((N.graph.legs c₀ top)[i]'(hl ▸ hi)).1, i, ?_, e2, ?_⟩
  · rw [List.getElem?_eq_getElem (hl ▸ hi)]
    exact congrArg some (Prod.ext rfl e1.symm)
  · have := e3.1
    simp only [← e1] at this
    exact this

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem vertexMorphism_eq_fan :
    Arrow.mk (vertexMorphism A) = Arrow.mk (FrobeniusNetwork.fan A 2) := by
  show _ = Arrow.mk (MonObj.one ≫ ComonObj.comul ≫ A ◁ (ComonObj.comul ≫ A ◁ 𝟙 A))
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [vertexMorphism, pairMorphism, Category.assoc]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem pairMorphism_eq_fan :
    Arrow.mk (pairMorphism A) = Arrow.mk (FrobeniusNetwork.fan A 1) := by
  rw [FrobeniusNetwork.fan_one]
  rfl

namespace Network

variable {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {N : Network X}

/-- The colours of the outgoing ribbons of a vertex or a pair are `A`. -/
theorem colour_of_top {c : Fin N.graph.coupons} (hsh : N.HasShape c) {r : Fin N.graph.ribbons}
    {i : ℕ} (h : (N.graph.legs c true)[i]? = some (r, false)) :
    (N.kind c).top[i]? = some (N.colouring.ribbon r) := by
  obtain ⟨bot, top, ⟨-, ht⟩, -, htc, -⟩ := hsh
  rw [ht] at h
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans h)
  obtain rfl : x = r := congrArg Prod.fst hxe
  rw [← htc, List.getElem?_map, hx]
  rfl

end Network

namespace Network.IsSlitSplice

variable {h₀ : IsColumnData D F m κ} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N H : Network X} (hS : IsSlitSplice h₀ depth proj N H)

/-- Coupons of the model with the legs of their shapes. -/
theorem hasShape_slitModel (b : X.Bulk) {x : ExitCoupon} (hx : x = .pair ∨ x = .field) :
    (slitModel h₀).HasShape (slitCoupon h₀ b x) := by
  refine ⟨x.below.map (slitRibbon h₀ b), x.above.map (slitRibbon h₀ b), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact fragmentModel_legs isBend_slitBend h₀ b x false
  · rw [List.map_map]
    exact fragmentModel_legs isBend_slitBend h₀ b x true
  all_goals
    rw [show (slitModel h₀).kind (slitCoupon h₀ b x) = BulkFrame.fragmentKind b x from
      (fragmentModel_plaque isBend_slitBend h₀ b x).2]
  · rcases hx with rfl | rfl
    · rfl
    · simp only [ExitCoupon.below, List.map_cons, List.map_nil, BulkFrame.fragmentKind,
        CouponKind.bottom, (fragmentModel_strand isBend_slitBend h₀ b _).2.2]
      rfl
  · rcases hx with rfl | rfl <;>
      simp only [ExitCoupon.above, List.map_cons, List.map_nil, BulkFrame.fragmentKind,
        CouponKind.top, (fragmentModel_strand isBend_slitBend h₀ b _).2.2] <;> rfl
  · rw [fragmentModel_coupon]
    rcases hx with rfl | rfl <;> rfl

/-- Coupons with one plaque are one. -/
theorem copy_unique {d d' : Fin H.graph.coupons} {M : Network X} {c₀ : Fin M.graph.coupons}
    (h : IsCopy H d M c₀) (h' : IsCopy H d' M c₀) : d = d' :=
  (H.plaque_injective d d' (0, 0) (by simp [unitSquare]) (0, 0) (by simp [unitSquare])
    (by rw [h.plaque, h'.plaque])).1

/-- The kinds of the old coupons. -/
theorem kind_old {d : Fin H.graph.coupons} {d₀ : Fin N.graph.coupons}
    (h : IsCopy H d N.unpaired d₀) {x : CouponKind X} (hk : H.kind d = x)
    (hx : x ≠ .vertex) : N.kind d₀ = x := by
  by_cases hp : ∃ b, N.kind d₀ = .pair b
  · exact absurd ((hk.symm.trans h.kind).trans (N.unpaired_kind_of_pair hp.choose_spec)) hx
  · rw [← N.unpaired_kind (not_exists.1 hp), ← h.kind, hk]

/-- The kinds of the coupons of the fragments. -/
theorem kind_new {d : Fin H.graph.coupons} {b : X.Bulk} {x : ExitCoupon}
    (h : IsCopy H d (slitModel h₀) (slitCoupon h₀ b x)) :
    H.kind d = BulkFrame.fragmentKind b x :=
  h.kind.trans (fragmentModel_plaque isBend_slitBend h₀ b x).2

include hS

/-- Copies of coupons with their own kinds keep their shapes. -/
theorem hasShape_old {d : Fin H.graph.coupons} {d₀ : Fin N.graph.coupons}
    (h : IsCopy H d N.unpaired d₀) (hne : ∀ b, N.kind d₀ ≠ .pair b) : H.HasShape d := by
  refine h.hasShape ?_
  obtain ⟨bot, top, hl, h1, h2, h3⟩ := hS.prepared.assembled.1 d₀
  exact ⟨bot, top, hl, by rwa [N.unpaired_kind hne], by rwa [N.unpaired_kind hne],
    by rwa [N.unpaired_kind hne]⟩

/-- The squares of the old coupons avoid the frames. -/
theorem disjoint_old {d : Fin H.graph.coupons} {d₀ : Fin N.graph.coupons}
    (h : IsCopy H d N.unpaired d₀) (hne : ∀ b, N.kind d₀ ≠ .bulkField b) (b : X.Bulk) :
    Disjoint (H.plaque d '' unitSquare) (F b '' frameRect) :=
  h.plaque ▸ (hS.prepared.clear b).coupon d₀ (hne b)

/-- **One pair and one field at each insertion**, of their shapes. -/
theorem existsUnique_fragment (b : X.Bulk) {x : ExitCoupon} (hx : x = .pair ∨ x = .field) :
    (∃! d, H.kind d = BulkFrame.fragmentKind b x) ∧
      ∀ d, H.kind d = BulkFrame.fragmentKind b x →
        H.HasShape d ∧ H.plaque d '' unitSquare = F b '' x.rectSet := by
  have huniq : ∀ d, H.kind d = BulkFrame.fragmentKind b x →
      IsCopy H d (slitModel h₀) (slitCoupon h₀ b x) := fun d hd => by
    rcases hS.coupon_cases d with ⟨b', x', h⟩ | ⟨d₀, h, hne⟩
    · have e := (kind_new h).symm.trans hd
      rcases hx with rfl | rfl <;> cases x' <;>
        simp only [BulkFrame.fragmentKind, CouponKind.pair.injEq, CouponKind.bulkField.injEq,
          reduceCtorEq] at e <;> subst e <;> exact h
    · rcases hx with rfl | rfl
      · have hk := kind_old h hd (by simp [BulkFrame.fragmentKind])
        rw [h.kind, N.unpaired_kind_of_pair (b := b) hk] at hd
        simp [BulkFrame.fragmentKind] at hd
      · exact absurd (kind_old h hd (by simp [BulkFrame.fragmentKind])) (hne b)
  obtain ⟨d, hd⟩ := hS.exists_model_copy b x
  refine ⟨⟨d, kind_new hd, fun d' hd' => copy_unique (huniq d' hd') hd⟩, fun d hd => ?_⟩
  exact ⟨(huniq d hd).hasShape (hasShape_slitModel b hx), by
    rw [(huniq d hd).plaque, slitModel_plaque_image]⟩

/-- The fields of the boundary. -/
theorem existsUnique_boundaryField (q : X.Bdry) : ∃! d, H.kind d = .boundaryField q := by
  obtain ⟨d₀, hd₀, huniq⟩ := hS.prepared.assembled.2.2.2.1 q
  obtain ⟨d, hd⟩ := hS.exists_old_copy (d₀ := d₀) fun b => by simp [hd₀]
  refine ⟨d, hd.kind.trans ((N.unpaired_kind fun b => by simp [hd₀]).trans hd₀), fun d' hd' => ?_⟩
  rcases hS.coupon_cases d' with ⟨b', x', h⟩ | ⟨d₁, h, -⟩
  · exact absurd (Or.inr ⟨q, (kind_new h).symm.trans hd'⟩) (not_isOuter_fragmentKind b' x')
  · obtain rfl := huniq d₁ (kind_old h hd' (by simp))
    exact copy_unique h hd

/-- The boundary coupons. -/
theorem outer_laws (d : Fin H.graph.coupons) (hd : (H.kind d).IsOuter) :
    H.HasShape d ∧ ∀ b, Disjoint (H.plaque d '' unitSquare) (F b '' frameRect) := by
  rcases hS.coupon_cases d with ⟨b', x', h⟩ | ⟨d₁, h, hne⟩
  · exact absurd (kind_new h ▸ hd) (not_isOuter_fragmentKind b' x')
  · exact ⟨hS.hasShape_old h fun b hb => by
      rw [h.kind, N.unpaired_kind_of_pair hb] at hd
      simp [CouponKind.IsOuter] at hd, hS.disjoint_old h hne⟩

/-- The vertices. -/
theorem vertex_laws (d : Fin H.graph.coupons) (hd : H.kind d = .vertex) :
    ∃ (n : ℕ) (top : List (Fin H.graph.ribbons)), top.length = n + 1 ∧ H.LegsAre d [] top ∧
      (∀ r ∈ top, H.colouring.ribbon r = A) ∧
      Arrow.mk (H.colouring.coupon d) = Arrow.mk (FrobeniusNetwork.fan A n) := by
  have hend : ∀ {M : Network X} {c₀ : Fin M.graph.coupons} (n : ℕ), IsCopy H d M c₀ →
      (∃ top, M.LegsAre c₀ [] top ∧ top.map M.colouring.ribbon = List.replicate (n + 1) A) →
      Arrow.mk (M.colouring.coupon c₀) = Arrow.mk (FrobeniusNetwork.fan A n) →
      ∃ (n : ℕ) (top : List (Fin H.graph.ribbons)), top.length = n + 1 ∧ H.LegsAre d [] top ∧
        (∀ r ∈ top, H.colouring.ribbon r = A) ∧
        Arrow.mk (H.colouring.coupon d) = Arrow.mk (FrobeniusNetwork.fan A n) := by
    rintro M c₀ n h ⟨top, hl, hcol⟩ hm
    obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
    obtain rfl : bot' = [] := List.map_eq_nil_iff.1 e1
    rw [hcol] at e2
    refine ⟨n, top', by simpa using congrArg List.length e2, hl', fun r hr => ?_,
      h.coupon.trans hm⟩
    exact List.eq_of_mem_replicate (e2 ▸ List.mem_map_of_mem hr)
  rcases hS.coupon_cases d with ⟨b, x, h⟩ | ⟨d₀, h, -⟩
  · rw [kind_new h] at hd
    cases x <;> simp only [BulkFrame.fragmentKind, reduceCtorEq] at hd
    · refine hend 0 h ⟨[slitRibbon h₀ b .stub], ⟨fragmentModel_legs isBend_slitBend h₀ b _ false,
        fragmentModel_legs isBend_slitBend h₀ b _ true⟩, ?_⟩
        (fragmentModel_coupon isBend_slitBend h₀ b _)
      simp [(fragmentModel_strand isBend_slitBend h₀ b _).2.2, exitSketch]
    · refine hend 2 h ⟨[slitRibbon h₀ b .fanLeft, slitRibbon h₀ b .out, slitRibbon h₀ b .fanRight],
        ⟨fragmentModel_legs isBend_slitBend h₀ b _ false,
          fragmentModel_legs isBend_slitBend h₀ b _ true⟩, ?_⟩
        (fragmentModel_coupon isBend_slitBend h₀ b _)
      simp [(fragmentModel_strand isBend_slitBend h₀ b _).2.2, exitSketch, List.replicate]
  · obtain ⟨bot, top, hl, h1, h2, h3⟩ := hS.prepared.assembled.1 d₀
    by_cases hp : ∃ b, N.kind d₀ = .pair b
    · obtain ⟨b, hb⟩ := hp
      rw [hb] at h1 h2 h3
      obtain rfl : bot = [] := List.map_eq_nil_iff.1 h1
      exact hend 1 h ⟨top, hl, h2⟩ (h3.trans pairMorphism_eq_fan)
    · rw [h.kind, N.unpaired_kind (not_exists.1 hp)] at hd
      rw [hd] at h1 h2 h3
      obtain rfl : bot = [] := List.map_eq_nil_iff.1 h1
      exact hend 2 h ⟨top, hl, h2⟩ (h3.trans vertexMorphism_eq_fan)

/-- The edges. -/
theorem edge_laws (d : Fin H.graph.coupons) (hd : H.kind d = .edge) :
    ∃ a b, H.LegsAre d [a, b] [] ∧ H.colouring.ribbon a = A ∧ H.colouring.ribbon b = A ∧
      Arrow.mk (H.colouring.coupon d) = Arrow.mk (FrobeniusNetwork.pairing A) := by
  have hend : ∀ {M : Network X} {c₀ : Fin M.graph.coupons}, IsCopy H d M c₀ →
      (∃ a b, M.LegsAre c₀ [a, b] [] ∧ M.colouring.ribbon a = A ∧ M.colouring.ribbon b = A) →
      Arrow.mk (M.colouring.coupon c₀) = Arrow.mk (FrobeniusNetwork.pairing A) →
      ∃ a b, H.LegsAre d [a, b] [] ∧ H.colouring.ribbon a = A ∧ H.colouring.ribbon b = A ∧
        Arrow.mk (H.colouring.coupon d) = Arrow.mk (FrobeniusNetwork.pairing A) := by
    rintro M c₀ h ⟨a, b, hl, ha, hb⟩ hm
    obtain ⟨bot', top', hl', e1, e2⟩ := h.legsAre hl
    obtain rfl : top' = [] := List.map_eq_nil_iff.1 e2
    obtain ⟨a', b', rfl⟩ := List.length_eq_two.1 (by simpa using congrArg List.length e1)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ha, hb] at e1
    exact ⟨a', b', hl', e1.1, e1.2, h.coupon.trans hm⟩
  rcases hS.coupon_cases d with ⟨b, x, h⟩ | ⟨d₀, h, -⟩
  · rw [kind_new h] at hd
    cases x <;> simp only [BulkFrame.fragmentKind, reduceCtorEq] at hd
    all_goals
      refine hend h ⟨_, _, ⟨fragmentModel_legs isBend_slitBend h₀ b _ false,
        fragmentModel_legs isBend_slitBend h₀ b _ true⟩,
          (fragmentModel_strand isBend_slitBend h₀ b _).2.2.trans rfl,
          (fragmentModel_strand isBend_slitBend h₀ b _).2.2.trans rfl⟩
        (fragmentModel_coupon isBend_slitBend h₀ b _)
  · obtain ⟨bot, top, hl, h1, h2, h3⟩ := hS.prepared.assembled.1 d₀
    rw [kind_old h hd (by simp)] at h1 h2 h3
    obtain rfl : top = [] := List.map_eq_nil_iff.1 h2
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show bot.length = 2 by
      simpa [CouponKind.bottom] using congrArg List.length h1)
    simp only [CouponKind.bottom, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    exact hend h ⟨a, b, hl, h1.1, h1.2⟩ h3

/-- An edge of the network is one of the splice. -/
theorem endsAtEdge_out {r : Fin H.graph.ribbons} {r' : Fin N.graph.ribbons}
    (hout : (H.strand r 1).1 ∉ fragmentRegion F) (e : H.strand r 1 = N.strand r' 1)
    (h : N.EndsAtEdge r') : H.EndsAtEdge r := by
  obtain ⟨d₀, hk, hd₀⟩ := h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd₀
  obtain ⟨d, hd, hd'⟩ := ((hS.splice.endsAt_iff hS.model_spliceable hS.old_spliceable (· = .edge) i
    r).2 hout r' e).2 ⟨d₀, (N.unpaired_kind fun b => by simp [hk]).trans hk, hi⟩
  exact ⟨d, hd, List.mem_of_getElem? hd'⟩

/-- An edge of a fragment is one of the splice. -/
theorem endsAtEdge_in {r : Fin H.graph.ribbons} {b : X.Bulk} {ρ : ExitRibbon}
    (hin : (H.strand r 1).1 ∈ fragmentRegion F)
    (e : H.strand r 1 = (slitModel h₀).strand (slitRibbon h₀ b ρ) 1)
    (h : ρ = .pairEdge ∨ ρ = .stub ∨ ρ = .exit ∨ ρ = .fanLeft ∨ ρ = .fanRight ∨ ρ = .into) :
    H.EndsAtEdge r := by
  obtain ⟨x, i, hx, hi⟩ : ∃ (x : ExitCoupon) (i : ℕ),
      BulkFrame.fragmentKind b x = .edge ∧ x.below[i]? = some ρ := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.stubEdge, 0, rfl, rfl⟩, ⟨.stubEdge, 1, rfl, rfl⟩, ⟨.leftEdge, 0, rfl, rfl⟩,
      ⟨.leftEdge, 1, rfl, rfl⟩, ⟨.rightEdge, 0, rfl, rfl⟩, ⟨.rightEdge, 1, rfl, rfl⟩]
  obtain ⟨d, hd, hd'⟩ := ((hS.splice.endsAt_iff hS.model_spliceable hS.old_spliceable (· = .edge) i
    r).1 hin _ e).2 ((slitModel_endsAt_iff h₀ b ρ (· = .edge) i).2 ⟨x, hx, hi⟩)
  exact ⟨d, hd, List.mem_of_getElem? hd'⟩

/-- **Where the outgoing ribbons end.** -/
theorem target (d : Fin H.graph.coupons) (r : Fin H.graph.ribbons)
    (hr : (r, false) ∈ H.graph.legs d true) : H.EndsAsModule r ∨
      (H.colouring.ribbon r = A ∧ ((∃ b, H.kind d = .pair b ∧ H.EndsAtBulk b r) ∨
        H.EndsAtEdge r)) := by
  obtain ⟨hshape, -, -, -, htarget, -⟩ := hS.prepared.assembled
  rcases hS.coupon_cases d with ⟨b, x, h⟩ | ⟨d₀, h, hne⟩
  · obtain ⟨r₀, i, hi, hcol, hst⟩ := h.exists_leg hr
    obtain ⟨ρ, hρ, rfl, -⟩ := (slitModel_mem_legs h₀).1 (List.mem_of_getElem? hi)
    have hkd := kind_new h
    have hρA : H.colouring.ribbon r = A := by
      rw [hcol, (fragmentModel_strand isBend_slitBend h₀ b ρ).2.2]
      cases x <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hρ <;>
        (try rcases hρ with rfl | rfl | rfl) <;> rfl
    refine Or.inr ⟨hρA, ?_⟩
    rcases hS.ribbon_cases r with ⟨b', ρ', h1, h2, es, -⟩ | ⟨r', a, c, σ, ecol, hp, hs⟩
    · obtain ⟨rfl, rfl⟩ := slitRibbon_injective h₀ ((slitModel h₀).strand_injective _ _ 0
        (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
        ((congrFun es 0).symm.trans hst)).1
      have hin := inner_mem ⟨h1, h2⟩ es (right_mem_Icc.2 zero_le_one)
      by_cases hpf : ρ' = .pairField
      · subst hpf
        refine Or.inl ⟨b', ?_, (hS.endsAt_inner_iff ⟨h1, h2⟩ es (· = .bulkField b') 1).2
          ⟨.field, rfl, rfl⟩⟩
        cases x <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hρ
        exact hkd
      · refine Or.inr (hS.endsAtEdge_in hin (congrFun es 1) ?_)
        cases x <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hρ <;>
          (try rcases hρ with rfl | rfl | rfl) <;> simp at hpf h2 ⊢
    · have hin : (H.strand r 0).1 ∈ fragmentRegion F := by
        have hmem := point_mem_plaque_of_mem_legs hr
        rw [h.plaque, slitModel_plaque_image] at hmem
        obtain ⟨q, hq, e⟩ := hmem
        exact mem_iUnion.2 ⟨b, q, x.rectSet_subset_coreRect hq, e⟩
      have ha : 0 < a := (hS.end_mem_iff hs).1.1 hin
      obtain ⟨-, hedge⟩ := hS.prepared.start_mem hp ((hS.end_mem_iff hs).2.1.1 ha)
      rcases hs.le_one.eq_or_lt with hc | hc
      · exact Or.inr (hS.endsAtEdge_out (hS.finish_out hs hc).1 (hS.finish_out hs hc).2 hedge)
      · obtain ⟨hin1, b', he⟩ := hS.finish_in hs hc
        exact Or.inr (hS.endsAtEdge_in hin1 he (by simp))
  · obtain ⟨r₀, i, hi, hcol, hst⟩ := h.exists_leg hr
    have hout0 : (N.strand r₀ 0).1 ∉ fragmentRegion F := fun hin => by
      rcases hS.old_spliceable.coupon d₀ with hsub | hdis
      · obtain ⟨q, hq⟩ : (unitSquare).Nonempty := ⟨(0, 0), by simp [unitSquare]⟩
        obtain ⟨b, hb⟩ := hS.prepared.exists_bulkField (c := d₀) (mem_image_of_mem _ hq)
          (subset_closure (hsub (mem_image_of_mem _ hq)))
        exact hne b hb
      · exact hdis.notMem_of_mem_left (point_mem_plaque_of_mem_legs (List.mem_of_getElem? hi))
          (subset_closure hin)
    rcases hS.ribbon_cases r with ⟨b', ρ', h1, h2, es, -⟩ | ⟨r', a, c, σ, ecol, hp, hs⟩
    · exact absurd ((congrArg Prod.fst hst) ▸ inner_mem ⟨h1, h2⟩ es (left_mem_Icc.2 zero_le_one))
        hout0
    · obtain ⟨rfl, -, -⟩ := hs.source_eq (left_mem_Icc.2 zero_le_one)
        (fun hin => hout0 ((congrArg Prod.fst hst) ▸ hin)) (left_mem_Icc.2 zero_le_one) hst
      have hT := htarget d₀ i r₀ hi
      have hA := N.colour_of_top (hshape d₀) hi
      have hout1 : (N.EndsAtEdge r₀ ∨ N.EndsAsModule r₀) → c = 1 := fun hor => by
        refine hs.le_one.eq_or_lt.resolve_right fun hc => ?_
        obtain ⟨b', e', hk, hl⟩ := hS.prepared.end_mem hp ((hS.end_mem_iff hs).2.2.2.1 hc)
        rcases hor with ⟨e₁, hk₁, hl₁⟩ | ⟨e₁, hk₁, hl₁⟩
        · obtain rfl := (N.graph.eq_of_mem_legs hl₁ (List.mem_of_getElem? hl)).1
          simp [hk₁] at hk
        · obtain rfl := (N.graph.eq_of_mem_legs (List.mem_of_getElem? hl₁)
            (List.mem_of_getElem? hl)).1
          simp [hk] at hk₁
      rw [ecol]
      have hedge : N.colouring.ribbon r₀ = A → N.EndsAtEdge r₀ → H.EndsAsModule r ∨
          (N.colouring.ribbon r₀ = A ∧ ((∃ b, H.kind d = .pair b ∧ H.EndsAtBulk b r) ∨
            H.EndsAtEdge r)) := fun hcA he =>
        Or.inr ⟨hcA, Or.inr (hS.endsAtEdge_out (hS.finish_out hs (hout1 (Or.inl he))).1
          (hS.finish_out hs (hout1 (Or.inl he))).2 he)⟩
      have hlt := (List.getElem?_eq_some_iff.1 hA).1
      unfold HasTarget at hT
      cases hk : N.kind d₀ with
      | bulkField p => exact absurd hk (hne p)
      | edge => simp [hk, CouponKind.top] at hA
      | vertex =>
        simp only [hk, CouponKind.top, List.length_cons, List.length_nil] at hlt
        rw [hk] at hT hA
        interval_cases i <;> exact hedge (by simpa [CouponKind.top] using hA.symm) hT
      | pair p =>
        simp only [hk, CouponKind.top, List.length_cons, List.length_nil] at hlt
        rw [hk] at hT hA
        interval_cases i
        · refine Or.inr ⟨by simpa [CouponKind.top] using hA.symm, ?_⟩
          obtain ⟨e', hk', hl'⟩ := hT
          have hin1 : (N.strand r₀ 1).1 ∈ fragmentRegion F :=
            hS.prepared.bulkField_subset hk'
              (point_mem_plaque_of_mem_legs (b := (r₀, true)) (List.mem_of_getElem? hl'))
          obtain ⟨hin', b', he⟩ := hS.finish_in hs ((hS.end_mem_iff hs).2.2.2.2 hin1)
          exact Or.inr (hS.endsAtEdge_in hin' he (by simp))
        · exact hedge (by simpa [CouponKind.top] using hA.symm) hT
      | boundaryVertex y =>
        simp only [hk, CouponKind.top, List.length_cons, List.length_nil] at hlt
        rw [hk] at hT hA
        interval_cases i
        · exact hedge (by simpa [CouponKind.top] using hA.symm) hT
        · exact Or.inl ((hS.endsAsModule_iff hs hp).2 hT)
      | boundaryField q =>
        rw [hk] at hT
        exact Or.inl ((hS.endsAsModule_iff hs hp).2 hT)

end Network.IsSlitSplice

end DefectTQFT.FRS

end
