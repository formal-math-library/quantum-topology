/-
An outer part spliced with a drawn network is drawn.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.SplicedLaws

/-!
# Drawn networks from outer parts

An outer part for a net and a network drawn along any net, simple in the fringe, splice to a
network drawn along the net.

## Main results

* `DefectTQFT.FRS.IsFringeSplice.isDrawnAlong`: the splice is drawn along the net.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D}

/-- The fringe avoids the boundary. -/
theorem IsFringe.height_pos {K : Network X} {ε : ℝ} (hf : IsFringe P K ε) {x : X.carrier}
    (hx : x ∈ P.fringe ε) : 0 < D.height x := by
  refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg x) fun e => ?_
  have h0 := (P.isCollar.1.eq_zero_iff x).2 ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm)
  rcases hx with hx | hx
  · linarith [hx.1]
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    linarith [show 1 < P.depth x from (hf.deep b (P.ring_mono (fun _ h => h.2.le) hb)).1]

namespace IsFringeSplice

variable {G₁ V₁ E₁ G V E : Set X.carrier} {disc₁ disc : X.carrier → Net.Disc X.carrier}
  {t : X.Bulk → ℝ → ℝ} {ε : ℝ} {K₁ K H : Network X}
  (S : IsFringeSplice P G₁ V₁ E₁ disc₁ G V E disc t ε K₁ K H)
include S

theorem mem_trace_iff {x : X.carrier} :
    x ∈ H.trace ↔ x ∈ K₁.trace ∧ x ∈ P.inside ε ∨ x ∈ K.trace ∧ x ∉ P.inside ε := by
  rw [S.splice.trace_eq S.fringe.spliceable.coupon S.outer.spliceable.coupon]
  rfl

theorem mem_trace_iff_in {x : X.carrier} (hx : x ∈ P.inside ε) : x ∈ H.trace ↔ x ∈ K₁.trace := by
  simp [S.mem_trace_iff, hx]

theorem mem_trace_iff_out {x : X.carrier} (hx : x ∉ P.inside ε) : x ∈ H.trace ↔ x ∈ K.trace := by
  simp [S.mem_trace_iff, hx]

/-- Outside the zones and the outer half of the collar the points are those of the outer part. -/
theorem mem_trace_iff_outer {x : X.carrier} (h : 1 / 2 ≤ P.depth x) (hz : x ∉ P.zones) :
    x ∈ H.trace ↔ x ∈ K.trace := by
  by_cases hx : x ∈ P.inside ε
  · rw [S.mem_trace_iff_in hx, S.outer.trace_agree x hx h hz]
  · exact S.mem_trace_iff_out hx

theorem push_notMem_inside {x : X.carrier}
    (hx : x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart) : P.push x ∉ P.inside ε := fun hin => by
  obtain ⟨b, hb⟩ := S.fringe.exists_ring_of_one_le hin (P.one_le_depth_push x)
  obtain ⟨y, hy, e⟩ := S.ring_subset_push (P.ring_mono Iio_subset_Iic_self hb)
  exact hx (mem_iUnion₂.2 ⟨_, S.bulkPt_mem_union b, P.injective_push e ▸ hy⟩)

theorem rim_subset_inside (b : X.Bulk) : (P.zone b).rim ⊆ P.inside ε := fun x hx =>
  Or.inr (mem_iUnion.2 ⟨b, hx.1, show dist _ _ < _ by
    linarith [mem_sphere.1 hx.2, S.fringe.pos]⟩)

/-- The fragments are those of the drawn network. -/
theorem fragment (b : X.Bulk) : (∃! c, H.kind c = .bulkField b) ∧ (∃! c, H.kind c = .pair b) ∧
    ∀ c, (H.kind c = .pair b ∨ H.kind c = .bulkField b) →
      H.HasShape c ∧ H.plaque c '' RibbonGraphB.unitSquare ⊆ (P.zone b).openPart := by
  obtain ⟨h1, h2, h3⟩ := S.drawn.fragment b
  have hsrc : ∀ c, (H.kind c = .pair b ∨ H.kind c = .bulkField b) →
      ∃ c₀, Network.IsCopy H c K₁ c₀ := fun c hc => by
    rcases S.coupon_cases c with ⟨-, h⟩ | ⟨-, c₀, hc₀⟩
    · exact h
    · rw [hc₀.kind] at hc
      exact hc.elim (fun e => absurd e (S.outer.kind c₀ b).1)
        fun e => absurd e (S.outer.kind c₀ b).2
  have huniq : ∀ κ : CouponKind X, (κ = .pair b ∨ κ = .bulkField b) →
      (∃! c₀, K₁.kind c₀ = κ) → ∃! c, H.kind c = κ := by
    intro κ hκ ⟨c₀, hc₀, hc₀u⟩
    obtain ⟨-, hsub⟩ := h3 c₀ (hc₀ ▸ hκ)
    obtain ⟨c, hc⟩ := S.splice.coupon_in c₀ (hsub.trans
      ((subset_iUnion (fun b => (P.zone b).openPart) b).trans S.fringe.zones_subset_inside))
    refine ⟨c, hc.kind.trans hc₀, fun c' hc' => ?_⟩
    obtain ⟨c₁, hc₁⟩ := hsrc c' (hc' ▸ hκ)
    obtain rfl := hc₀u c₁ (hc₁.kind.symm.trans hc')
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
    exact (H.plaque_injective c' c _ hq _ hq (by rw [hc₁.plaque, hc.plaque])).1
  refine ⟨huniq _ (Or.inr rfl) h1, huniq _ (Or.inl rfl) h2, fun c hc => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hsrc c hc
  obtain ⟨hs, hsub⟩ := h3 c₀ (by rw [hc₀.kind] at hc; exact hc)
  exact ⟨hc₀.hasShape hs, by rw [hc₀.plaque]; exact hsub⟩

/-- The coupons of boundary fields are those of the outer part. -/
theorem field (b : X.Bdry) : ∃ c, P.push (X.bdryPt b) ∈ H.plaque c '' RibbonGraphB.unitSquare ∧
    ∀ c', H.kind c' = .boundaryField b ↔ c' = c := by
  obtain ⟨c₀, hmem, hiff⟩ := S.outer.field b
  obtain ⟨c, hc⟩ := S.splice.coupon_out c₀ (S.outer.coupon c₀).1
  refine ⟨c, hc.plaque.symm ▸ hmem, fun c' =>
    ⟨fun hc' => ?_, fun e => e ▸ hc.kind.trans ((hiff c₀).2 rfl)⟩⟩
  rcases S.coupon_cases c' with ⟨hsub, c₁, hc₁⟩ | ⟨-, c₁, hc₁⟩
  · obtain ⟨d, hd, hdiff⟩ := S.drawn.field b
    rw [(hdiff c₁).1 (hc₁.kind.symm.trans hc')] at hc₁
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub (hc₁.plaque.symm ▸ hd))
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b').openPart_subset_carrier hb'),
      (P.push_boundary _ (X.bdryPt_boundary b)).1]
  · rw [(hiff c₁).1 (hc₁.kind.symm.trans hc')] at hc₁
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
    exact (H.plaque_injective c' c _ hq _ hq (by rw [hc₁.plaque, hc.plaque])).1

/-- The vertical ribbons stay in their zones. -/
theorem column (b : X.Bulk) (r : Fin H.graph.ribbons) (above : Bool)
    (h : H.IsVertical b above r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (H.strand r s).1 ∈ (P.zone b).openPart := by
  obtain ⟨c, hk, hget⟩ := h
  obtain ⟨c₀, hc⟩ : ∃ c₀, Network.IsCopy H c K₁ c₀ := by
    rcases S.coupon_cases c with ⟨-, h⟩ | ⟨-, c₀, hc⟩
    · exact h
    · exact absurd (hc.kind ▸ hk) (S.outer.kind c₀ b).2
  obtain ⟨ρ, hget', -, hsame⟩ := hc.exists_getElem? hget
  have hcol := S.drawn.column b ρ above ⟨c₀, hc.kind ▸ hk, hget'⟩
  have hno : K₁.outsideTimes (P.inside ε) ρ = ∅ := eq_empty_iff_forall_notMem.2 fun u hu =>
    hu.2 (S.fringe.zones_subset_inside (mem_iUnion.2 ⟨b, hcol u hu.1⟩))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsame1 : H.strand r 1 = K₁.strand ρ 1 := hsame.1
  rcases S.splice.ribbon r with ⟨ρ', -, e1, -, -⟩ | ⟨r', a, b', σ, -, hsp⟩
  · rw [e1] at hsame1 ⊢
    obtain rfl := (K₁.strand_injective ρ' ρ 1 h1 1 h1 hsame1).1
    exact hcol s hs
  · exfalso
    have hin : (H.strand r 1).1 ∈ P.inside ε := by
      rw [hsame1]
      exact S.fringe.zones_subset_inside (mem_iUnion.2 ⟨b, hcol 1 h1⟩)
    have hb : b' < 1 := lt_of_le_of_ne hsp.le_one fun e =>
      hsp.notMem_of_mem_Icc (τ := 1) ⟨hsp.lt.le.trans hsp.le_one, e.ge⟩ hin
    obtain ⟨ρ', π, -, -, -, hπ1, hπb, -, hπs⟩ := hsp.exit hb
    have he := (hπs 1 (right_mem_Icc.2 hb.le)).1
    rw [hπ1] at he
    obtain rfl := (K₁.strand_injective ρ' ρ 1 h1 1 h1 (he.symm.trans hsame1)).1
    exact eq_empty_iff_forall_notMem.1 hno (π b') hπb

/-- **The cuts miss the splice.** -/
theorem zone_cut (b : X.Bulk) {ρ : ℝ}
    (hρ : ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius) :
    P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t b ρ))) ∉ H.trace := by
  set x := (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t b ρ)) with hx
  set W := disc (X.bulkPt b) with hW
  obtain ⟨hch, hce⟩ : W.chart = (P.zone b).chart ∧ W.centre = (P.zone b).centre :=
    S.outer.zone_chart b
  have hco : W.coord = (P.zone b).coord := by rw [Net.Disc.coord, Net.Disc.coord, hch]
  have hρ0 : 0 ≤ ρ := (P.zone b).radius_pos.le.trans hρ.1
  have hball : Net.polar (P.zone b).centre ρ (t b ρ) ∈ closedBall W.centre W.radius := by
    rw [mem_closedBall, hce, Net.dist_polar, abs_of_nonneg hρ0]
    exact hρ.2
  have hup : Net.polar (P.zone b).centre ρ (t b ρ) ∈ Net.upper := by
    have hc : W.radius < W.centre 0 := W.centred.resolve_left fun h0 => by
      rw [hce] at h0
      linarith [P.radius_lt_centre b, (P.zone b).radius_pos]
    show 0 ≤ Net.polar (P.zone b).centre ρ (t b ρ) 0
    have h := PiLp.dist_apply_le (p := 2) (Net.polar (P.zone b).centre ρ (t b ρ)) W.centre 0
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (Net.polar (P.zone b).centre ρ (t b ρ) 0 - W.centre 0),
      mem_closedBall.1 hball]
  have ht := W.mem_target hball hup
  rw [hco] at ht
  have hsrc : x ∈ (P.zone b).chart.source := (P.zone b).coord_source ▸
    (P.zone b).coord.map_target ht
  have hxW : x ∈ W.carrier := ⟨hch.symm ▸ hsrc, by
    rw [mem_preimage, hco, hx, (P.zone b).coord.right_inv ht]; exact hball⟩
  have hz : P.push x ∉ P.zones := fun h => by
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (P.push_mem_zones_iff.1 h)
    rcases eq_or_ne b' b with rfl | hne
    · have h' : dist ((P.zone b').coord x) (P.zone b').centre < (P.zone b').radius := hb'.2
      rw [hx, (P.zone b').coord.right_inv ht, Net.dist_polar, abs_of_nonneg hρ0] at h'
      linarith [hρ.1]
    · exact disjoint_left.1 (S.outer.apart _ (S.bulkPt_mem_union b') _ (S.bulkPt_mem_union b)
        fun e => hne (X.bulkPt_injective e))
        ((disc _).openPart_subset_carrier
          (S.outer.zone_subset b' ((P.zone b').openPart_subset_carrier hb'))) hxW
  rw [S.mem_trace_iff_outer (by linarith [P.one_le_depth_push x]) hz]
  exact S.outer.zone_cut b ρ hρ

/-- **The splice is drawn along the net.** -/
theorem isDrawnAlong
    (ht : ∀ b, ContDiffOn ℝ ∞ (t b) (Icc (P.zone b).radius (disc (X.bulkPt b)).radius))
    (htG : ∀ b, ∀ ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius,
      (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t b ρ)) ∉ G)
    (hrest : ∀ b, ∀ x ∈ (disc (X.bulkPt b)).carrier, P.push x = x) :
    IsDrawnAlong P G V E disc H where
  division := S.division
  centre := S.outer.centre
  star := S.outer.star
  apart := S.outer.apart
  cuts := S.outer.cuts
  marks_centre := S.outer.marks_centre
  inner := S.outer.inner
  zone_subset := S.outer.zone_subset
  zone_chart := S.outer.zone_chart
  zone_rest := hrest
  zone_exit b := by
    refine ⟨(S.drawn.zone_exit b).1.anti fun x hx =>
      ⟨(S.mem_trace_iff_in (S.rim_subset_inside b hx.2)).1 hx.1, hx.2⟩, ?_⟩
    exact (S.drawn.zone_exit b).2.congr (P.isOpen_inside ε) (S.rim_subset_inside b)
      (Set.ext fun x => ⟨fun h => ⟨(S.mem_trace_iff_in h.2).2 h.1, h.2⟩,
        fun h => ⟨(S.mem_trace_iff_in h.2).1 h.1, h.2⟩⟩)
  zone_cut b := ⟨t b, ht b, fun ρ hρ => ⟨S.zone_cut b hρ, htG b ρ hρ⟩⟩
  fragment := S.fragment
  column b r above h _ hs := S.column b r above h hs
  agree := ((S.splice.agreeOn_in S.fringe.spliceable.coupon).mono
    S.fringe.fixedPart_subset_inside).trans S.drawn.agree
  planar := S.planar
  coupon_in_disc c hc := by
    obtain ⟨hsub, -⟩ | ⟨-, c₀, hc₀⟩ := S.coupon_cases c
    · exact absurd hsub hc
    · obtain ⟨q, hq, h⟩ := (S.outer.coupon c₀).2
      exact ⟨q, hq, hc₀.plaque ▸ h⟩
  trace_eq x hx := by
    rw [S.mem_trace_iff_out (S.push_notMem_inside hx)]
    exact S.outer.trace_eq x hx
  trace_near q hq x hx := by
    have hxd : x ∉ ⋃ q' ∈ V ∪ E, (disc q').openPart := fun h => by
      obtain ⟨q', hq', hx'⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne q' q with rfl | hne
      · exact (mem_ball.1 hx'.2).ne (mem_sphere.1 hx.2)
      · exact disjoint_left.1 (S.outer.apart q' hq' q hq hne)
          ((disc q').openPart_subset_carrier hx') ((disc q).rim_subset_carrier hx)
    have hncl : P.push x ∉ closure (P.inside ε) := fun h => by
      rcases P.closure_inside_subset S.fringe.target_half h with h | h
      · linarith [show P.depth (P.push x) ≤ _ from h, P.one_le_depth_push x, S.fringe.small,
          S.fringe.pos]
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        obtain ⟨y, hy, e⟩ := S.ring_subset_push hb
        exact hxd (mem_iUnion₂.2 ⟨_, S.bulkPt_mem_union b, P.injective_push e ▸ hy⟩)
    filter_upwards [S.outer.trace_near q hq x hx,
      P.continuous_push.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hncl)] with y hy hy'
    rw [S.mem_trace_iff_out fun h => hy' (subset_closure h)]
    exact hy
  outer x h h' hx :=
    S.outer.outer x h h' ((S.mem_trace_iff_outer h (P.notMem_zones_of_depth_lt h')).1 hx)
  covered x hx := (S.mem_trace_iff_outer (by rw [hx]; norm_num) fun hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b).openPart_subset_carrier hb)]).2
      (S.outer.covered x hx)
  connected q hq := by
    have e : H.trace ∩ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart) =
        K.trace ∩ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart) := by
      refine Set.ext fun y => and_congr_left fun hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      exact S.mem_trace_iff_outer (by linarith [P.one_le_depth_push x])
        fun h => hx.2 (P.push_mem_zones_iff.1 h)
    rw [e]
    exact S.outer.connected q hq
  starts _ hq r _ hs hA hmem hd _ hs' hle := S.starts hq r hs hA hmem hd hs' hle
  ends _ hq r _ hs hmem _ hs' hle := S.ends hq r hs hmem hs' hle
  interval _ hq r := S.interval hq r
  free_end := S.free_end
  module_forward _ h _ hs := (S.module_spec h hs).2
  leg_line _ _ h := ⟨(S.leg_line h).1, fun s hs => ((S.leg_line h).2 s hs).1⟩
  leg_depth _ _ h s hs := ((S.leg_line h).2 s hs).2
  leg := S.leg
  field := S.field
  module_line _ h _ hs := (S.module_spec h hs).1

end IsFringeSplice

end DefectTQFT.FRS

end
