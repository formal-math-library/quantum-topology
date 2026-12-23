/-
A normal network is drawn along its net.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Regions
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LineSign

/-!
# A normal network is drawn along its net

The net read off a normal network is divided at the centres, the network is drawn along it in
the small discs, and it is tidy.

## Main definitions

* `DefectTQFT.FRS.Network.RayData.PulledDiscs.discAt`: the small discs by their centres.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.exists_drawn`: the drawing.
* `DefectTQFT.FRS.Network.IsNormal.isTidy`: tidiness.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ} {R : RayData N U}
  {size : N.Centre W → ℝ} {hS : R.IsSizing P size}

open Classical in
/-- The small disc at a pulled centre, elsewhere some disc. -/
def RayData.PulledDiscs.discAt (Z : R.PulledDiscs hS) (x : X.carrier) : Net.Disc X.carrier :=
  if h : ∃ i, (Z.disc i).centrePt = x then Z.disc h.choose
  else (Net.Disc.exists_centred (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
    (mem_chart_source (EuclideanHalfSpace 2) x)).choose

namespace IsNormal

variable (h : N.IsNormal P W U r) (Z : R.PulledDiscs hS)
include h

theorem discAt_centre (i : N.Centre W) : Z.discAt (Z.disc i).centrePt = Z.disc i := by
  have h' : ∃ j, (Z.disc j).centrePt = (Z.disc i).centrePt := ⟨i, rfl⟩
  rw [RayData.PulledDiscs.discAt, dif_pos h', h.centrePt_injective Z h'.choose_spec]

/-- The deep points of the discs of the insertions. -/
theorem bulk_deep {b : X.Bulk} {x : X.carrier} (hx : x ∈ (P.zone b).openPart) : 1 < P.depth x :=
  h.settled.disc_deep b x (h.zone_subset b ((P.zone b).openPart_subset_carrier hx))

omit Z in
/-- What lies over the complement of the zones. -/
theorem of_mem_reach {y : X.carrier} (hy : y ∈ P.reach (⋃ b, (P.zone b).openPart)ᶜ) :
    1 / 2 ≤ P.depth y ∧ ∀ b, y ∉ (P.zone b).openPart := by
  rcases hy with ⟨x, hx, rfl⟩ | ⟨h1, h2, -⟩
  · refine ⟨by linarith [P.one_le_depth_push x], fun b hb => hx (mem_iUnion.2 ⟨b, ?_⟩)⟩
    rwa [h.eq_of_push_mem (h.zone_subset b ((P.zone b).openPart_subset_carrier hb))] at hb
  · exact ⟨h1, fun b hb => not_lt.2 h2.le (h.bulk_deep hb)⟩

omit Z in
/-- **The network is tidy.** -/
theorem isTidy : P.IsTidy N := by
  refine ⟨fun l s hs hz hb => ?_, fun b l hl s hs => ((h.legs.line b l hl).2 s hs).1⟩
  obtain ⟨b, above, hv⟩ := h.settled.exists_vertical hs hz
  have hc := h.exit.column b l above hv s hs
  refine ⟨b, h.zone b ▸ hc, fun y hy => ?_⟩
  exact h.settled.slab b l above hv s hs (fun e => hb ⟨b, e.symm⟩) y (h.zone_subset b hy)

omit Z in
/-- Near the boundary and outside the zones the network is planar. -/
theorem isPlanarNearBoundary (R : RayData N U) :
    N.IsPlanarNearBoundary P (⋃ b, (P.zone b).openPart)ᶜ := by
  have hplanar : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1,
      (N.strand l s).1 ∈ P.reach (⋃ b, (P.zone b).openPart)ᶜ → N.IsPlanar l :=
    fun l s hs hy b above hv =>
      (h.of_mem_reach hy).2 b (h.zone b ▸ h.exit.column b l above hv s hs)
  refine ⟨fun c q hq hy => ?_, fun l s hs hy => h.settled.slice l (hplanar l s hs hy) s hs,
    fun l s hs hy => ?_,
    fun l s hs hy hd => h.settled.colour_of_deep h.legs (hplanar l s hs hy) hs hd,
    fun l s hs hy hd => ?_, fun l s hs hy hd => ?_⟩
  · have hzone := (h.of_mem_reach hy).2
    have hdeep : (N.kind c = .vertex ∨ N.kind c = .edge) →
        ∀ q' ∈ RibbonGraphB.unitSquare, 1 < P.depth (N.plaque c q') := by
      intro hk q' hq'
      rcases h.settled.coupon_cases c with ho | ⟨-, -, b, hb⟩
      · obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c
        obtain rfl : j = Sum.inl ⟨c, ho⟩ := hj' ho
        exact (h.starred.star ⟨c, ho⟩).deep hk _ (hj q' hq').1
      · exact h.settled.disc_deep b _ ((W b).openPart_subset_carrier (hb (mem_image_of_mem _ hq')))
    have hfrag : ∀ b, N.kind c ≠ .pair b ∧ N.kind c ≠ .bulkField b := fun b =>
      ⟨fun e => hzone b (h.zone b ▸ h.exit.inner b c (Or.inl e) (mem_image_of_mem _ hq)),
        fun e => hzone b (h.zone b ▸ h.exit.inner b c (Or.inr e) (mem_image_of_mem _ hq))⟩
    have hline : N.IsLineCoupon c → ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt P.depth (N.plaque c) x₀ ∧
        (∀ y, N.kind c = .boundaryVertex y →
          ∃ t ∈ Icc (0 : ℝ) 1, P.proj (N.plaque c (x₀, t)) = y.1) ∧
        ∀ q' ∈ RibbonGraphB.unitSquare, 1 / 2 < P.depth (N.plaque c q') := by
      intro hc
      obtain ⟨x₀, hx₀, hcross, hname⟩ := h.settled.shifted.2.2.1 c hc.symm
      obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c
      obtain rfl : j = Sum.inl ⟨c, (h.settled.boundary c hc).2⟩ := hj' _
      exact ⟨x₀, hx₀, hcross, hname, fun q' hq' =>
        (((h.starred.star ⟨c, (h.settled.boundary c hc).2⟩).line hc).1 _ (hj q' hq').1).1⟩
    cases hk : N.kind c with
    | vertex =>
      obtain ⟨n, top, h1, h2, -, h3⟩ := h.settled.vertex c hk
      exact Or.inl ⟨Or.inl ⟨n, top, h1, h2, h3⟩, hdeep (Or.inl hk)⟩
    | edge =>
      obtain ⟨a, b, h1, -, -, h2⟩ := h.settled.edge c hk
      exact Or.inl ⟨Or.inr ⟨a, b, h1, h2⟩, hdeep (Or.inr hk)⟩
    | pair b => exact absurd hk (hfrag b).1
    | bulkField b => exact absurd hk (hfrag b).2
    | boundaryField b =>
      refine Or.inr ⟨Or.inr ⟨b, hk, (h.settled.boundary c (Or.inl ⟨b, hk⟩)).1⟩, ?_⟩
      simpa only [hk] using hline (Or.inl ⟨b, hk⟩)
    | boundaryVertex y =>
      refine Or.inr ⟨Or.inl ?_, by simpa only [hk] using hline (Or.inr ⟨y, hk⟩)⟩
      obtain ⟨⟨bot, top, hl, hbot, htop, hmor⟩, -⟩ := h.settled.boundary c (Or.inr ⟨y, hk⟩)
      rw [hk] at hbot htop hmor
      match bot, top, hl, hbot, htop with
      | [m], [a, m'], hl, hbot, htop =>
        simp only [CouponKind.bottom, CouponKind.top, List.map_cons, List.map_nil,
          List.cons.injEq, and_true] at hbot htop
        exact ⟨y, hk, m, m', [a], hl, hbot, htop.2, by simpa using htop.1, hmor.trans rfl⟩
      | [], _, _, hbot, _ => simp [CouponKind.bottom] at hbot
      | _ :: _ :: _, _, _, hbot, _ => simp [CouponKind.bottom] at hbot
      | [_], [], _, _, htop => simp [CouponKind.top] at htop
      | [_], [_], _, _, htop => simp [CouponKind.top] at htop
      | [_], _ :: _ :: _ :: _, _, _, htop => simp [CouponKind.top] at htop
  · have hp := hplanar l s hs hy
    have hd := (h.of_mem_reach hy).1
    by_cases hl : ∃ b, N.IsBoundaryLeg b l
    · obtain ⟨b, hb⟩ := hl
      exact h.legs.vertical b l hb s hs hd
    have hends : ∀ e, s = RibbonGraphB.level e → N.framing l s = (0, 1) := by
      rintro e rfl
      rcases h.settled.source hp e with ⟨-, hb⟩ | ⟨c, hc⟩
      · exact absurd hb hl
      · exact framing_of_mem_legs N hc
    rcases hs.1.eq_or_lt with h0 | h0
    · exact hends false (by simp [RibbonGraphB.level, h0])
    rcases hs.2.eq_or_lt with h1 | h1
    · exact hends true (by simp [RibbonGraphB.level, h1])
    exact h.settled.framing l hp (fun b hb => absurd ⟨b, hb⟩ hl) s ⟨h0, h1⟩
  · have hm := h.starred.endsAsModule_of_depth h.settled h.legs R hs hd
    exact ⟨hm, fun y hy' => h.starred.colour_line h.settled h.legs R hm hs hy'⟩
  rcases h.settled.collar_cases hs hd.le with h' | ⟨b, h'⟩ | ⟨c, hc, e, hl, rfl⟩
  · linarith [h.settled.shifted.2.1 l h' s hs]
  · exact ⟨b, h', ((h.legs.line b l h').2 s hs).2⟩
  cases e
  swap
  · rcases h.settled.line_bottom hc hl with h' | ⟨b, h'⟩
    · linarith [h.settled.shifted.2.1 l h' _ hs]
    · exact ⟨b, h', ((h.legs.line b l h').2 _ hs).2⟩
  -- a leg leaving the coupon below the line would have to cross it
  exfalso
  rw [show RibbonGraphB.level false = 0 from rfl] at hs hd
  rcases h.settled.target c l hl with h' | ⟨-, hto⟩
  · linarith [h.settled.shifted.2.1 l h' 0 hs]
  obtain ⟨c', hk', hl'⟩ : ∃ c', ((∃ b, N.kind c' = .bulkField b) ∨ N.kind c' = .edge) ∧
      (l, true) ∈ N.graph.legs c' false := by
    rcases hto with ⟨b, -, c', hc', hl'⟩ | ⟨e, he, hle⟩
    exacts [⟨c', Or.inl ⟨b, hc'⟩, List.mem_of_getElem? hl'⟩, ⟨e, Or.inr he, hle⟩]
  obtain ⟨q, hq, hqe⟩ := point_mem_plaque_of_mem_legs hl'
  have h1 : 1 < P.depth (N.strand l 1).1 := by
    rw [show (N.strand l 1).1 = N.plaque c' q from hqe.symm]
    rcases h.settled.coupon_cases c' with ho | ⟨-, -, b, hb⟩
    · rcases hk' with ⟨b, hb⟩ | he
      · exact absurd hb (h.settled.not_fragment ⟨c', ho⟩ b).2
      · obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c'
        obtain rfl : j = Sum.inl ⟨c', ho⟩ := hj' ho
        exact (h.starred.star ⟨c', ho⟩).deep (Or.inr he) _ (hj q hq).1
    · exact h.settled.disc_deep b _ ((W b).openPart_subset_carrier (hb (mem_image_of_mem _ hq)))
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one
    (P.continuous_depth.comp_continuousOn (N.continuousOn_fst_strand l)) ⟨hd.le, h1.le⟩
  have := h.settled.shifted.2.1 l (h.starred.endsAsModule_of_depth h.settled h.legs R hu hu') 0 hs
  linarith

omit Z in
/-- The field of a boundary insertion lies over it on the line. -/
theorem exists_field (b : X.Bdry) :
    ∃ c, P.push (X.bdryPt b) ∈ N.plaque c '' RibbonGraphB.unitSquare ∧
      ∀ c', N.kind c' = .boundaryField b ↔ c' = c := by
  obtain ⟨c, hc, huniq⟩ := h.settled.boundaryField b
  obtain ⟨h1, h2⟩ := P.push_boundary _ (X.bdryPt_boundary b)
  rcases h.settled.shifted.2.2.2.1 b (P.push (X.bdryPt b)) ⟨h1.le, h2⟩ with
    ⟨l, hl, s, hs, e⟩ | ⟨c', hc', hq⟩
  · have e' : (N.strand l s).1 = P.push (X.bdryPt b) := e
    linarith [((h.legs.line b l hl).2 s hs).1, e' ▸ h1]
  · exact ⟨c, huniq c' hc' ▸ hq, fun c'' => ⟨huniq c'', fun e => e ▸ hc⟩⟩

omit Z in
/-- Around an insertion a radius of the smaller disc misses the net and, outside the zone, the
network. -/
theorem exists_straightCut (b : X.Bulk) :
    ∃ t : ℝ, (∀ ρ ∈ Ioc 0 (hS.disc (Sum.inr b)).radius,
        (W b).coord.symm (Net.polar (W b).centre ρ t) ∉ R.net P) ∧
      ∀ ρ ∈ Icc (r b) (hS.disc (Sum.inr b)).radius,
        P.push ((W b).coord.symm (Net.polar (W b).centre ρ t)) ∉ N.trace := by
  obtain ⟨t, ht⟩ := h.exit.gap b
  have hin : (W b).radius < (W b).centre 0 := (R.hasRays (Sum.inr b)).interior
  have hsz : (hS.disc (Sum.inr b)).radius ≤ (W b).radius := (hS.lt_radius (Sum.inr b)).le
  have hpt : ∀ ρ ∈ Icc 0 (W b).radius, (W b).coord.symm (Net.polar (W b).centre ρ t) ∈ (W b).carrier ∧
      (W b).coord ((W b).coord.symm (Net.polar (W b).centre ρ t)) = Net.polar (W b).centre ρ t :=
    fun ρ hρ => by
      have hb : Net.polar (W b).centre ρ t ∈ closedBall (W b).centre (W b).radius := by
        rw [mem_closedBall, Net.dist_polar, abs_of_nonneg hρ.1]; exact hρ.2
      have hu : Net.polar (W b).centre ρ t ∈ Net.upper := by
        have h1 := PiLp.dist_apply_le (p := 2) (Net.polar (W b).centre ρ t) (W b).centre 0
        rw [Real.dist_eq] at h1
        show 0 ≤ Net.polar (W b).centre ρ t 0
        linarith [(abs_le.1 (h1.trans (mem_closedBall.1 hb))).1]
      refine ⟨?_, (W b).coord.right_inv ((W b).mem_target hb hu)⟩
      rw [(W b).carrier_eq_image]
      exact mem_image_of_mem _ ⟨hb, hu⟩
  refine ⟨t, fun ρ hρ hG => ?_, fun ρ hρ => ?_⟩
  · have hρ' : ρ ∈ Icc 0 (W b).radius := ⟨hρ.1.le, hρ.2.trans hsz⟩
    obtain ⟨h1, h2⟩ := hpt ρ hρ'
    have hm : P.push ((W b).coord.symm (Net.polar (W b).centre ρ t)) ∈
        N.starred (centreDisc U) R.angle := hG
    rw [h.push_self h1] at hm
    have hm' := ((R.hasRays (Sum.inr b)).mem_starSet_iff h1).1
      ((starred_inter_carrier R.hasRays h.disjoint_centreDisc (Sum.inr b)).le ⟨hm, h1⟩)
    rw [show (centreDisc U (Sum.inr b)) = W b from rfl, h2,
      Net.polar_mem_rays_iff hρ.1] at hm'
    obtain ⟨-, j, m, hj⟩ := hm'
    -- so the radius would meet the network on the circle
    obtain ⟨h3, h4⟩ := hpt (W b).radius ⟨(W b).radius_pos.le, le_rfl⟩
    refine ht (W b).radius ⟨(h.exit.bound b).2.le, le_rfl⟩
      (((R.hasRays (Sum.inr b)).trace_iff _ h3 ?_).2 ⟨j, ?_⟩)
    · show R.core (Sum.inr b) ≤ dist ((W b).coord _) (W b).centre
      rw [h4, Net.dist_polar, abs_of_pos (W b).radius_pos]
      exact (R.hasRays (Sum.inr b)).lt.le
    · show (W b).coord _ = Net.polar (W b).centre (dist ((W b).coord _) (W b).centre) _
      rw [h4, Net.dist_polar, abs_of_pos (W b).radius_pos]
      have hd : Net.dir (R.angle (Sum.inr b) j (R.core (Sum.inr b))) = Net.dir t := by
        rw [Net.dir_eq_dir_iff]
        exact ⟨m, by rw [← R.constant _ (fun _ e => absurd e Sum.inr_ne_inl) j ρ]; linarith⟩
      simp only [Net.polar, hd]
  · have hρ' : ρ ∈ Icc 0 (W b).radius := ⟨(h.exit.bound b).1.le.trans hρ.1, hρ.2.trans hsz⟩
    rw [h.push_self (hpt ρ hρ').1]
    exact ht ρ ⟨hρ.1, hρ.2.trans hsz⟩

variable (hR : R.Fits r)
include hR

omit hR in
/-- The image of a small disc without the zones. -/
theorem push_image_sdiff (c : {c // N.IsOuterCoupon W c}) :
    P.push '' ((Z.disc (Sum.inl c)).carrier \ ⋃ b, (P.zone b).openPart) =
      P.push '' (Z.disc (Sum.inl c)).carrier := by
  refine congrArg (P.push '' ·) (sdiff_eq_left.2 (disjoint_left.2 fun x hx hz => ?_))
  obtain ⟨b, hb⟩ := mem_iUnion.1 hz
  have hxW := h.zone_subset b ((P.zone b).openPart_subset_carrier hb)
  have hxU := ((mem_push_image_carrier Z).1 (mem_image_of_mem P.push hx)).1
  rw [h.push_self hxW] at hxU
  exact disjoint_left.1 (h.starred.apart c b)
    ((U c).within_subset_carrier (hS.lt_radius (Sum.inl c)).le hxU) hxW

/-- **The network is drawn along its net.** -/
theorem isDrawnAlong (hagree : Network.AgreeOn D.height N P.ref P.fixedPart) :
    IsDrawnAlong P (R.net P) Z.vertexSet Z.edgeSet Z.discAt N := by
  have hdiv := h.isDivision Z hR
  have hidx : ∀ q ∈ Z.vertexSet ∪ Z.edgeSet, ∃ i, q = (Z.disc i).centrePt ∧
      Z.discAt q = Z.disc i := fun q hq => by
    obtain ⟨i, rfl⟩ := Z.mem_union_iff.1 hq
    exact ⟨i, rfl, h.discAt_centre Z i⟩
  have hbulk : ∀ b, Z.discAt (X.bulkPt b) = hS.disc (Sum.inr b) := fun b => by
    rw [← h.centrePt_bulk Z b, h.discAt_centre Z, Z.bulk b]
  have hmem : ∀ i, (Z.disc i).centrePt ∈ Z.vertexSet ∪ Z.edgeSet := fun i =>
    Z.mem_union_iff.2 ⟨i, rfl⟩
  have hdisj : ∀ {i j : N.Centre W}, i ≠ j → ∀ {x : X.carrier},
      P.push x ∈ (centreDisc U i).within (size i) →
      P.push x ∈ (centreDisc U j).carrier → False := fun {i j} hne {x} h1 h2 =>
    disjoint_left.1 (h.disjoint_centreDisc hne)
      ((centreDisc U _).within_subset_carrier (hS.lt_radius _).le h1) h2
  have hcar : ∀ {i x}, x ∈ (Z.disc i).carrier → P.push x ∈ (centreDisc U i).within (size i) :=
    fun {i x} hx => ((mem_push_image_carrier Z).1 (mem_image_of_mem P.push hx)).1
  have hplaque : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      ∃ p ∈ Z.vertexSet ∪ Z.edgeSet, N.plaque c q ∈ P.reach (Z.discAt p).openPart :=
    fun c hc q hq => ⟨_, hmem (Sum.inl ⟨c, (h.settled.boundary c hc).2⟩),
      by rw [h.discAt_centre Z]; exact h.plaque_mem_reach Z hq⟩
  refine {
    division := hdiv
    centre := ?_, star := ?_, apart := ?_, cuts := ?_, marks_centre := ?_, inner := ?_
    zone_subset := ?_, zone_chart := ?_, zone_rest := ?_, zone_exit := ?_, zone_cut := ?_
    fragment := ?_, column := ?_
    agree := hagree
    planar := h.isPlanarNearBoundary R
    coupon_in_disc := ?_, trace_eq := ?_, trace_near := ?_, outer := ?_, covered := ?_
    connected := ?_, starts := ?_, ends := ?_, interval := ?_, free_end := ?_
    module_forward := fun l hl s hs n hn => h.settled.module_forward hl hs hn
    leg_line := fun b l hl => ⟨(h.legs.line b l hl).1, fun s hs => ((h.legs.line b l hl).2 s hs).2⟩
    leg_depth := fun b l hl s hs => ((h.legs.line b l hl).2 s hs).1
    leg := ?_
    field := h.exists_field
    module_line := h.settled.shifted.2.1 }
  · intro q hq
    obtain ⟨i, rfl, he⟩ := hidx q hq
    rw [he]
  · intro q hq
    obtain ⟨i, rfl, he⟩ := hidx q hq
    exact ⟨_, _, he.symm ▸ (Z.pulled i).star⟩
  · intro q hq q' hq' hne
    obtain ⟨i, rfl, he⟩ := hidx q hq
    obtain ⟨j, rfl, he'⟩ := hidx q' hq'
    rw [he, he']
    refine disjoint_left.2 fun x hx hx' => hdisj (j := j) (fun e => hne (by rw [e])) (hcar hx) ?_
    exact (centreDisc U j).within_subset_carrier (hS.lt_radius j).le (hcar hx')
  · intro q hq
    obtain ⟨i, rfl, he⟩ := hidx q hq
    exact he.symm ▸ (Z.pulled i).cuts
  · intro q hq x hx
    obtain ⟨i, rfl, he⟩ := hidx q hq
    obtain ⟨j, rfl⟩ := Z.mem_union_iff.1 (Or.inl (hdiv.marks hx.1))
    rw [he] at hx
    by_contra hne
    refine hdisj (fun e => hne (mem_singleton_iff.2 (by rw [e]))) (hcar hx.2) ?_
    rw [(Z.pulled j).centre]
    exact (centreDisc U j).openPart_subset_carrier (centreDisc U j).centrePt_mem_openPart
  · intro q hq hqi x hx
    obtain ⟨i, rfl, he⟩ := hidx q hq
    rw [he] at hx
    have hd : 1 < P.depth (P.push x) := by
      have hm := (centreDisc U i).within_subset_carrier (hS.lt_radius i).le (hcar hx)
      rcases i with c | b
      · refine h.one_lt_depth (fun hc => ?_) hm
        have h1 := P.one_lt_depth_push hqi
        rw [(Z.pulled (Sum.inl c)).centre] at h1
        exact h1.ne' (h.depth_centrePt hc)
      · exact h.settled.disc_deep b _ hm
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hd.ne' (P.push_boundary x hb).1
  · intro b
    rw [hbulk, h.zone b]
    exact fun x hx => ⟨hx.1, (mem_closedBall.1 hx.2).trans_lt
      ((hR.zone_le b).trans_lt (hS.core_lt (Sum.inr b)))⟩
  · intro b
    rw [hbulk, h.zone b]
    exact ⟨rfl, rfl⟩
  · intro b x hx
    rw [hbulk] at hx
    exact h.push_self ((W b).carrier_shrink_subset _ _ hx)
  · intro b
    rw [h.zone b]
    exact h.exit.rim b
  · intro b
    obtain ⟨t, htG, htN⟩ := h.exists_straightCut (R := R) (hS := hS) b
    rw [hbulk, h.zone b]
    exact ⟨fun _ => t, contDiffOn_const, fun ρ hρ =>
      ⟨htN ρ hρ, htG ρ ⟨(h.exit.bound b).1.trans_le hρ.1, hρ.2⟩⟩⟩
  · intro b
    obtain ⟨h1, h2, h3⟩ := h.settled.fragment b
    exact ⟨h1, h2, fun c hc => ⟨(h3 c hc).1, h.zone b ▸ h.exit.inner b c hc⟩⟩
  · exact fun b l above hv s hs => h.zone b ▸ h.exit.column b l above hv s hs
  · intro c hc
    rcases h.settled.coupon_cases c with ho | ⟨-, -, b, hb⟩
    · refine ⟨_, hmem (Sum.inl ⟨c, ho⟩), ?_⟩
      rw [h.discAt_centre Z]
      rintro _ ⟨q, hq, rfl⟩
      exact h.plaque_mem_reach Z (c := ⟨c, ho⟩) hq
    · refine ⟨_, hmem (Sum.inr b), ?_⟩
      rw [h.discAt_centre Z]
      rintro _ ⟨q, hq, rfl⟩
      have hm := (W b).openPart_subset_carrier (hb (mem_image_of_mem _ hq))
      exact Or.inl ((mem_push_image_openPart Z).2
        ⟨⟨hm.1, (R.inside (Sum.inr b) c q hq hm).trans (hS.core_lt _)⟩,
          (h.settled.disc_deep b _ hm).le⟩)
  · intro x hx
    refine (mem_starred_eventually Z h.disjoint_centreDisc fun i hi => hx ?_).self_of_nhds.symm
    exact mem_iUnion₂.2 ⟨_, hmem i, (h.discAt_centre Z i).symm ▸ hi⟩
  · intro q hq x hx
    obtain ⟨i, rfl, he⟩ := hidx q hq
    rw [he, (Z.pulled i).rim] at hx
    refine (mem_starred_eventually Z h.disjoint_centreDisc fun j hj => ?_).mono fun y hy => hy.symm
    rw [(Z.pulled j).openPart] at hj
    rcases eq_or_ne i j with rfl | hne
    · exact (mem_ball.1 hj.2).ne (mem_sphere.1 hx.2)
    · exact hdisj hne ((Net.Disc.rim_subset_carrier _) hx)
        ((centreDisc U j).carrier_shrink_subset _ _ ((Net.Disc.openPart_subset_carrier _) hj))
  · intro x h1 h2 hT
    have hline : ∀ c, N.IsLineCoupon c → x ∈ N.plaque c '' RibbonGraphB.unitSquare →
        ∃ q ∈ Z.vertexSet ∪ Z.edgeSet, x ∈ P.reach (Z.discAt q).openPart := by
      rintro c hc ⟨q, hq, rfl⟩
      exact hplaque c hc q hq
    rcases hT with hc | hl
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hc
      refine Or.inr (hline c ?_ (mem_image_of_mem _ hq))
      rcases h.settled.coupon_cases c with ho | ⟨-, -, b, hb⟩
      · by_contra hc
        obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c
        obtain rfl : j = Sum.inl ⟨c, ho⟩ := hj' ho
        exact not_lt.2 h2.le (h.one_lt_depth (c := ⟨c, ho⟩) hc (hj q hq).1)
      · exact absurd h2 (not_lt.2
          (h.settled.disc_deep b _ ((W b).openPart_subset_carrier (hb (mem_image_of_mem _ hq)))).le)
    · obtain ⟨l, s, hs, rfl⟩ := mem_iUnion.1 hl
      rcases h.settled.collar_cases hs h2.le with h' | ⟨b, h'⟩ | ⟨c, hc, e, hle, rfl⟩
      · linarith [h.settled.shifted.2.1 l h' s hs]
      · exact Or.inl ⟨b, ((h.legs.line b l h').2 s hs).2⟩
      · exact Or.inr (hline c hc (point_mem_plaque_of_mem_legs hle))
  · intro x hx
    rcases h.settled.shifted.1 x hx with ⟨l, -, s, hs, e⟩ | ⟨c, -, hq⟩
    · exact Or.inr (mem_iUnion.2 ⟨l, s, hs, e⟩)
    · exact Or.inl (mem_iUnion.2 ⟨c, hq⟩)
  · intro q hq
    obtain ⟨i, rfl, he⟩ := hidx q hq
    rw [he]
    rcases i with c | b
    · rw [h.push_image_sdiff Z c]
      exact h.isPreconnected_coupon Z c
    · exact h.isPreconnected_bulk Z hR b
  · rintro _ ⟨i, hi, rfl⟩ l s hs - hin hd v hv hvs
    rw [h.discAt_centre Z] at hin ⊢
    exact h.starts_mem_reach Z hR hi hs (image_mono sdiff_subset hin) hd hv hvs
  · rintro _ ⟨c, hc, rfl⟩ l s hs hin v hv hvs
    rw [h.discAt_centre Z] at hin ⊢
    exact h.ends_mem_push Z hc hs hin hv hvs
  · intro q hq l
    obtain ⟨i, rfl, he⟩ := hidx q hq
    rw [he]
    refine ⟨fun a ha b hb x hx => ⟨⟨ha.1.1.trans hx.1, hx.2.trans hb.1.2⟩, fun hin => ?_⟩⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans hx.1, hx.2.trans hb.1.2⟩
    rcases h.mem_reach_or Z hR i hx01 hin with hh | hh
    exacts [ha.2 (hh a ⟨ha.1.1, hx.1⟩), hb.2 (hh b ⟨hx.2, hb.1.2⟩)]
  · rintro ⟨l, e⟩ hfree
    obtain ⟨rfl, ⟨b, above, hv⟩ | ⟨b, hb⟩⟩ := (h.settled.free l e).1 hfree
    · exact Or.inr (mem_iUnion.2 ⟨b, h.zone b ▸
        h.exit.column b l above hv _ ⟨le_rfl, zero_le_one⟩⟩)
    · refine Or.inl ?_
      show P.depth (N.strand l 0).1 < 1 / 2
      rw [(h.settled.leg b l hb).1, (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      norm_num
  · intro b
    obtain ⟨c, hc, -⟩ := h.settled.boundaryField b
    obtain ⟨⟨bot, top, hl, hbot, -, -⟩, -⟩ := h.settled.boundary c (Or.inl ⟨b, hc⟩)
    rw [hc] at hbot
    match bot, hl, hbot with
    | [m, u], hl, _ =>
      have hu : N.IsBoundaryLeg b u := ⟨c, hc, by rw [hl.1]; rfl⟩
      exact ⟨u, hu, (h.settled.leg b u hu).1⟩
    | [], _, hbot => simp [CouponKind.bottom] at hbot
    | [_], _, hbot => simp [CouponKind.bottom] at hbot
    | _ :: _ :: _ :: _, _, hbot => simp [CouponKind.bottom] at hbot

omit Z hR hS R size in
/-- **The drawing of a normal network.** -/
theorem exists_drawn (hagree : Network.AgreeOn D.height N P.ref P.fixedPart) :
    ∃ (G V E : Set X.carrier) (disc : X.carrier → Net.Disc X.carrier),
      Net.IsNet G ∧ markSet X ⊆ G ∧
      (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) ∧
      IsDrawnAlong P G V E disc N ∧ P.IsTidy N ∧ P.HasStraightCuts G disc N := by
  obtain ⟨R, hR⟩ := h.exists_rayData
  obtain ⟨size, hS⟩ := h.exists_sizing (R := R)
  obtain ⟨Z⟩ := h.nonempty_pulledDiscs (hS := hS)
  have hd := h.isDrawnAlong Z hR hagree
  refine ⟨_, _, _, _, h.isNet hR, fun x hx => hd.division.subset (hd.division.marks hx),
    fun x hx => h.faces hx, hd, h.isTidy, fun b => ?_⟩
  rw [show Z.discAt (X.bulkPt b) = hS.disc (Sum.inr b) by
    rw [← h.centrePt_bulk Z b, h.discAt_centre Z, Z.bulk b], h.zone b]
  exact h.exists_straightCut b

end IsNormal

end DefectTQFT.FRS.Network

end
