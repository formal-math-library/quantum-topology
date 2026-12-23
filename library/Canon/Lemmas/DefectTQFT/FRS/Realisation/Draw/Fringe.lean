/-
A drawn network is simple in thin fringes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Exists
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.RimCrossing

/-!
# Fringes of drawn networks

Around the fixed part of a model every drawn network is simple: in a thin band above depth `1 / 2`
it consists of the ribbons of boundary fields on their lines, in thin rings around the zones of
one graph over the radius at most.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.leg_end`: the ribbons of boundary fields end below the line.
* `DefectTQFT.FRS.IsDrawnAlong.exists_isFringe`: thin fringes exist.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

/-- Thin enough is different from a given width. -/
theorem eventually_ne_nhdsGT (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ a := by
  rcases le_or_gt a 0 with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (h.trans_lt hε).ne'
  · filter_upwards [Ioo_mem_nhdsGT h] with ε hε using hε.2.ne

/-- Twice a small width is a small width. -/
theorem tendsto_two_mul_nhdsGT :
    Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε using
      show (0 : ℝ) < 2 * ε from mul_pos two_pos hε

namespace IsDrawnAlong

variable (hK : IsDrawnAlong P G V E disc K)
include hK

/-- A coupon lies in a zone, or deeper than `1 / 2` away from all zones. -/
theorem coupon_zone_cases (c : Fin K.graph.coupons) :
    K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones ∨
      ∀ q ∈ RibbonGraphB.unitSquare, 1 / 2 < P.depth (K.plaque c q) ∧
        ∀ b, K.plaque c q ∉ (P.zone b).carrier := by
  refine or_iff_not_imp_left.2 fun hc q hq => ⟨hK.half_lt_depth_coupon hc hq, fun b hb => hc ?_⟩
  have hmem : ∀ y ∈ K.plaque c '' RibbonGraphB.unitSquare, ∀ b, y ∈ (P.zone b).carrier →
      y ∈ (P.zone b).openPart := by
    rintro _ ⟨p, hp, rfl⟩ b' h
    rw [← (P.zone b').openPart_union_rim] at h
    exact h.resolve_right fun h' => hK.plaque_ne_of_mem_rim h' c hp rfl
  refine ((isPreconnected_Icc.prod isPreconnected_Icc).image _
    (K.plaque_contMDiffOn c).continuousOn).subset_left_of_subset_union
    (v := (⋃ b, (P.zone b).carrier)ᶜ) (isOpen_iUnion fun b => (P.zone b).isOpen_openPart)
    (isClosed_iUnion_of_finite fun b => (P.zone b).isClosed_carrier).isOpen_compl
    (disjoint_compl_right.mono_left (iUnion_mono fun b => (P.zone b).openPart_subset_carrier))
    (fun y hy => ?_)
    ⟨_, mem_image_of_mem _ hq, mem_iUnion.2 ⟨b, hmem _ (mem_image_of_mem _ hq) b hb⟩⟩
  by_cases h : y ∈ ⋃ b, (P.zone b).carrier
  · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
    exact Or.inl (mem_iUnion.2 ⟨b', hmem y hy b' hb'⟩)
  · exact Or.inr h

/-- **The ribbons of boundary fields end below the line, at coupons deeper than `1 / 2`.** -/
theorem leg_end {b : X.Bdry} {r : Fin K.graph.ribbons} (hb : K.IsBoundaryLeg b r) :
    1 / 2 < P.depth (K.strand r 1).1 ∧ P.depth (K.strand r 1).1 < 1 ∧
      K.colouring.ribbon r = X.bdryColour b := by
  have h1 := hK.leg_depth b r hb 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨c, hkind, hget⟩ := hb
  have hleg : (r, true) ∈ K.graph.legs c false := List.mem_of_getElem? hget
  obtain ⟨xs, -, hxs, hf⟩ := K.legs_attached c false
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hleg
  have hat := (hf.get hi (hf.length_eq ▸ hi))
  simp only [List.get_eq_getElem, hri] at hat
  have he : (K.strand r 1).1 = K.plaque c (xs[i]'(hf.length_eq ▸ hi), RibbonGraphB.level false) :=
    congrArg Prod.fst (show K.strand r 1 = _ from hat.1)
  have hq : ((xs[i]'(hf.length_eq ▸ hi)), RibbonGraphB.level false) ∈ RibbonGraphB.unitSquare :=
    ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), by simp [RibbonGraphB.level]⟩
  have hc : ¬ K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones := fun hsub => by
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub (mem_image_of_mem _ hq))
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b').openPart_subset_carrier hb'),
      congrArg P.depth he]
  have h2 : 1 / 2 < P.depth (K.strand r 1).1 := he ▸ hK.half_lt_depth_coupon hc hq
  have hz : (K.strand r 1).1 ∉ P.zones := fun hz => by
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b').openPart_subset_carrier hb')]
  refine ⟨h2, h1, ?_⟩
  rcases hK.planar.coupon c _ hq (he ▸ P.mem_reach_compl_zones h2.le hz) with
    ⟨-, hd⟩ | ⟨hfan | hfield, -⟩
  · linarith [hd _ hq, congrArg P.depth he]
  · obtain ⟨y, hy, -⟩ := hfan
    rw [hkind] at hy
    simp at hy
  · obtain ⟨b', hb', bot, top, ⟨hbot, -⟩, hcol, -⟩ := hfield
    obtain rfl : b = b' := by rw [hkind] at hb'; simpa using hb'
    rw [hbot, List.getElem?_map] at hget
    obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hget
    obtain rfl : r' = r := congrArg Prod.fst e
    have h3 := congrArg (fun l : List C => l[1]?) hcol
    simp only [List.getElem?_map, hr', hkind, CouponKind.bottom] at h3
    simpa using h3

/-- The velocity along the line of a boundary field is upwards. -/
theorem derivWithin_depth_leg_pos {b : X.Bdry} {r : Fin K.graph.ribbons}
    (hb : K.IsBoundaryLeg b r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1)
    (hd : 1 / 2 ≤ P.depth (K.strand r s).1) (hd1 : P.depth (K.strand r s).1 < 1) :
    0 < derivWithin (fun s => P.depth (K.strand r s).1) (Icc 0 1) s := by
  obtain ⟨hmono, hproj⟩ := hK.leg_line b r hb
  have hflat : ∀ u ∈ Icc s 1, (K.strand r u).2 = 0 := fun u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    exact (hK.slice_framing hu' (hd.trans (hmono.monotoneOn hs hu' hu.1))
      (P.notMem_zones_of_depth_lt (hK.leg_depth b r hb u hu'))).1
  have hfreq : ∃ᶠ u in 𝓝[Icc 0 1 \ {s}] s, (K.strand r u).2 = 0 := by
    have hev : ∀ᶠ u in 𝓝[>] s, (K.strand r u).2 = 0 := by
      filter_upwards [Ioc_mem_nhdsGT hs1] with u hu using hflat u (Ioc_subset_Icc_self hu)
    refine hev.frequently.filter_mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    filter_upwards [Ioc_mem_nhdsGT hs1] with u hu
    exact ⟨⟨hs.1.trans hu.1.le, hu.2⟩, hu.1.ne'⟩
  have hne := K.mfderivWithin_fst_strand_ne_zero r hs (hflat s (left_mem_Icc.2 hs1.le)) hfreq
  have huniq := uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs
  have hx := ((K.contMDiffOn_fst_strand r s hs).mdifferentiableWithinAt
    (n := ∞) (by simp)).hasMFDerivWithinAt
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (K.strand r u).1) (Icc 0 1) s with hL
  have h2 := ((P.isCollar.2.1 _ hd1.le).mdifferentiableAt (by simp)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt s hx
  have hπ : mfderiv (𝓡∂ 2) (𝓡∂ 2) P.proj (K.strand r s).1 (L 1) = 0 := by
    have hconst : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (P.proj ∘ fun u => (K.strand r u).1) (Icc 0 1) s 0 :=
      (hasMFDerivWithinAt_const (X.bdryPt b) _ s).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun u hu => hproj u hu) (hproj s hs)
    exact DFunLike.congr_fun ((h2.mfderivWithin huniq.uniqueMDiffWithinAt).symm.trans
      (hconst.mfderivWithin huniq.uniqueMDiffWithinAt)) (1 : ℝ)
  let Dd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (K.strand r s).1
  have h1 : HasFDerivWithinAt (fun u => P.depth (K.strand r u).1) (Dd.comp L) (Icc 0 1) s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((P.isCollar.1.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt
        s hx)
  rw [h1.hasDerivWithinAt.derivWithin huniq]
  refine lt_of_le_of_ne ?_ fun e => hne (P.isCollar.2.2.2.1 _ hd1.le (L 1) e.symm hπ)
  rw [← h1.hasDerivWithinAt.derivWithin huniq]
  exact hmono.monotoneOn.derivWithin_nonneg

/-- **Thin fringes exist.** -/
theorem exists_isFringe : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, IsFringe P K ε := by
  classical
  suffices h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsFringe P K ε by
    obtain ⟨u, hu, husub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
    exact ⟨u, hu, husub⟩
  have h2 := tendsto_two_mul_nhdsGT
  -- the conditions on the width
  have hdeep : ∀ b, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      closedBall (P.zone b).centre ((P.zone b).radius + 2 * ε) ⊆ (P.zone b).coord.target ∧
      P.ring b (Iic ((P.zone b).radius + 2 * ε)) ⊆
        {x | 1 < P.depth x} ∩ (𝓡∂ 2).interior X.carrier := fun b =>
    h2.eventually (P.eventually_ring b
      ((isOpen_lt continuous_const P.continuous_depth).inter
        ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)))
      fun x hx => ⟨P.one_lt_depth_of_mem_zone hx, P.zone_interior b hx⟩)
  have hapart : ∀ p : X.Bulk × X.Bulk, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 →
      Disjoint (P.ring p.1 (Iic ((P.zone p.1).radius + 2 * ε)))
        (P.ring p.2 (Iic ((P.zone p.2).radius + 2 * ε))) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun ε h => absurd hp h
    obtain ⟨U, U', hU, hU', hsub, hsub', hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (P.zone p.1).isCompact_carrier (P.zone p.2).isCompact_carrier (P.zone_disjoint _ _ hp)
    filter_upwards [h2.eventually (P.eventually_ring p.1 hU hsub),
      h2.eventually (P.eventually_ring p.2 hU' hsub')] with ε h h' _ using hd.mono h.2 h'.2
  have hcoupon : ∀ c, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones ∨
        ∀ q ∈ RibbonGraphB.unitSquare, 1 / 2 + 2 * ε < P.depth (K.plaque c q) ∧
          ∀ b, K.plaque c q ∉ P.ring b (Iic ((P.zone b).radius + 2 * ε)) := by
    intro c
    rcases hK.coupon_zone_cases c with h | h
    · exact Eventually.of_forall fun ε => Or.inl h
    have hcpt : IsCompact (K.plaque c '' RibbonGraphB.unitSquare) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (K.plaque_contMDiffOn c).continuousOn
    obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hmin⟩ := hcpt.exists_isMinOn
      ⟨_, mem_image_of_mem _ (show ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare by
        simp [RibbonGraphB.unitSquare])⟩ P.continuous_depth.continuousOn
    have hring : ∀ b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ RibbonGraphB.unitSquare,
        K.plaque c q ∉ P.ring b (Iic ((P.zone b).radius + 2 * ε)) := fun b => by
      filter_upwards [h2.eventually (P.eventually_ring b hcpt.isClosed.isOpen_compl
        fun x hx ⟨q, hq, e⟩ => (h q hq).2 b (e ▸ hx))] with ε hε q hq hm
      exact hε.2 hm (mem_image_of_mem _ hq)
    filter_upwards [h2.eventually (Ioo_mem_nhdsGT (sub_pos.2 (h q₀ hq₀).1)),
      eventually_all.2 hring] with ε hε hε'
    exact Or.inr fun q hq =>
      ⟨by linarith [hε.2, show P.depth (K.plaque c q₀) ≤ P.depth (K.plaque c q) from
        hmin (mem_image_of_mem _ hq)], fun b => hε' b q hq⟩
  have hend : ∀ p : Fin K.graph.ribbons × Bool, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P.depth (K.strand p.1 (RibbonGraphB.level p.2)).1 ≠ 1 / 2 + ε ∧
      ∀ b, dist ((P.zone b).coord (K.strand p.1 (RibbonGraphB.level p.2)).1) (P.zone b).centre ≠
        (P.zone b).radius + ε := fun p => by
    refine Filter.Eventually.and ?_ (eventually_all.2 fun b => ?_)
    · filter_upwards [eventually_ne_nhdsGT
        (P.depth (K.strand p.1 (RibbonGraphB.level p.2)).1 - 1 / 2)] with ε hε e
      exact hε (by linarith)
    · filter_upwards [eventually_ne_nhdsGT (dist ((P.zone b).coord
        (K.strand p.1 (RibbonGraphB.level p.2)).1) (P.zone b).centre - (P.zone b).radius)]
        with ε hε e
      exact hε (by linarith)
  have hlegend : ∀ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, K.IsBoundaryLeg b r →
      (∃ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 < 1) →
        1 / 2 + 2 * ε < P.depth (K.strand r 1).1 := by
    intro r
    by_cases h : 1 / 2 < P.depth (K.strand r 1).1
    · filter_upwards [h2.eventually (Ioo_mem_nhdsGT (sub_pos.2 h))] with ε hε b _ _
      linarith [hε.2]
    · exact Eventually.of_forall fun ε b hb ⟨s, hs, hd⟩ => absurd (hK.leg_end hb).1 h
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_all.2 hdeep, eventually_all.2 hapart, eventually_all.2 hcoupon,
    eventually_all.2 hend, eventually_all.2 hlegend,
    eventually_all.2 fun b => h2.eventually (hK.eventually_exit b)]
    with ε hpos hsmall hdeep hapart hcoupon hend hlegend hexit
  replace hpos : 0 < ε := hpos
  have htarget : ∀ b, closedBall (P.zone b).centre ((P.zone b).radius + ε) ⊆
      (P.zone b).coord.target := fun b =>
    (closedBall_subset_closedBall (by linarith)).trans (hdeep b).1
  have hzones : P.zones ⊆ P.inside ε := iUnion_subset fun b x hx =>
    Or.inr (mem_iUnion.2 ⟨b, hx.1, show dist _ _ < _ by linarith [mem_ball.1 hx.2]⟩)
  have hringZ : ∀ {b y}, y ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)) →
      (P.zone b).radius ≤ dist ((P.zone b).coord y) (P.zone b).centre → y ∉ P.zones := by
    intro b y hy hd hz
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
    rcases eq_or_ne b' b with rfl | hne
    · exact not_lt.2 hd (mem_ball.1 hb'.2)
    · exact disjoint_left.1 (hapart (b', b) hne)
        ⟨hb'.1, show dist _ _ ≤ _ by linarith [mem_ball.1 hb'.2]⟩ hy
  -- ribbons in the band
  have hband : ∀ {r}, ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (K.strand r s).1 →
      P.depth (K.strand r s).1 ≤ 1 / 2 + 2 * ε → ∃ b, K.IsBoundaryLeg b r ∧
        P.proj (K.strand r s).1 = X.bdryPt b ∧ s < 1 := by
    intro r s hs h h'
    have hlt : P.depth (K.strand r s).1 < 1 := by linarith [hsmall.2]
    obtain ⟨b, hb, hp⟩ := hK.strand_leg hs h hlt
    refine ⟨b, hb, hp, lt_of_le_of_ne hs.2 fun e => ?_⟩
    have := hlegend r b hb ⟨s, hs, hlt⟩
    rw [e] at h'
    linarith
  have hringT : ∀ b, ∀ y ∈ P.ring b {(P.zone b).radius + ε},
      ∀ y' ∈ P.ring b {(P.zone b).radius + ε}, y ∈ K.trace → y' ∈ K.trace → y = y' := by
    intro b y hy y' hy' hyT hyT'
    have hI : (P.zone b).radius + ε ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε) :=
      ⟨by linarith, by linarith⟩
    rcases hexit b with h | ⟨φ, dir, -, -, htr, -⟩
    · exact absurd ⟨hy.1, show dist _ _ ∈ Icc _ _ from
        (show dist _ _ = _ from hy.2) ▸ hI⟩ (disjoint_left.1 h hyT)
    have key : ∀ z ∈ P.ring b {(P.zone b).radius + ε}, z ∈ K.trace →
        z = (P.zone b).coord.symm (Net.polar (P.zone b).centre ((P.zone b).radius + ε)
          (φ ((P.zone b).radius + ε))) := by
      intro z hz hzT
      obtain ⟨ρ, hρ, e⟩ := (Set.ext_iff.1 htr z).1
        ⟨hzT, hz.1, show dist _ _ ∈ Icc _ _ from (show dist _ _ = _ from hz.2) ▸ hI⟩
      have hd : dist ((P.zone b).coord z) (P.zone b).centre = ρ := by
        have hρ0 : 0 ≤ ρ := (P.zone b).radius_pos.le.trans hρ.1
        rw [← e, (P.zone b).coord.right_inv ((hdeep b).1 (by
          rw [mem_closedBall, Net.dist_polar, abs_of_nonneg hρ0]; exact hρ.2)),
          Net.dist_polar, abs_of_nonneg hρ0]
      rw [← e, show ρ = (P.zone b).radius + ε from hd.symm.trans hz.2]
    rw [key y hy hyT, key y' hy' hyT']
  have hringflat : ∀ b r, ∀ s ∈ Icc (0 : ℝ) 1,
      (K.strand r s).1 ∈ P.ring b {(P.zone b).radius + ε} → (K.strand r s).2 = 0 := by
    intro b r s hs hy
    have hd : dist ((P.zone b).coord (K.strand r s).1) (P.zone b).centre =
        (P.zone b).radius + ε := hy.2
    have hI : (K.strand r s).1 ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)) :=
      ⟨hy.1, show dist _ _ ≤ _ by linarith⟩
    have h1 : 1 < P.depth (K.strand r s).1 := ((hdeep b).2 hI).1
    exact (hK.slice_framing hs (by linarith) (hringZ hI (by linarith))).1
  have hinterval : ∀ r, OrdConnected (K.outsideTimes (P.inside ε) r) := by
    refine fun r => ⟨fun a ha c hc u hu => ⟨⟨ha.1.1.trans hu.1, hu.2.trans hc.1.2⟩, fun hin => ?_⟩⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans hu.1, hu.2.trans hc.1.2⟩
    have hau : Icc a u ⊆ Icc 0 1 := Icc_subset_Icc ha.1.1 hu01.2
    have huc : Icc u c ⊆ Icc 0 1 := Icc_subset_Icc hu01.1 hc.1.2
    have hxc := K.continuousOn_fst_strand r
    rcases hin with hdu | hring
    · replace hdu : P.depth (K.strand r u).1 < 1 / 2 + ε := hdu
      have hdc := P.continuous_depth.comp_continuousOn hxc
      have hda : 1 / 2 + ε ≤ P.depth (K.strand r a).1 := not_lt.1 fun h => ha.2 (Or.inl h)
      have hdc' : 1 / 2 + ε ≤ P.depth (K.strand r c).1 := not_lt.1 fun h => hc.2 (Or.inl h)
      obtain ⟨v, hv, hdv⟩ := intermediate_value_Icc' hu.1 (hdc.mono hau) ⟨hdu.le, hda⟩
      obtain ⟨v', hv', hdv'⟩ := intermediate_value_Icc hu.2 (hdc.mono huc) ⟨hdu.le, hdc'⟩
      replace hdv : P.depth (K.strand r v).1 = 1 / 2 + ε := hdv
      replace hdv' : P.depth (K.strand r v').1 = 1 / 2 + ε := hdv'
      obtain ⟨b, hb, -, -⟩ := hband (r := r) v (hau hv) (by linarith) (by linarith)
      have heq : v = v' := (hK.leg_line b r hb).1.injOn (hau hv) (huc hv') (hdv.trans hdv'.symm)
      rw [show u = v from le_antisymm (heq ▸ hv'.1) hv.2] at hdu
      linarith
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hring
      have hOd : ∀ y, y ∉ P.inside ε → y ∉ P.ring b (Iio ((P.zone b).radius + ε)) :=
        fun y hy h => hy (Or.inr (mem_iUnion.2 ⟨b, h⟩))
      have hmeet : ∀ {p q : ℝ}, Icc p q ⊆ Icc 0 1 → u ∈ Icc p q →
          (∃ e ∈ Icc p q, (K.strand r e).1 ∉ P.inside ε) →
          ∃ v ∈ Icc p q, (K.strand r v).1 ∈ P.ring b {(P.zone b).radius + ε} := by
        rintro p q hpq hupq ⟨e, he, heO⟩
        by_contra hno
        push Not at hno
        have hsub := (isPreconnected_Icc.image _ (hxc.mono hpq)).subset_left_of_subset_union
          (v := (P.ring b (Iic ((P.zone b).radius + ε)))ᶜ) (P.isOpen_ring isOpen_Iio)
          (P.isCompact_ring_Iic (htarget b)).isClosed.isOpen_compl
          (disjoint_compl_right.mono_left (P.ring_mono Iio_subset_Iic_self))
          (by
            rintro _ ⟨v, hv, rfl⟩
            by_cases hm : (K.strand r v).1 ∈ P.ring b (Iic ((P.zone b).radius + ε))
            · exact Or.inl ⟨hm.1, lt_of_le_of_ne hm.2 fun h => hno v hv ⟨hm.1, h⟩⟩
            · exact Or.inr hm)
          ⟨_, mem_image_of_mem _ hupq, hb⟩
        exact hOd _ heO (hsub (mem_image_of_mem _ he))
      obtain ⟨v, hv, hvS⟩ := hmeet hau (right_mem_Icc.2 hu.1) ⟨a, left_mem_Icc.2 hu.1, ha.2⟩
      obtain ⟨v', hv', hvS'⟩ := hmeet huc (left_mem_Icc.2 hu.2) ⟨c, right_mem_Icc.2 hu.2, hc.2⟩
      have heq := (K.strand_injective r r v (hau hv) v' (huc hv') (Prod.ext
        (hringT b _ hvS _ hvS' (Or.inr (mem_iUnion.2 ⟨r, v, hau hv, rfl⟩))
          (Or.inr (mem_iUnion.2 ⟨r, v', huc hv', rfl⟩)))
        ((hringflat b r v (hau hv) hvS).trans (hringflat b r v' (huc hv') hvS').symm))).2
      rw [show v = u from le_antisymm hv.2 (heq ▸ hv'.1)] at hvS
      exact (show dist _ _ < _ from hb.2).ne hvS.2
  have hnontrivial : ∀ r, (K.outsideTimes (P.inside ε) r).Nonempty →
      (K.outsideTimes (P.inside ε) r).Nontrivial := by
    intro r ⟨α, hα⟩
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    by_cases hfr : (K.strand r α).1 ∈ frontier (P.inside ε)
    swap
    · have hcl : (K.strand r α).1 ∈ (closure (P.inside ε))ᶜ := fun h =>
        hfr ((P.isOpen_inside ε).frontier_eq ▸ ⟨h, hα.2⟩)
      have hev : ∀ᶠ v in 𝓝[Icc 0 1] α, v ∈ K.outsideTimes (P.inside ε) r := by
        filter_upwards [self_mem_nhdsWithin, (K.continuousOn_fst_strand r α hα.1).eventually_mem
          (isClosed_closure.isOpen_compl.mem_nhds hcl)] with v hv hv'
        exact ⟨hv, fun h => hv' (subset_closure h)⟩
      rcases lt_or_eq_of_le hα.1.2 with h1 | h1
      · obtain ⟨v, hv, hvα⟩ := ((hev.filter_mono (nhdsWithin_le_of_mem (show Icc 0 1 ∈ 𝓝[>] α from
          mem_of_superset (Ioc_mem_nhdsGT h1) fun v hv => ⟨hα.1.1.trans hv.1.le, hv.2⟩))).and
            (self_mem_nhdsWithin : Ioi α ∈ 𝓝[>] α)).exists
        exact (mem_Ioi.1 hvα).ne' (hsub hv hα)
      · obtain ⟨v, hv, hvα⟩ := ((hev.filter_mono (nhdsWithin_le_of_mem (show Icc 0 1 ∈ 𝓝[<] α from
          mem_of_superset (Ico_mem_nhdsLT (show (0 : ℝ) < α by rw [h1]; norm_num))
            fun v hv => ⟨hv.1, hv.2.le.trans hα.1.2⟩))).and
            (self_mem_nhdsWithin : Iio α ∈ 𝓝[<] α)).exists
        exact (mem_Iio.1 hvα).ne (hsub hv hα)
    rcases P.frontier_inside_subset htarget hfr with hd | hd
    · replace hd : P.depth (K.strand r α).1 = 1 / 2 + ε := hd
      obtain ⟨b, hb, -, hα1⟩ := hband (r := r) α hα.1 (by linarith) (by linarith)
      have hlt : P.depth (K.strand r α).1 < 1 := by linarith [hsmall.2]
      have h1 := hlegend r b hb ⟨α, hα.1, hlt⟩
      refine hα1.ne' (hsub ⟨right_mem_Icc.2 zero_le_one, ?_⟩ hα)
      rintro (h | h)
      · replace h : P.depth (K.strand r 1).1 < 1 / 2 + ε := h
        linarith
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
        have h2 : 1 < P.depth (K.strand r 1).1 := ((hdeep b').2
          ⟨hb'.1, show dist _ _ ≤ _ by linarith [show dist _ _ < _ from hb'.2]⟩).1
        linarith [(hK.leg_end hb).2.1]
    obtain ⟨b, hb⟩ := mem_iUnion.1 hd
    have hd : dist ((P.zone b).coord (K.strand r α).1) (P.zone b).centre =
        (P.zone b).radius + ε := hb.2
    have hI : (K.strand r α).1 ∈ P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) :=
      ⟨hb.1, show dist _ _ ∈ Icc _ _ by constructor <;> linarith⟩
    rcases hexit b with h | ⟨φ, dir, hdir, -, -, hrib⟩
    · exact disjoint_left.1 h (Or.inr (mem_iUnion.2 ⟨r, α, hα.1, rfl⟩)) hI
    obtain ⟨-, -, -, hα01, hder⟩ := hrib r α hα.1 hI
    set R : ℝ → ℝ := fun v => dist ((P.zone b).coord (K.strand r v).1) (P.zone b).centre with hR
    have hRd : HasDerivAt R (derivWithin R (Icc 0 1) α) α :=
      (differentiableWithinAt_of_derivWithin_ne_zero fun e => by
        rw [e, mul_zero] at hder; exact lt_irrefl _ hder).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hα01.1 hα01.2)
    have hslope : ∀ᶠ v in 𝓝[≠] α, 0 < dir * slope R α v :=
      ((hasDerivAt_iff_tendsto_slope.1 hRd).const_mul dir).eventually_mem (Ioi_mem_nhds hder)
    have hnbr : ∀ᶠ v in 𝓝 α, v ∈ Icc (0 : ℝ) 1 ∧
        (K.strand r v).1 ∈ P.ring b (Iio ((P.zone b).radius + 2 * ε)) :=
      (Filter.Eventually.and (Icc_mem_nhds hα01.1 hα01.2)
        (((K.continuousOn_fst_strand r).continuousAt
          (Icc_mem_nhds hα01.1 hα01.2)).eventually_mem ((P.isOpen_ring isOpen_Iio).mem_nhds
            ⟨hb.1, show dist _ _ < _ by linarith⟩)))
    obtain ⟨v, hv, hvI, hvside⟩ :
        ∃ v, v ≠ α ∧ (v ∈ Icc (0 : ℝ) 1 ∧
          (K.strand r v).1 ∈ P.ring b (Iio ((P.zone b).radius + 2 * ε))) ∧
          R α < R v := by
      have hside : ∀ᶠ v in 𝓝[≠] α, 0 < dir * (v - α) → R α < R v := by
        filter_upwards [hslope, self_mem_nhdsWithin] with v hv hne hlt
        have hne' : v - α ≠ 0 := sub_ne_zero.2 hne
        have : R v - R α = slope R α v * (v - α) := by
          rw [slope_def_field, div_mul_cancel₀ _ hne']
        rcases hdir with rfl | rfl <;> nlinarith
      have hall := hside.and ((hnbr.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
      rcases hdir with rfl | rfl
      · obtain ⟨v, ⟨h1, h2, h3⟩, h4⟩ :=
          ((hall.filter_mono (nhdsWithin_mono α fun y hy => hy.ne')).and
            (self_mem_nhdsWithin : Ioi α ∈ 𝓝[>] α)).exists
        exact ⟨v, h3, h2, h1 (by linarith)⟩
      · obtain ⟨v, ⟨h1, h2, h3⟩, h4⟩ :=
          ((hall.filter_mono (nhdsWithin_mono α fun y hy => hy.ne)).and
            (self_mem_nhdsWithin : Iio α ∈ 𝓝[<] α)).exists
        exact ⟨v, h3, h2, h1 (by linarith)⟩
    refine hv (hsub ⟨hvI.1, ?_⟩ hα)
    rintro (h | h)
    · have h1 : 1 < P.depth (K.strand r v).1 :=
        ((hdeep b).2 (P.ring_mono Iio_subset_Iic_self hvI.2)).1
      replace h : P.depth (K.strand r v).1 < 1 / 2 + ε := h
      linarith [hsmall.2]
    · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
      rcases eq_or_ne b' b with rfl | hne
      · have : R v < (P.zone b').radius + ε := hb'.2
        linarith [show R α = _ from hd]
      · exact disjoint_left.1 (hapart (b', b) hne)
          ⟨hb'.1, show dist _ _ ≤ _ by linarith [show dist _ _ < _ from hb'.2]⟩
          (P.ring_mono Iio_subset_Iic_self hvI.2)
  refine
    { pos := hpos
      small := by linarith [hsmall.2]
      target := fun b => (hdeep b).1
      deep := fun b => (hdeep b).2
      apart := fun b b' h => hapart (b, b') h
      coupon := fun c => ?_
      spliceable := ⟨fun c => ?_, fun r => ?_, hinterval, hnontrivial, fun r s hs hy => ?_⟩
      exit := fun b => ?_
      band := fun x hx h h' => ?_
      leg := fun b r s hs h h' hp => ?_
      line := fun b x hx h h' => ?_ }
  · refine (hcoupon c).imp id fun h => Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hy
    rcases P.closure_inside_subset htarget hy with hd | hd
    · linarith [(h q hq).1, show P.depth (K.plaque c q) ≤ _ from hd]
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hd
      exact (h q hq).2 b (P.ring_mono (Iic_subset_Iic.2 (by linarith)) hb)
  · refine (hcoupon c).imp (fun h => h.trans hzones) fun h => Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hy
    rcases P.closure_inside_subset htarget hy with hd | hd
    · linarith [(h q hq).1, show P.depth (K.plaque c q) ≤ _ from hd]
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hd
      exact (h q hq).2 b (P.ring_mono (Iic_subset_Iic.2 (by linarith)) hb)
  · have key : ∀ e, (K.strand r (RibbonGraphB.level e)).1 ∉ frontier (P.inside ε) := fun e hy => by
      rcases P.frontier_inside_subset htarget hy with hd | hd
      · exact (hend (r, e)).1 hd
      · obtain ⟨b, hb⟩ := mem_iUnion.1 hd
        exact (hend (r, e)).2 b hb.2
    exact ⟨key false, key true⟩
  · rcases hy with hy | hy
    · exact hK.slice_framing hs hy.1.le
        (P.notMem_zones_of_depth_lt (by linarith [hy.2, hsmall.2]))
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hy
      have hI := P.ring_mono (fun _ h => h.2.le) hb
      have h1 : 1 < P.depth (K.strand r s).1 := ((hdeep b).2 hI).1
      exact hK.slice_framing hs (by linarith) (hringZ hI hb.2.1.le)
  · exact (hexit b).imp id fun ⟨φ, dir, h1, h2, h3, h4⟩ =>
      ⟨φ, dir, h1, h2, h3, fun r s hs hy =>
        let ⟨a, c, d, _, e⟩ := h4 r s hs hy
        ⟨a, c, d, e⟩⟩
  · rcases hx with hx | hx
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      rcases hcoupon c with hc | hc
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 (hc (mem_image_of_mem _ hq))
        linarith [P.one_lt_depth_of_mem_zone ((P.zone b').openPart_subset_carrier hb'), hsmall.2]
      · linarith [(hc q hq).1]
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨b, -, hp, -⟩ := hband s hs h h'
      exact ⟨b, hp⟩
  · obtain ⟨b', hb', hp', hs1⟩ := hband s hs h h'
    obtain rfl : b' = b := X.bdryPt_injective (hp'.symm.trans hp)
    have hlt : P.depth (K.strand r s).1 < 1 := by linarith [hsmall.2]
    obtain ⟨hsl, hfr⟩ := hK.slice_framing hs h (P.notMem_zones_of_depth_lt hlt)
    exact ⟨hsl, hfr, (hK.leg_end hb').2.2, hK.derivWithin_depth_leg_pos hb' hs hs1 h hlt⟩
  · obtain ⟨r, hb, h0⟩ := hK.leg b
    have hd0 : P.depth (K.strand r 0).1 = 0 := by
      rw [h0]
      exact (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
    have hend1 := hlegend r b hb ⟨0, left_mem_Icc.2 zero_le_one, by rw [hd0]; norm_num⟩
    obtain ⟨v, hv, hdv⟩ := intermediate_value_Icc zero_le_one
      (P.continuous_depth.comp_continuousOn (K.continuousOn_fst_strand r))
      (show P.depth x ∈ Icc (P.depth (K.strand r 0).1) (P.depth (K.strand r 1).1) from
        ⟨by rw [hd0]; linarith, by linarith⟩)
    replace hdv : P.depth (K.strand r v).1 = P.depth x := hdv
    have hxv : x = (K.strand r v).1 := P.isCollar.2.2.2.2.injOn hx.1 (hdv.le.trans hx.1)
      (Prod.ext (hx.2.trans ((hK.leg_line b r hb).2 v hv).symm) hdv.symm)
    exact Or.inr (mem_iUnion.2 ⟨r, v, hv, hxv.symm⟩)

end IsDrawnAlong

end DefectTQFT.FRS

end
