/-
The lanes of a planar piece with one coupon and no horizontal point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Mathlib.Data.List.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# The lanes of a coupon piece

In a planar piece with one coupon and no horizontal point every ribbon is a graph over an interval
of heights: it passes the coupon on the left or on the right, or it is a leg that runs straight to
the face of its base. At every height the ribbons there follow each other in a fixed order.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.CouponLanes`: the coupon and the ribbons sorted in this way.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_couponLanes`: a piece has lanes.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- A continuous injective function on the unit interval has a continuous left inverse on the
line. -/
theorem exists_continuous_leftInvOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hinj : InjOn f (Icc 0 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ s ∈ Icc (0 : ℝ) 1, g (f s) = s := by
  have hc : Continuous fun x : Icc (0 : ℝ) 1 => f x := hf.domRestrict
  have he : Topology.IsClosedEmbedding fun x : Icc (0 : ℝ) 1 => f x :=
    hc.isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he
    ⟨fun x : Icc (0 : ℝ) 1 => (x : ℝ), continuous_subtype_val⟩
  exact ⟨g, g.continuous, fun s hs => congrFun hg ⟨s, hs⟩⟩

/-- Two continuous functions that differ on an interval keep their order there. -/
theorem lt_of_ne_on_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hne : ∀ h ∈ Icc a b, f h ≠ g h) {h₀ : ℝ} (hh₀ : h₀ ∈ Icc a b) (hlt : f h₀ < g h₀) {h : ℝ}
    (hh : h ∈ Icc a b) : f h < g h := by
  by_contra hle
  obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value₂ hh₀ hh hf.continuousOn
    hg.continuousOn hlt.le (not_lt.1 hle)
  exact hne x hx e

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C}

/-- The height along a ribbon of a diagram. -/
def ribbonHeight (D : Diagram X Y) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  (D.strand r s).2.2

/-- The coupon of a piece and its ribbons as lanes over the heights. -/
structure CouponLanes (D : Diagram X Y) where
  /-- The coupon. -/
  coupon : Fin D.graph.coupons
  /-- The left edge of the coupon. -/
  left : ℝ
  /-- The right edge of the coupon. -/
  right : ℝ
  /-- The bottom base of the coupon. -/
  bot : ℝ
  /-- The top base of the coupon. -/
  top : ℝ
  /-- The place of a ribbon at each height. -/
  pos : Fin D.graph.ribbons → ℝ → ℝ
  /-- The ribbons that pass on the left, in their order. -/
  lefts : List (Fin D.graph.ribbons)
  /-- The ribbons that pass on the right, in their order. -/
  rights : List (Fin D.graph.ribbons)
  /-- The legs of the bottom base. -/
  below : List (Fin D.graph.ribbons)
  /-- The legs of the top base. -/
  above : List (Fin D.graph.ribbons)
  unique : ∀ c, c = coupon
  left_lt_right : left < right
  bot_lt_top : bot < top
  left_pos : 0 < left
  right_lt_one : right < 1
  bot_pos : 0 < bot
  top_lt_one : top < 1
  plaque_eq : ∀ q ∈ unitSquare,
    D.plaque coupon q = (1 / 2, left + (right - left) * q.1, bot + (top - bot) * q.2)
  continuous_pos : ∀ r, Continuous (pos r)
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    D.strand r s = (1 / 2, pos r (ribbonHeight D r s), ribbonHeight D r s)
  nodup : (lefts ++ below ++ rights ++ above).Nodup
  mem_all : ∀ r, r ∈ lefts ++ below ++ rights ++ above
  legs_false : D.graph.legs coupon false = below.map fun r => (r, true)
  legs_true : D.graph.legs coupon true = above.map fun r => (r, false)
  through_ends : ∀ r ∈ lefts ++ rights,
    ribbonHeight D r 0 = 0 ∧ ribbonHeight D r 1 = 1 ∨
      ribbonHeight D r 0 = 1 ∧ ribbonHeight D r 1 = 0
  below_ends : ∀ r ∈ below, ribbonHeight D r 0 = 0 ∧ ribbonHeight D r 1 = bot
  above_ends : ∀ r ∈ above, ribbonHeight D r 0 = top ∧ ribbonHeight D r 1 = 1
  low_order : ∀ h ∈ Icc (0 : ℝ) bot,
    (lefts ++ below ++ rights).Pairwise fun r r' => pos r h < pos r' h
  high_order : ∀ h ∈ Icc top (1 : ℝ),
    (lefts ++ above ++ rights).Pairwise fun r r' => pos r h < pos r' h
  mid_left : ∀ r ∈ lefts, ∀ h ∈ Icc bot top, pos r h < left
  mid_right : ∀ r ∈ rights, ∀ h ∈ Icc bot top, right < pos r h
  through_order : ∀ h ∈ Icc (0 : ℝ) 1, lefts.Pairwise (fun r r' => pos r h < pos r' h) ∧
    rights.Pairwise fun r r' => pos r h < pos r' h
  below_mem : ∀ r ∈ below, pos r bot ∈ Ioo left right
  above_mem : ∀ r ∈ above, pos r top ∈ Ioo left right

variable {D : Diagram X Y}

/-- The height along a ribbon has the height of the velocity as derivative. -/
theorem hasDerivAt_ribbonHeight (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (ribbonHeight D r) (deriv (D.strand r) s).2.2 s :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt

/-- The height along a ribbon without horizontal point is injective. -/
theorem injOn_ribbonHeight (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) : InjOn (ribbonHeight D r) (Icc 0 1) := by
  intro s hs s' hs' e
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt hd.continuous.snd.snd.continuousOn e
  exact hmono r x ⟨hs.1.trans hx.1.le, hx.2.le.trans hs'.2⟩
    ((hasDerivAt_ribbonHeight r x).deriv.symm.trans hx0)

/-- The height along a ribbon covers the heights between those of its ends, and no other. -/
theorem image_ribbonHeight (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) :
    ribbonHeight D r '' Icc 0 1 = uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := by
  have hc : ContinuousOn (ribbonHeight D r) (Icc 0 1) :=
    (D.strand_contDiff r).continuous.snd.snd.continuousOn
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one (injOn_ribbonHeight hmono r) with hm | hm
    · exact mem_uIcc.2 (Or.inl ⟨hm.monotoneOn h0 hs hs.1, hm.monotoneOn hs h1 hs.2⟩)
    · exact mem_uIcc.2 (Or.inr ⟨hm.antitoneOn hs h1 hs.2, hm.antitoneOn h0 hs hs.1⟩)
  · rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hc ⊢
    exact intermediate_value_uIcc hc

/-- The height along a monotone ribbon changes in the sense of its ends. -/
theorem deriv_ribbonHeight_sign
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (ribbonHeight D r 0 < ribbonHeight D r 1 → 0 < (deriv (D.strand r) s).2.2) ∧
      (ribbonHeight D r 1 < ribbonHeight D r 0 → (deriv (D.strand r) s).2.2 < 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm := (D.strand_contDiff r).continuous.snd.snd.continuousOn.strictMonoOn_of_injOn_Icc'
    (zero_le_one' ℝ) (injOn_ribbonHeight hmono r)
  have e := (hasDerivAt_ribbonHeight r s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm' : StrictMonoOn (ribbonHeight D r) (Icc 0 1) :=
      hm.resolve_right fun hm' => lt_asymm h (hm' h0 h1 zero_lt_one)
    have := hm'.monotoneOn.derivWithin_nonneg (x := s)
    rw [e] at this
    exact lt_of_le_of_ne this (hmono r s hs).symm
  · have hm' : StrictAntiOn (ribbonHeight D r) (Icc 0 1) :=
      hm.resolve_left fun hm' => lt_asymm h (hm' h0 h1 zero_lt_one)
    have := hm'.antitoneOn.derivWithin_nonpos (x := s)
    rw [e] at this
    exact lt_of_le_of_ne this (hmono r s hs)

/-- The partial derivatives of an upright rectangle. -/
theorem fderiv_plaque_rectangle {c : Fin D.graph.coupons} {yl yr zb zt : ℝ}
    (hq : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, yl + (yr - yl) * q.1, zb + (zt - zb) * q.2))
    {q : ℝ × ℝ} (hqm : q ∈ unitSquare) :
    fderiv ℝ (D.plaque c) q (1, 0) = (0, yr - yl, 0) ∧
      fderiv ℝ (D.plaque c) q (0, 1) = (0, 0, zt - zb) := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ hqm
  have h2 : HasFDerivAt (fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ), yl + (yr - yl) * q.1, zb + (zt - zb) * q.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((((yr - yl) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (((zt - zb) • ContinuousLinearMap.snd ℝ ℝ ℝ)))) q :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.const_mul _).const_add _).prodMk
      ((hasFDerivAt_snd.const_mul _).const_add _))
  have hd : DifferentiableAt ℝ (D.plaque c) q := (D.plaque_contDiff c).differentiable (by simp) _
  have e := hu.eq hd.hasFDerivAt.hasFDerivWithinAt
    (h2.hasFDerivWithinAt.congr (fun q hq' => hq q hq') (hq _ hqm))
  constructor <;> rw [e] <;> simp

/-- The legs on one base of an upright rectangle follow each other along it and rise through it. -/
theorem exists_legs_upright {c : Fin D.graph.coupons} {yl yr zb zt : ℝ} (hlr : yl < yr)
    (hbt : zb < zt)
    (hq : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, yl + (yr - yl) * q.1, zb + (zt - zb) * q.2))
    (top : Bool) {ls : List (Fin D.graph.ribbons)}
    (hl : D.graph.legs c top = ls.map fun r => (r, !top)) :
    ∃ x : Fin ls.length → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioo yl yr ∧
      D.strand (ls.get i) (level !top) = (1 / 2, x i, if top then zt else zb) ∧
      0 < (deriv (D.strand (ls.get i)) (level !top)).2.2 := by
  obtain ⟨xs, hs, hxs, hF⟩ := D.legs_attached c top
  rw [hl, List.forall₂_map_left_iff] at hF
  have hlen : ∀ i : Fin ls.length, i.1 < xs.length := fun i => hF.length_eq ▸ i.2
  refine ⟨fun i => yl + (yr - yl) * xs[i.1]'(hlen i), fun i j hij => ?_, fun i => ?_⟩
  · have h : xs[i.1]'(hlen i) < xs[j.1]'(hlen j) :=
      List.pairwise_iff_getElem.1 hs.pairwise _ _ _ _ hij
    simp only
    nlinarith
  obtain ⟨hpt, ⟨a, β, hβ, hd⟩, -⟩ := hF.get i.2 (hlen i)
  simp only [List.get_eq_getElem] at hpt hd
  set x := xs[i.1]'(hlen i) with hxdef
  have hx := hxs x (List.getElem_mem _)
  have hxq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  refine ⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_, ?_⟩
  · rw [List.get_eq_getElem, hpt, hq _ hxq]
    cases top <;> simp [level, hxdef]
  · rw [(fderiv_plaque_rectangle hq hxq).1, (fderiv_plaque_rectangle hq hxq).2] at hd
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hd
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at e
    cases top <;>
      simp only [level, outward, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
        if_false, List.get_eq_getElem] at e ⊢ <;>
      nlinarith [mul_pos hβ (sub_pos.2 hbt)]

open Classical in
/-- **A piece with one coupon and no horizontal point has lanes.** -/
theorem exists_couponLanes (hD : IsUprightDiagram D) (h1 : D.graph.coupons = 1)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) :
    Nonempty (CouponLanes D) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin D.graph.coupons, ∀ c', c' = c :=
    ⟨⟨0, h1 ▸ one_pos⟩, fun c' => Fin.ext (by have := c'.2; simp only at *; omega)⟩
  obtain ⟨yl, yr, zb, zt, hlr, hbt, hq⟩ := hD.upright c
  obtain ⟨hl0, hr1, hb0, ht1⟩ : 0 < yl ∧ yr < 1 ∧ 0 < zb ∧ zt < 1 := by
    have e0 := D.plaque_mem_openCube c (0, 0) ⟨by simp, by simp⟩
    have e1 := D.plaque_mem_openCube c (1, 1) ⟨by simp, by simp⟩
    rw [hq _ ⟨by simp, by simp⟩] at e0 e1
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] at e0 e1
    exact ⟨by linarith [e0.1.2.1], by linarith [e1.1.2.2], by linarith [e0.2.1],
      by linarith [e1.2.2]⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the place over the height
  choose g hg hgs using fun r => exists_continuous_leftInvOn
    (D.strand_contDiff r).continuous.snd.snd.continuousOn (injOn_ribbonHeight hmono r)
  let f : Fin D.graph.ribbons → ℝ → ℝ := fun r h => (D.strand r (g r h)).2.1
  have hf : ∀ r, Continuous (f r) := fun r =>
    ((D.strand_contDiff r).continuous.comp (hg r)).snd.fst
  have hst : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = (1 / 2, f r (ribbonHeight D r s), ribbonHeight D r s) := fun r s hs => by
    have e : f r (ribbonHeight D r s) = (D.strand r s).2.1 :=
      congrArg (fun x => (D.strand r x).2.1) (hgs r s hs)
    rw [e]
    exact Prod.ext (hD.inPlane r s hs).1 rfl
  have himg := image_ribbonHeight (D := D) hmono
  have hne : ∀ r r', r ≠ r' → ∀ h ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1),
      h ∈ uIcc (ribbonHeight D r' 0) (ribbonHeight D r' 1) → f r h ≠ f r' h := by
    intro r r' hrr h hh hh' e
    rw [← himg] at hh hh'
    obtain ⟨s, hs, rfl⟩ := hh
    obtain ⟨s', hs', e'⟩ := hh'
    refine hrr (D.strand_injective r r' s s' hs hs' ?_).1
    rw [hst r s hs, hst r' s' hs', e', e]
  -- the legs
  obtain ⟨below, above, hb, ha⟩ : ∃ below above : List (Fin D.graph.ribbons),
      D.graph.legs c false = below.map (fun r => (r, true)) ∧
        D.graph.legs c true = above.map (fun r => (r, false)) := by
    have key : ∀ top, D.graph.legs c top =
        ((D.graph.legs c top).map Prod.fst).map fun r => (r, !top) := fun top => by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id (D.graph.legs c top)]
      exact List.map_congr_left fun x hx => Prod.ext rfl (hD.ends x.1 x.2 c top hx)
    exact ⟨_, _, key false, key true⟩
  have hinb : Function.Injective fun r : Fin D.graph.ribbons => (r, true) :=
    fun r r' h => congrArg Prod.fst h
  have hina : Function.Injective fun r : Fin D.graph.ribbons => (r, false) :=
    fun r r' h => congrArg Prod.fst h
  have hbn : below.Nodup := List.Nodup.of_map _ (hb ▸ D.graph.legs_nodup c false)
  have han : above.Nodup := List.Nodup.of_map _ (ha ▸ D.graph.legs_nodup c true)
  have hlegs : ∀ top (ls : List (Fin D.graph.ribbons)),
      ls = (if top then above else below) → D.graph.legs c top = ls.map fun r => (r, !top) := by
    rintro (_ | _) ls rfl
    exacts [hb, ha]
  have hleg : ∀ top, ∀ r ∈ (if top then above else below),
      ribbonHeight D r (level top) = level top ∧
      ribbonHeight D r (level !top) = (if top then zt else zb) ∧
      f r (if top then zt else zb) ∈ Ioo yl yr := by
    intro top r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
    obtain ⟨x, -, hx⟩ := exists_legs_upright hlr hbt hq top (hlegs top _ rfl)
    obtain ⟨hxi, hpt, hup⟩ := hx i
    set r := (if top then above else below).get i with hrdef
    have hlev : level (!top) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
    have hz : ribbonHeight D r (level !top) = if top then zt else zb :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt
    have hy : f r (if top then zt else zb) = x i := by
      have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((hst r _ hlev).symm.trans hpt)
      rwa [hz] at e
    refine ⟨?_, hz, hy ▸ hxi⟩
    -- the ribbon rises
    have hlt : ribbonHeight D r 0 < ribbonHeight D r 1 :=
      lt_of_le_of_ne (not_lt.1 fun h => lt_asymm hup
        ((deriv_ribbonHeight_sign hmono r hlev).2 h))
        fun e => zero_ne_one (injOn_ribbonHeight hmono r h01 h11 e)
    -- so the other end is free
    have hfree : D.graph.IsFree (r, top) := by
      refine ⟨hD.annular r, fun c' top' hm => ?_⟩
      rw [hc c', hlegs top' _ rfl] at hm
      obtain ⟨r', hr', e⟩ := List.mem_map.1 hm
      obtain ⟨hrr, het⟩ := Prod.mk.inj e
      obtain ⟨i', hi'⟩ := List.mem_iff_get.1 hr'
      obtain ⟨x', -, hx'⟩ := exists_legs_upright hlr hbt hq top' (hlegs top' _ rfl)
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hx' i').2.1
      rw [hi', hrr] at h2
      have h2' : ribbonHeight D r (level !top') = if top' then zt else zb := h2
      cases top <;> cases top' <;>
        simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true,
          level, if_false, if_true] at het hz h2' hlt ⊢ <;>
        linarith
    obtain ⟨top', a', -, -, -, hv, -⟩ := D.free_end _ hfree
    have e0 : ribbonHeight D r (level top) = level top' :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
    cases top <;> cases top' <;>
      simp only [level, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
        if_true] at e0 hz hlt ⊢ <;>
      linarith
  have hbend : ∀ r, r ∈ below → ribbonHeight D r 1 = zb ∧ ribbonHeight D r 0 = 0 ∧
      f r zb ∈ Ioo yl yr := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hleg false r (by simpa using hr)
    exact ⟨by simpa [level] using h2, by simpa [level] using h1, by simpa using h3⟩
  have haend : ∀ r, r ∈ above → ribbonHeight D r 0 = zt ∧ ribbonHeight D r 1 = 1 ∧
      f r zt ∈ Ioo yl yr := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hleg true r (by simpa using hr)
    exact ⟨by simpa [level] using h2, by simpa [level] using h1, by simpa using h3⟩
  -- the ribbons that pass
  let through : Fin D.graph.ribbons → Prop := fun r => r ∉ below ∧ r ∉ above
  have hnoleg : ∀ r, through r → ∀ c' top' e, (r, e) ∉ D.graph.legs c' top' := by
    intro r hr c' top' e hm
    rw [hc c'] at hm
    cases top'
    · rw [hb] at hm
      obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
      obtain rfl : r' = r := congrArg Prod.fst e'
      exact hr.1 hr'
    · rw [ha] at hm
      obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
      obtain rfl : r' = r := congrArg Prod.fst e'
      exact hr.2 hr'
  have htend : ∀ r, through r → ribbonHeight D r 0 = 0 ∧ ribbonHeight D r 1 = 1 ∨
      ribbonHeight D r 0 = 1 ∧ ribbonHeight D r 1 = 0 := by
    intro r hr
    have hend : ∀ e, ribbonHeight D r (level e) = 0 ∨ ribbonHeight D r (level e) = 1 := fun e => by
      obtain ⟨top', a', -, -, -, hv, -⟩ :=
        D.free_end (r, e) ⟨hD.annular r, fun c' t hm => hnoleg r hr c' t e hm⟩
      have e0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
      cases top'
      · exact Or.inl (e0.trans (by simp [level]))
      · exact Or.inr (e0.trans (by simp [level]))
    have hd' : ribbonHeight D r 0 ≠ ribbonHeight D r 1 := fun e =>
      zero_ne_one (injOn_ribbonHeight hmono r h01 h11 e)
    have e0 : ribbonHeight D r 0 = 0 ∨ ribbonHeight D r 0 = 1 := by simpa [level] using hend false
    have e1 : ribbonHeight D r 1 = 0 ∨ ribbonHeight D r 1 = 1 := by simpa [level] using hend true
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
    exacts [absurd (e0.trans e1.symm) hd', Or.inl ⟨e0, e1⟩, Or.inr ⟨e0, e1⟩,
      absurd (e0.trans e1.symm) hd']
  have htI : ∀ r, through r → ∀ h ∈ Icc (0 : ℝ) 1,
      h ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := by
    intro r hr h hh
    rcases htend r hr with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
    · exact mem_uIcc.2 (Or.inl hh)
    · exact mem_uIcc.2 (Or.inr hh)
  have hside : ∀ r, through r → ∀ h ∈ Icc zb zt, f r h ∉ Icc yl yr := by
    intro r hr h hh hy
    have hh' := htI r hr h ⟨hb0.le.trans hh.1, hh.2.trans ht1.le⟩
    rw [← himg] at hh'
    obtain ⟨s, hs, e⟩ := hh'
    have hlr' : 0 < yr - yl := sub_pos.2 hlr
    have hbt' : 0 < zt - zb := sub_pos.2 hbt
    set q : ℝ × ℝ := ((f r h - yl) / (yr - yl), (h - zb) / (zt - zb)) with hqdef
    have hqm : q ∈ unitSquare := by
      refine ⟨⟨div_nonneg (sub_nonneg.2 hy.1) hlr'.le, (div_le_one hlr').2 (by linarith [hy.2])⟩,
        ⟨div_nonneg (sub_nonneg.2 hh.1) hbt'.le, (div_le_one hbt').2 (by linarith [hh.2])⟩⟩
    have hpl : D.strand r s = D.plaque c q := by
      rw [hst r s hs, e, hq q hqm]
      simp only [hqdef]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · field_simp
        ring
      · field_simp
        ring
    obtain ⟨e', top', hm, -⟩ := D.strand_plaque r c s q hs hqm hpl
    exact hnoleg r hr c top' e' hm
  have hcase : ∀ r, through r → (∀ h ∈ Icc zb zt, f r h < yl) ∨ ∀ h ∈ Icc zb zt, yr < f r h := by
    intro r hr
    rcases lt_or_ge (f r zb) yl with h | h
    · exact Or.inl fun x hx => lt_of_ne_on_Icc (hf r) continuous_const
        (fun y hy e => hside r hr y hy ⟨e.ge, e.le.trans hlr.le⟩) (left_mem_Icc.2 hbt.le) h hx
    · refine Or.inr fun x hx => lt_of_ne_on_Icc continuous_const (hf r)
        (fun y hy e => hside r hr y hy ⟨hlr.le.trans e.le, e.ge⟩) (left_mem_Icc.2 hbt.le) ?_ hx
      by_contra h'
      exact hside r hr zb (left_mem_Icc.2 hbt.le) ⟨h, not_lt.1 h'⟩
  obtain ⟨sorted, hsorted⟩ : ∃ S : (Fin D.graph.ribbons → Prop) → List (Fin D.graph.ribbons),
      ∀ P, (S P).Nodup ∧ (∀ r, r ∈ S P ↔ P r) ∧
        (S P).Pairwise fun r r' => f r 0 ≤ f r' 0 := by
    refine ⟨fun P => ((List.finRange _).filter fun r => decide (P r)).mergeSort
      fun r r' => decide (f r 0 ≤ f r' 0), fun P => ⟨?_, fun r => ?_, ?_⟩⟩
    · exact (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)
    · simp [List.mem_mergeSort]
    · have : Std.Total fun r r' : Fin D.graph.ribbons => f r 0 ≤ f r' 0 :=
        ⟨fun r r' => le_total _ _⟩
      have : IsTrans _ fun r r' : Fin D.graph.ribbons => f r 0 ≤ f r' 0 :=
        ⟨fun _ _ _ => le_trans⟩
      exact List.pairwise_mergeSort' (fun r r' : Fin D.graph.ribbons => f r 0 ≤ f r' 0) _
  set L := sorted fun r => through r ∧ f r zb < yl with hLdef
  set R := sorted fun r => through r ∧ ¬ f r zb < yl with hRdef
  have hL : ∀ {r}, r ∈ L ↔ through r ∧ f r zb < yl := fun {r} => (hsorted _).2.1 r
  have hR : ∀ {r}, r ∈ R ↔ through r ∧ ¬ f r zb < yl := fun {r} => (hsorted _).2.1 r
  have hLlt : ∀ r ∈ L, ∀ h ∈ Icc zb zt, f r h < yl := fun r hr h hh =>
    (hcase r (hL.1 hr).1).resolve_right (fun h' => absurd (hL.1 hr).2
      (not_lt.2 ((hlr.trans (h' zb (left_mem_Icc.2 hbt.le))).le))) h hh
  have hRgt : ∀ r ∈ R, ∀ h ∈ Icc zb zt, yr < f r h := fun r hr h hh =>
    (hcase r (hR.1 hr).1).resolve_left
      (fun h' => (hR.1 hr).2 (h' zb (left_mem_Icc.2 hbt.le))) h hh
  have hLR : ∀ h ∈ Icc (0 : ℝ) 1, L.Pairwise (fun r r' => f r h < f r' h) ∧
      R.Pairwise fun r r' => f r h < f r' h := by
    intro h hh
    have key : ∀ P : Fin D.graph.ribbons → Prop, (∀ r, P r → through r) →
        (sorted P).Pairwise fun r r' => f r h < f r' h := by
      intro P hP
      refine (((hsorted P).2.2.and (hsorted P).1).imp_of_mem fun {r r'} hr hr' ⟨hle, hrr⟩ => ?_)
      have hr := hP r (((hsorted P).2.1 r).1 hr)
      have hr' := hP r' (((hsorted P).2.1 r').1 hr')
      have hne' : ∀ x ∈ Icc (0 : ℝ) 1, f r x ≠ f r' x := fun x hx =>
        hne r r' hrr x (htI r hr x hx) (htI r' hr' x hx)
      exact lt_of_ne_on_Icc (hf r) (hf r') hne' h01 (lt_of_le_of_ne hle (hne' 0 h01)) hh
    exact ⟨key _ fun _ h => h.1, key _ fun _ h => h.1⟩
  have hnodup : (L ++ below ++ R ++ above).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨(hsorted _).1, hbn, ?_⟩, (hsorted _).1, ?_⟩, han, ?_⟩
    · rintro r hr _ hr' rfl
      exact (hL.1 hr).1.1 hr'
    · rintro r (hr | hr) _ hr' rfl
      · exact (hR.1 hr').2 (hL.1 hr).2
      · exact (hR.1 hr').1.1 hr
    · rintro r ((hr | hr) | hr) _ hr' rfl
      · exact (hL.1 hr).1.2 hr'
      · linarith [(hbend r hr).1, (hbend r hr).2.1, (haend r hr').1, (haend r hr').2.1]
      · exact (hR.1 hr).1.2 hr'
  have hbelowI : ∀ r ∈ below, ∀ h ∈ Icc 0 zb,
      h ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := fun r hr h hh => by
    rw [(hbend r hr).1, (hbend r hr).2.1]
    exact mem_uIcc.2 (Or.inl hh)
  have haboveI : ∀ r ∈ above, ∀ h ∈ Icc zt 1,
      h ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := fun r hr h hh => by
    rw [(haend r hr).1, (haend r hr).2.1]
    exact mem_uIcc.2 (Or.inl hh)
  refine ⟨
    { coupon := c, left := yl, right := yr, bot := zb, top := zt, pos := f
      lefts := L, rights := R, below := below, above := above
      unique := hc, left_lt_right := hlr, bot_lt_top := hbt, left_pos := hl0
      right_lt_one := hr1, bot_pos := hb0, top_lt_one := ht1, plaque_eq := hq
      continuous_pos := hf, strand_eq := hst, nodup := hnodup, legs_false := hb
      legs_true := ha
      mem_all := fun r => ?_
      through_ends := fun r hr => ?_
      below_ends := fun r hr => ⟨(hbend r hr).2.1, (hbend r hr).1⟩
      above_ends := fun r hr => ⟨(haend r hr).1, (haend r hr).2.1⟩
      low_order := fun h hh => ?_
      high_order := fun h hh => ?_
      mid_left := hLlt, mid_right := hRgt, through_order := hLR
      below_mem := fun r hr => (hbend r hr).2.2
      above_mem := fun r hr => (haend r hr).2.2 }⟩
  · simp only [List.mem_append, hL, hR, through]
    tauto
  · rcases List.mem_append.1 hr with hr | hr
    exacts [htend r (hL.1 hr).1, htend r (hR.1 hr).1]
  · have hsub : Icc 0 zb ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hbt.trans ht1).le
    have hzb : zb ∈ Icc 0 zb := right_mem_Icc.2 hb0.le
    have hzb' : zb ∈ Icc zb zt := left_mem_Icc.2 hbt.le
    have hord : ∀ x ∈ below ++ R, ∀ y ∈ L, f y h < f x h := by
      intro x hx y hy
      have hyx : y ≠ x := by
        rintro rfl
        rcases List.mem_append.1 hx with hx | hx
        exacts [(hL.1 hy).1.1 hx, (hR.1 hx).2 (hL.1 hy).2]
      have hxI : ∀ z ∈ Icc 0 zb, z ∈ uIcc (ribbonHeight D x 0) (ribbonHeight D x 1) :=
          fun z hz => by
        rcases List.mem_append.1 hx with hx | hx
        exacts [hbelowI x hx z hz, htI x (hR.1 hx).1 z (hsub hz)]
      refine lt_of_ne_on_Icc (hf y) (hf x) (fun z hz =>
        hne y x hyx z (htI y (hL.1 hy).1 z (hsub hz)) (hxI z hz)) hzb ?_ hh
      rcases List.mem_append.1 hx with hx | hx
      · exact (hLlt y hy zb hzb').trans (hbend x hx).2.2.1
      · exact ((hLlt y hy zb hzb').trans hlr).trans (hRgt x hx zb hzb')
    have hbR : ∀ x ∈ below, ∀ y ∈ R, f x h < f y h := by
      intro x hx y hy
      have hxy : x ≠ y := by rintro rfl; exact (hR.1 hy).1.1 hx
      exact lt_of_ne_on_Icc (hf x) (hf y) (fun z hz => hne x y hxy z (hbelowI x hx z hz)
        (htI y (hR.1 hy).1 z (hsub hz))) hzb ((hbend x hx).2.2.2.trans (hRgt y hy zb hzb')) hh
    have hbb : below.Pairwise fun r r' => f r h < f r' h := by
      obtain ⟨x, hx, hx'⟩ := exists_legs_upright hlr hbt hq false (hlegs false below rfl)
      have hat : ∀ i, f (below.get i) zb = x i := fun i => by
        have e := (hst _ 1 h11).symm.trans (by simpa [level] using (hx' i).2.1)
        rw [(hbend _ (List.getElem_mem i.2)).1] at e
        simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hij' : below[i] ≠ below[j] := fun e => hij.ne (hbn.getElem_inj_iff.1 e)
      refine lt_of_ne_on_Icc (hf _) (hf _) (fun w hw => hne _ _ hij' w
        (hbelowI _ (List.getElem_mem _) w hw) (hbelowI _ (List.getElem_mem _) w hw)) hzb ?_ hh
      exact (hat ⟨i, hi⟩).trans_lt ((hx hij).trans_eq (hat ⟨j, hj⟩).symm)
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨⟨(hLR h (hsub hh)).1, hbb, fun y hy x hx => hord x (List.mem_append_left _ hx) y hy⟩,
      (hLR h (hsub hh)).2, ?_⟩
    rintro x (hx | hx) y hy
    exacts [hord y (List.mem_append_right _ hy) x hx, hbR x hx y hy]
  · have hsub : Icc zt 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (hb0.trans hbt).le le_rfl
    have hzt : zt ∈ Icc zt 1 := left_mem_Icc.2 ht1.le
    have hzt' : zt ∈ Icc zb zt := right_mem_Icc.2 hbt.le
    have hord : ∀ x ∈ above ++ R, ∀ y ∈ L, f y h < f x h := by
      intro x hx y hy
      have hyx : y ≠ x := by
        rintro rfl
        rcases List.mem_append.1 hx with hx | hx
        exacts [(hL.1 hy).1.2 hx, (hR.1 hx).2 (hL.1 hy).2]
      have hxI : ∀ z ∈ Icc zt 1, z ∈ uIcc (ribbonHeight D x 0) (ribbonHeight D x 1) :=
          fun z hz => by
        rcases List.mem_append.1 hx with hx | hx
        exacts [haboveI x hx z hz, htI x (hR.1 hx).1 z (hsub hz)]
      refine lt_of_ne_on_Icc (hf y) (hf x) (fun z hz =>
        hne y x hyx z (htI y (hL.1 hy).1 z (hsub hz)) (hxI z hz)) hzt ?_ hh
      rcases List.mem_append.1 hx with hx | hx
      · exact (hLlt y hy zt hzt').trans (haend x hx).2.2.1
      · exact ((hLlt y hy zt hzt').trans hlr).trans (hRgt x hx zt hzt')
    have haR : ∀ x ∈ above, ∀ y ∈ R, f x h < f y h := by
      intro x hx y hy
      have hxy : x ≠ y := by rintro rfl; exact (hR.1 hy).1.2 hx
      exact lt_of_ne_on_Icc (hf x) (hf y) (fun z hz => hne x y hxy z (haboveI x hx z hz)
        (htI y (hR.1 hy).1 z (hsub hz))) hzt ((haend x hx).2.2.2.trans (hRgt y hy zt hzt')) hh
    have haa : above.Pairwise fun r r' => f r h < f r' h := by
      obtain ⟨x, hx, hx'⟩ := exists_legs_upright hlr hbt hq true (hlegs true above rfl)
      have hat : ∀ i, f (above.get i) zt = x i := fun i => by
        have e := (hst _ 0 h01).symm.trans (by simpa [level] using (hx' i).2.1)
        rw [(haend _ (List.getElem_mem i.2)).1] at e
        simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hij' : above[i] ≠ above[j] := fun e => hij.ne (han.getElem_inj_iff.1 e)
      refine lt_of_ne_on_Icc (hf _) (hf _) (fun w hw => hne _ _ hij' w
        (haboveI _ (List.getElem_mem _) w hw) (haboveI _ (List.getElem_mem _) w hw)) hzt ?_ hh
      exact (hat ⟨i, hi⟩).trans_lt ((hx hij).trans_eq (hat ⟨j, hj⟩).symm)
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨⟨(hLR h (hsub hh)).1, haa, fun y hy x hx => hord x (List.mem_append_left _ hx) y hy⟩,
      (hLR h (hsub hh)).2, ?_⟩
    rintro x (hx | hx) y hy
    exacts [hord y (List.mem_append_right _ hy) x hx, haR x hx y hy]

end DefectTQFT.FrobeniusNetwork

end
