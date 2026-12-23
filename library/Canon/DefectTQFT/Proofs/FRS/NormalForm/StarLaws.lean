/-
The ribbons of starred networks at their centres and on the line of depth `1`.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SettledLaws
import Canon.DefectTQFT.Proofs.FRS.NormalForm.RayData
import Canon.Lemmas.DefectTQFT.FRS.Net.RadialCurve
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity

/-!
# Ribbons of starred networks

Near the square of an outer coupon every ribbon runs into it along a ray, the ribbons on the line
of depth `1` are those of modules and all others beyond it carry `A`.

## Main results

* `DefectTQFT.FRS.Network.RayData.confine`: ribbons near a square are attached to it.
* `DefectTQFT.FRS.Network.IsStarred.endsAsModule_of_depth`: module ribbons on the line.
* `DefectTQFT.FRS.Network.IsSettled.colour_of_deep`: the others carry `A`.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier}

namespace IsSettled

variable (hN : N.IsSettled D depth proj W)
include hN

/-- What enters a boundary coupon from below is a module ribbon or the leg of a field. -/
theorem line_bottom {c : Fin N.graph.coupons} (hc : N.IsLineCoupon c) {r : Fin N.graph.ribbons}
    (h : (r, true) ∈ N.graph.legs c false) :
    N.EndsAsModule r ∨ ∃ b, N.IsBoundaryLeg b r := by
  obtain ⟨⟨bot, top, hl, hbot, -, -⟩, -⟩ := hN.boundary c hc
  rw [hl.1] at h
  obtain ⟨r', hr', e⟩ := List.mem_map.1 h
  obtain rfl : r' = r := (Prod.mk.inj e).1
  rcases hc with ⟨b, hb⟩ | ⟨y, hy⟩
  · rw [hb] at hbot
    match bot, hbot with
    | [m, u], _ =>
      rcases List.mem_cons.1 hr' with rfl | h2
      · exact Or.inl ⟨c, Or.inr ⟨b, hb⟩, by rw [hl.1]; rfl⟩
      · obtain rfl := List.mem_singleton.1 h2
        exact Or.inr ⟨b, c, hb, by rw [hl.1]; rfl⟩
    | [], h3 => simp [CouponKind.bottom] at h3
    | [_], h3 => simp [CouponKind.bottom] at h3
    | _ :: _ :: _ :: _, h3 => simp [CouponKind.bottom] at h3
  · rw [hy] at hbot
    match bot, hbot with
    | [m], _ =>
      obtain rfl := List.mem_singleton.1 hr'
      exact Or.inl ⟨c, Or.inl ⟨y, hy⟩, by rw [hl.1]; rfl⟩
    | [], h3 => simp [CouponKind.bottom] at h3
    | _ :: _ :: _, h3 => simp [CouponKind.bottom] at h3

/-- Deeper than the line a planar ribbon carries `A`. -/
theorem colour_of_deep (hlegs : N.HasStraightLegs depth proj) {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hd : 1 < depth (N.strand r s).1) :
    N.colouring.ribbon r = A := by
  rcases hN.source hr false with ⟨-, b, hb⟩ | ⟨c, hc⟩
  · linarith [((hlegs.line b r hb).2 s hs).1]
  rcases hN.target c r hc with h | h
  · linarith [hN.shifted.2.1 r h s hs]
  · exact h.1

end IsSettled

variable (hN : N.IsSettled D depth proj W) (hstar : N.IsStarred W U depth proj)
include hN hstar

/-- An attached end in the disc of an outer coupon is attached to this coupon. -/
theorem IsStarred.attached_of_mem {c : {c // N.IsOuterCoupon W c}} {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {e : Bool}
    (h : (N.strand r (RibbonGraphB.level e)).1 ∈ (U c).carrier) :
    (r, e) ∈ N.graph.legs c.1 (!e) := by
  rcases hN.source hr e with ⟨rfl, b, hb⟩ | ⟨c', hc'⟩
  · have h0 : (N.strand r 0).1 = X.bdryPt b := by rw [(hN.leg b r hb).1]
    have h1 : (N.strand r 0).1 ∈ (𝓡∂ 2).interior X.carrier :=
      (hstar.star c).interior (by simpa [RibbonGraphB.level] using h)
    rw [h0, ← ModelWithCorners.compl_boundary] at h1
    exact absurd (X.bdryPt_boundary b) h1
  · obtain rfl : c' = c.1 := by
      by_contra hne
      exact disjoint_left.1 ((hstar.star c).only c' hne) (point_mem_plaque_of_mem_legs hc') h
    exact hc'

omit hN in
/-- The disc of an outer coupon avoids those of the insertions. -/
theorem IsStarred.notMem_openPart {c : {c // N.IsOuterCoupon W c}} {x : X.carrier}
    (hx : x ∈ (U c).carrier) (b : X.Bulk) : x ∉ (W b).openPart := fun h =>
  disjoint_left.1 (hstar.apart c b) hx ((W b).openPart_subset_carrier h)

namespace RayData

variable (P : RayData N U)

/-- **Ribbons near a square** are attached to it and stay near it from there. -/
theorem confine (c : {c // N.IsOuterCoupon W c}) {ρ : ℝ} (hρ : P.core (Sum.inl c) ≤ ρ)
    (hρR : ρ < (U c).radius) {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand r s).1 ∈ (U c).within ρ) :
    ((r, false) ∈ N.graph.legs c.1 true ∧
      ∀ u ∈ Icc 0 s, (N.strand r u).1 ∈ (U c).within ρ) ∨
    ((r, true) ∈ N.graph.legs c.1 false ∧
      ∀ u ∈ Icc s 1, (N.strand r u).1 ∈ (U c).within ρ) := by
  have hr : N.IsPlanar r := hN.isPlanar_of_notMem hs
    (hstar.notMem_openPart ((U c).within_subset_carrier hρR.le hin))
  obtain ⟨a, ha, -, hsq, htr⟩ := P.square c
  have hcentre : ∀ x ∈ (U c).carrier, (U c).coord x = (U c).centre →
      x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare := fun x hx e =>
    (hsq x).2 ⟨hx.1, by simp [e, Net.maxAbs, ha.le]⟩
  have hoff : ∀ u ∈ Ioo (0 : ℝ) 1,
      (N.strand r u).1 ∉ N.plaque c.1 '' RibbonGraphB.unitSquare := by
    rintro u hu ⟨q, hq, he⟩
    obtain ⟨e, -, -, hue, -⟩ :=
      exists_level_of_mem_plaque (Ioo_subset_Icc_self hu) (hN.slice r hr u
        (Ioo_subset_Icc_self hu)) hq he.symm
    cases e <;> simp [RibbonGraphB.level] at hue <;> linarith [hu.1, hu.2]
  have hcase := (U c).mem_or_mem_of_rays (γ := fun u => (N.strand r u).1)
    (t := fun j => P.angle (Sum.inl c) j (P.core (Sum.inl c)))
    (N.continuousOn_fst_strand r) (fun u hu w hw e => (hN.eq_of_fst_eq hr hr hu hw e).2)
    (fun u hu hm => ⟨fun e => hoff u hu (hcentre _ hm e), (htr _ hm (hoff u hu)).1
      (Or.inr (mem_iUnion.2 ⟨r, u, Ioo_subset_Icc_self hu, rfl⟩))⟩)
    ((P.hasRays (Sum.inl c)).radius.trans_le hρ) hρR hs hin
  rcases hcase with h | h
  · refine Or.inl ⟨hstar.attached_of_mem hN hr (e := false) ?_, h⟩
    exact (U c).within_subset_carrier hρR.le
      (by simpa [RibbonGraphB.level] using h 0 ⟨le_rfl, hs.1⟩)
  · refine Or.inr ⟨hstar.attached_of_mem hN hr (e := true) ?_, h⟩
    exact (U c).within_subset_carrier hρR.le
      (by simpa [RibbonGraphB.level] using h 1 ⟨hs.2, le_rfl⟩)

end RayData

/-- The bases of a boundary coupon meet the line at the ends of its diameter. -/
theorem IsStarred.abs_coord_of_base (P : RayData N U) {c : {c // N.IsOuterCoupon W c}}
    (hc₀ : N.IsLineCoupon c.1) {a : ℝ} (ha : 0 < a) (ha2 : a * 2 < P.core (Sum.inl c))
    (hsq : ∀ x, x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare ↔ x ∈ (U c).chart.source ∧
      Net.maxAbs ((U c).coord x - (U c).centre) ≤ a)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (top : Bool)
    (hd' : depth (N.plaque c.1 (x, RibbonGraphB.level top)) = 1) :
    (U c).coord (N.plaque c.1 (x, RibbonGraphB.level top)) 0 = (U c).centre 0 ∧
      |(U c).coord (N.plaque c.1 (x, RibbonGraphB.level top)) 1 - (U c).centre 1| = a := by
  have hsqc : ∀ {y}, y ∈ N.plaque c.1 '' RibbonGraphB.unitSquare → y ∈ (U c).carrier := by
    intro y hy
    obtain ⟨h1, h2⟩ := (hsq y).1 hy
    refine ⟨h1, ?_⟩
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    have h3 : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
    linarith [Net.norm_le_two_mul_maxAbs ((U c).coord y - (U c).centre)]
  obtain ⟨hline, -⟩ := (hstar.star c).line hc₀
  obtain ⟨x₀, -, hcross, -⟩ := hN.shifted.2.2.1 c.1 hc₀.symm
  have hq := mk_level_mem_unitSquare hx top
  obtain rfl : x = x₀ := (hcross _ hq).1.1 hd'
  have hpc := hsqc (mem_image_of_mem _ hq)
  refine ⟨(hline _ hpc).2.1.1 hd', ?_⟩
  -- the middle line of the square
  set φ : ℝ → ℝ := fun t => (U c).coord (N.plaque c.1 (x, t)) 1 - (U c).centre 1 with hφ
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ RibbonGraphB.unitSquare :=
    fun t ht => ⟨Ioo_subset_Icc_self hx, ht⟩
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1,
      (U c).coord (N.plaque c.1 (x, t)) 0 = (U c).centre 0 := fun t ht =>
    (hline _ (hsqc (mem_image_of_mem _ (hmap t ht)))).2.1.1 ((hcross _ (hmap t ht)).1.2 rfl)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      ((U c).continuousOn_coord.comp ((N.plaque_contMDiffOn c.1).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) hmap)
        fun t ht => hsqc (mem_image_of_mem _ (hmap t ht))))).sub continuousOn_const
  have hφa : ∀ t ∈ Icc (0 : ℝ) 1, |φ t| ≤ a := fun t ht => by
    have := ((hsq _).1 (mem_image_of_mem _ (hmap t ht))).2
    exact le_trans (le_max_right |((U c).coord (N.plaque c.1 (x, t)) - (U c).centre) 0| _) this
  have hφi : InjOn φ (Icc 0 1) := fun t ht t' ht' h => by
    have e : (U c).coord (N.plaque c.1 (x, t)) = (U c).coord (N.plaque c.1 (x, t')) := by
      ext i
      fin_cases i
      · exact (h0 t ht).trans (h0 t' ht').symm
      · exact sub_left_inj.1 h
    have e' := (U c).coord.injOn (by rw [(U c).coord_source]; exact
      (hsqc (mem_image_of_mem _ (hmap t ht))).1) (by rw [(U c).coord_source]; exact
      (hsqc (mem_image_of_mem _ (hmap t' ht'))).1) e
    exact (Prod.mk.inj (N.plaque_injective c.1 c.1 _ (hmap t ht) _ (hmap t' ht') e').2).2
  have hsurj : ∀ y, |y| ≤ a → ∃ t ∈ Icc (0 : ℝ) 1, φ t = y := by
    intro y hy
    set z : Net.Plane := (U c).centre + !₂[0, y] with hz
    obtain ⟨hz0, hz1⟩ : z 0 = (U c).centre 0 ∧ z 1 = (U c).centre 1 + y := by simp [hz]
    have hzb : z ∈ closedBall (U c).centre (U c).radius := by
      rw [mem_closedBall, dist_eq_norm, hz, add_sub_cancel_left]
      have hn : Net.maxAbs (!₂[0, y] : Net.Plane) ≤ a := by simp [Net.maxAbs, hy]
      have h3 : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
      linarith [Net.norm_le_two_mul_maxAbs (!₂[0, y] : Net.Plane)]
    have ht := (U c).mem_target hzb (show 0 ≤ z 0 by rw [hz0]; exact (U c).centre_mem)
    set w := (U c).coord.symm z
    have hwe : (U c).coord w = z := (U c).coord.right_inv ht
    have hws : w ∈ (U c).chart.source := (U c).coord_source ▸ (U c).coord.map_target ht
    have hwc : w ∈ (U c).carrier := ⟨hws, by rw [mem_preimage, hwe]; exact hzb⟩
    have hwsq : w ∈ N.plaque c.1 '' RibbonGraphB.unitSquare :=
      (hsq w).2 ⟨hws, by rw [hwe]; simp [hz, Net.maxAbs, hy]⟩
    obtain ⟨q, hq', hqw⟩ := hwsq
    have hq1 : q.1 = x :=
      (hcross q hq').1.1 (hqw ▸ (hline w hwc).2.1.2 (by rw [hwe, hz0]))
    refine ⟨q.2, hq'.2, ?_⟩
    show (U c).coord (N.plaque c.1 (x, q.2)) 1 - (U c).centre 1 = y
    rw [← hq1, show (q.1, q.2) = q from rfl, hqw, hwe, hz1, add_sub_cancel_left]
  obtain ⟨t₁, ht₁, e₁⟩ := hsurj a (abs_of_pos ha).le
  obtain ⟨t₂, ht₂, e₂⟩ := hsurj (-a) (by rw [abs_neg, abs_of_pos ha])
  show |φ (RibbonGraphB.level top)| = a
  refine le_antisymm (hφa _ (level_mem_Icc top)) ?_
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hφc hφi with hm | hm
  · cases top <;> simp only [RibbonGraphB.level, Bool.false_eq_true, ↓reduceIte]
    · have := hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht₂ ht₂.1
      exact le_trans (by linarith) (neg_le_abs _)
    · have := hm.monotoneOn ht₁ (right_mem_Icc.2 zero_le_one) ht₁.2
      exact le_trans (by linarith) (le_abs_self _)
  · cases top <;> simp only [RibbonGraphB.level, Bool.false_eq_true, ↓reduceIte]
    · have := hm.antitoneOn (left_mem_Icc.2 zero_le_one) ht₁ ht₁.1
      exact le_trans (by linarith) (le_abs_self _)
    · have := hm.antitoneOn ht₂ (right_mem_Icc.2 zero_le_one) ht₂.2
      exact le_trans (by linarith) (neg_le_abs _)

/-- **The ribbons on the line of depth `1`** are those of modules. -/
theorem IsStarred.endsAsModule_of_depth (hlegs : N.HasStraightLegs depth proj)
    (P : RayData N U) {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : depth (N.strand r s).1 = 1) : N.EndsAsModule r := by
  have hr := hN.isPlanar_of_depth hs hd.le
  rcases hN.collar_cases hs hd.le with h | ⟨b, hb⟩ | ⟨c₀, hc₀, e, hleg, hse⟩
  · exact h
  · linarith [((hlegs.line b r hb).2 s hs).1]
  have hc : N.IsOuterCoupon W c₀ := (hN.boundary c₀ hc₀).2
  set c : {c // N.IsOuterCoupon W c} := ⟨c₀, hc⟩
  obtain ⟨a, ha, ha2, hsq, -⟩ := P.square c
  have haR : a < (U c).radius := by
    have h : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
    linarith
  have hacore : a < P.core (Sum.inl c) := by linarith
  have hsqc : ∀ {x}, x ∈ N.plaque c₀ '' RibbonGraphB.unitSquare → x ∈ (U c).carrier := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hsq x).1 hx
    refine ⟨h1, ?_⟩
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    have h3 : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
    linarith [Net.norm_le_two_mul_maxAbs ((U c).coord x - (U c).centre)]
  obtain ⟨hline, -⟩ := (hstar.star c).line hc₀
  -- on the line the squares are segments, their bases at the two ends
  have hend : ∀ {r' : Fin N.graph.ribbons} {e' top : Bool}, (r', e') ∈ N.graph.legs c₀ top →
      depth (N.strand r' (RibbonGraphB.level e')).1 = 1 →
      (U c).coord (N.strand r' (RibbonGraphB.level e')).1 0 = (U c).centre 0 ∧
      |(U c).coord (N.strand r' (RibbonGraphB.level e')).1 1 - (U c).centre 1| = a := by
    intro r' e' top hl hd'
    obtain ⟨x, hx, hp⟩ := N.leg_point hl
    rw [hp] at hd' ⊢
    exact hstar.abs_coord_of_base hN P (c := c) hc₀ ha ha2 hsq hx top hd'
  subst hse
  obtain ⟨hp0, hp1⟩ := hend hleg hd
  set p := (N.strand r (RibbonGraphB.level e)).1 with hp
  set κ := (U c).coord p 1 - (U c).centre 1 with hκ
  -- a point of the line just outside the square, on the same side
  set μ : ℝ := P.core (Sum.inl c) / a with hμ
  have hμ1 : 1 < μ := (one_lt_div ha).2 hacore
  set z : Net.Plane := (U c).centre + !₂[0, μ * κ] with hz
  have hzn : |μ * κ| = P.core (Sum.inl c) := by
    rw [abs_mul, hp1, abs_of_pos (zero_lt_one.trans hμ1), hμ, div_mul_cancel₀ _ ha.ne']
  have hzd : dist z (U c).centre = P.core (Sum.inl c) := by
    rw [dist_eq_norm, hz, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [Real.sqrt_sq_eq_abs] using hzn
  have ht := (U c).mem_target (z := z) (mem_closedBall.2 (hzd.le.trans
    (P.hasRays (Sum.inl c)).lt.le)) (show 0 ≤ z 0 by simp [hz, (U c).centre_mem])
  set w := (U c).coord.symm z with hw
  have hwe : (U c).coord w = z := (U c).coord.right_inv ht
  have hwin : w ∈ (U c).within (P.core (Sum.inl c)) :=
    ⟨(U c).coord_source ▸ (U c).coord.map_target ht, by
      rw [mem_preimage, hwe, mem_closedBall, hzd]⟩
  have hwc := (U c).within_subset_carrier (P.hasRays (Sum.inl c)).lt.le hwin
  have hwd : depth w = 1 := (hline w hwc).2.1.2 (by rw [hwe]; simp [hz])
  rcases hN.shifted.1 w hwd with ⟨r', hr', u, hu, hru⟩ | ⟨c', hc', hq⟩
  swap
  · by_cases hcc : c' = c₀
    · rw [hcc] at hq
      have h2 := ((hsq w).1 hq).2
      rw [hwe] at h2
      have : P.core (Sum.inl c) ≤ a := by
        rw [← hzn]
        refine le_trans ?_ h2
        simp [Net.maxAbs, hz]
      linarith
    · exact absurd hwc (disjoint_left.1 ((hstar.star c).only c' hcc) hq)
  have hru' : (N.strand r' u).1 = w := hru
  have hd' : ∀ v ∈ Icc (0 : ℝ) 1, depth (N.strand r' v).1 = 1 := hN.shifted.2.1 r' hr'
  have hr'p : N.IsPlanar r' := hN.isPlanar_of_depth hu (hd' u hu).le
  suffices key : ∀ e', (r', e') ∈ N.graph.legs c₀ (!e') →
      (∀ v ∈ uIcc (RibbonGraphB.level e') u, v ∈ Icc (0 : ℝ) 1 ∧
        (N.strand r' v).1 ∈ (U c).within (P.core (Sum.inl c))) → N.EndsAsModule r by
    rcases P.confine hN hstar c le_rfl (P.hasRays (Sum.inl c)).lt hu (hru' ▸ hwin) with
      ⟨hl, h⟩ | ⟨hl, h⟩
    · refine key false hl fun v hv => ?_
      rw [uIcc_of_le (by simpa [RibbonGraphB.level] using hu.1)] at hv
      simp only [RibbonGraphB.level, mem_Icc] at hv ⊢
      exact ⟨⟨by simpa using hv.1, hv.2.trans hu.2⟩, h v ⟨by simpa using hv.1, hv.2⟩⟩
    · refine key true hl fun v hv => ?_
      rw [uIcc_of_ge (by simpa [RibbonGraphB.level] using hu.2)] at hv
      simp only [RibbonGraphB.level, mem_Icc] at hv ⊢
      exact ⟨⟨hu.1.trans hv.1, by simpa using hv.2⟩, h v ⟨hv.1, by simpa using hv.2⟩⟩
  intro e' hl hJ
  obtain ⟨hq0, hq1⟩ := hend hl (hd' _ (level_mem_Icc e'))
  set g : ℝ → ℝ := fun v => (U c).coord (N.strand r' v).1 1 - (U c).centre 1 with hg
  have hgc : ContinuousOn g (uIcc (RibbonGraphB.level e') u) :=
    (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      ((U c).continuousOn_coord.comp ((N.continuousOn_fst_strand r').mono fun v hv => (hJ v hv).1)
        fun v hv => (U c).within_subset_carrier (P.hasRays (Sum.inl c)).lt.le
          (hJ v hv).2))).sub continuousOn_const
  have hgu : g u = μ * κ := by
    show (U c).coord (N.strand r' u).1 1 - _ = _
    rw [hru', hwe]
    simp [hz]
  have hκ0 : κ ≠ 0 := fun h => by
    rw [h, abs_zero] at hp1
    exact ha.ne hp1
  -- the ribbon does not cross the square, so it comes from the point `p`
  have hsame : g (RibbonGraphB.level e') = κ := by
    rcases abs_eq_abs.1 (hq1.trans hp1.symm) with h | h
    · exact h
    exfalso
    have h0 : (0 : ℝ) ∈ uIcc (g (RibbonGraphB.level e')) (g u) := by
      rw [hgu, show g (RibbonGraphB.level e') = -κ from h, mem_uIcc]
      rcases lt_or_gt_of_ne hκ0 with hneg | hpos
      · exact Or.inr ⟨by nlinarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by nlinarith⟩
    obtain ⟨v, hv, hv0⟩ := intermediate_value_uIcc hgc h0
    have hvin := (U c).within_subset_carrier (P.hasRays (Sum.inl c)).lt.le (hJ v hv).2
    have hvsq : (N.strand r' v).1 ∈ N.plaque c₀ '' RibbonGraphB.unitSquare := by
      refine (hsq _).2 ⟨hvin.1, ?_⟩
      have h1 : (U c).coord (N.strand r' v).1 1 - (U c).centre 1 = 0 := hv0
      have h2 := (hline _ hvin).2.1.1 (hd' v (hJ v hv).1)
      simp [Net.maxAbs, h1, h2, ha.le]
    obtain ⟨q, hq, hqe⟩ := hvsq
    obtain ⟨e'', top'', hl'', hve, -⟩ :=
      exists_level_of_mem_plaque (hJ v hv).1 (hN.slice r' hr'p v (hJ v hv).1) hq hqe.symm
    have h3 := (hend hl'' (hd' _ (level_mem_Icc e''))).2
    rw [← hve, show (U c).coord (N.strand r' v).1 1 - (U c).centre 1 = 0 from hv0, abs_zero] at h3
    exact ha.ne h3
  have hpt : (N.strand r' (RibbonGraphB.level e')).1 = p := by
    refine (U c).coord.injOn (by rw [(U c).coord_source]; exact
        (hsqc (point_mem_plaque_of_mem_legs hl)).1)
      (by rw [(U c).coord_source]; exact (hsqc (point_mem_plaque_of_mem_legs hleg)).1) ?_
    ext i
    fin_cases i
    · exact hq0.trans hp0.symm
    · exact sub_left_inj.1 (hsame.trans hκ)
  exact (hN.eq_of_fst_eq hr'p hr (level_mem_Icc e') hs hpt).1 ▸ hr'

end DefectTQFT.FRS.Network

end
