/-
The prepared network with the fragments of the pushed bend spliced in.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Crossing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.InsertionDisc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Copy

/-!
# Splices with the pushed fragments

A splice of the model fragments with the bend pushed down into a prepared network whose pairs are
vertices keeps in each frame the fragment and outside the network.  Its ribbons are those of the
fragments, save the two at each insertion which cross the frontier of the region, and those of
the network which run outside, each of which begins or ends with one of these two.

## Main definitions

* `DefectTQFT.FRS.slitModel`: the model with the bend pushed down.
* `DefectTQFT.FRS.Network.IsSlitSplice`: the splice with what it is made from.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.ribbon_cases`: the two sorts of ribbons.
* `DefectTQFT.FRS.Network.IsSlitSplice.coupon_cases`: the two sorts of coupons.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

theorem fieldRect_subset_coreRect : fieldRect ⊆ coreRect :=
  prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))

theorem mem_coreRect_of_discSq {q : ℝ × ℝ} (h : discSq q ≤ 25) : q ∈ coreRect := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_of_discSq_le h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ExitCoupon.rectSet_subset_coreRect (c : ExitCoupon) : c.rectSet ⊆ coreRect := by
  have := chartEps_pos
  have := chartEps_le
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  cases c <;> simp only [ExitCoupon.rect] at h1 h2 h3 h4 <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ExitCoupon.image_modelSquare (c : ExitCoupon) :
    c.modelSquare '' unitSquare = c.rectSet := by
  obtain ⟨-, hw, -, hh⟩ := c.rect_bounds
  refine Subset.antisymm (image_subset_iff.2 fun q hq => c.modelSquare_mem hq) fun q hq => ?_
  refine ⟨((q.1 - c.rect.1.1) / (c.rect.1.2 - c.rect.1.1),
    (q.2 - c.rect.2.1) / (c.rect.2.2 - c.rect.2.1)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [hq.1.1]) (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith [hq.1.2])
  · exact div_nonneg (by linarith [hq.2.1]) (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith [hq.2.2])
  · simp only [ExitCoupon.modelSquare]
    rw [div_mul_cancel₀ _ (by linarith : c.rect.1.2 - c.rect.1.1 ≠ 0),
      div_mul_cancel₀ _ (by linarith : c.rect.2.2 - c.rect.2.1 ≠ 0)]
    simp

namespace ExitRibbon

/-- The level of the point over which a ribbon of the model is at a time. -/
def drawnLevel (r : ExitRibbon) (s : ℝ) : ℝ :=
  match r.side with
  | some _ => columnProfile s
  | none => r.modelLevel s

theorem drawnLevel_mem (r : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r.drawnLevel s ∈ Icc r.drawnSpan.1 r.drawnSpan.2 := by
  cases r
  case left => exact columnProfile_mem_Icc hs
  case right => exact columnProfile_mem_Icc hs
  all_goals exact modelLevel_mem _ hs

theorem monotone_drawnLevel (r : ExitRibbon) : Monotone r.drawnLevel := by
  intro x y h
  cases r
  case left => exact monotone_columnProfile h
  case right => exact monotone_columnProfile h
  all_goals
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sub_pos.2 (modelSpan_lt _)).le)

theorem drawnLevel_level (r : ExitRibbon) (e : Bool) :
    r.drawnLevel (level e) = bif e then r.drawnSpan.2 else r.drawnSpan.1 := by
  cases r
  case left =>
    cases e
    · exact columnProfile_of_le (by norm_num [level])
    · simpa [level] using! columnProfile_one
  case right =>
    cases e
    · exact columnProfile_of_le (by norm_num [level])
    · simpa [level] using! columnProfile_one
  all_goals exact modelLevel_level _ e

theorem image_drawnLevel (r : ExitRibbon) :
    r.drawnLevel '' Icc 0 1 = Icc r.drawnSpan.1 r.drawnSpan.2 := by
  refine Subset.antisymm (image_subset_iff.2 fun s hs => r.drawnLevel_mem hs) ?_
  have hc : Continuous r.drawnLevel := by
    cases r
    case left => exact contDiff_columnProfile.continuous
    case right => exact contDiff_columnProfile.continuous
    all_goals exact continuous_const.add (continuous_id.mul continuous_const)
  have h0 := r.drawnLevel_level false
  have h1 := r.drawnLevel_level true
  simp only [level, cond_false, cond_true, if_true, if_false, Bool.false_eq_true] at h0 h1
  have := intermediate_value_Icc zero_le_one hc.continuousOn
  rwa [h0, h1] at this

/-- The ribbons which stay in the region are drawn in it. -/
theorem graphPoint_mem_coreRect {r : ExitRibbon} (hr : r ≠ .into ∧ r ≠ .out) {y : ℝ}
    (hy : y ∈ Icc r.drawnSpan.1 r.drawnSpan.2) : r.graphPoint y ∈ coreRect := by
  obtain ⟨h1, h2⟩ := hr
  by_cases hf : r = .fanRight ∧ (39 / 10 : ℝ) ≤ y
  · obtain ⟨rfl, h⟩ := hf
    obtain ⟨hy1, hy2⟩ : (63 / 20 : ℝ) ≤ y ∧ y ≤ 49 / 10 := hy
    obtain ⟨⟨g1, g2⟩, -⟩ := fanPath_sub_mem (y := y) ⟨hy1, hy2⟩
    rw [lineShift_of_ge (by linarith)] at g1 g2
    simp only [ExitRibbon.graphPoint, ExitRibbon.modelPlace, ExitRibbon.place]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine mem_coreRect_of_discSq ?_
  cases r
  case into => exact absurd rfl h1
  case out => exact absurd rfl h2
  case exit => linarith [(ExitRibbon.discSq_exit hy).1]
  case fanLeft => linarith [(ExitRibbon.discSq_fanLeft hy).2]
  case fanRight =>
    linarith [(ExitRibbon.discSq_fanRight hy).2.1 (le_of_lt (not_le.1 fun h => hf ⟨rfl, h⟩))]
  all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy (by simp)]

end ExitRibbon

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} (h₀ : IsColumnData D F m κ)

/-- The model fragments with the bend pushed down. -/
abbrev slitModel : Network X :=
  fragmentModel isBend_slitBend h₀

/-- A ribbon of that model. -/
abbrev slitRibbon (b : X.Bulk) (r : ExitRibbon) : Fin (slitModel h₀).graph.ribbons :=
  fragmentRibbon isBend_slitBend h₀ b r

/-- A coupon of that model. -/
abbrev slitCoupon (b : X.Bulk) (c : ExitCoupon) : Fin (slitModel h₀).graph.coupons :=
  fragmentCoupon isBend_slitBend h₀ b c

theorem slitRibbon_injective {b b' : X.Bulk} {r r' : ExitRibbon}
    (h : slitRibbon h₀ b r = slitRibbon h₀ b' r') : b = b' ∧ r = r' := by
  have e := congrArg (fragmentName isBend_slitBend h₀) h
  rw [fragmentName_ribbon, fragmentName_ribbon] at e
  exact Prod.mk.inj e

/-- The point of the world sheet under a ribbon of the model. -/
theorem slitModel_point (b : X.Bulk) (r : ExitRibbon) (s : ℝ) :
    ((slitModel h₀).strand (slitRibbon h₀ b r) s).1 = F b (r.graphPoint (r.drawnLevel s)) := by
  rw [(fragmentModel_strand isBend_slitBend h₀ b r).1]
  cases r <;> rfl

theorem slitModel_plaque_image (b : X.Bulk) (c : ExitCoupon) :
    (slitModel h₀).plaque (slitCoupon h₀ b c) '' unitSquare = F b '' c.rectSet := by
  rw [(fragmentModel_plaque isBend_slitBend h₀ b c).1, ← c.image_modelSquare, image_image]

theorem slitModel_mem_legs {b : X.Bulk} {c : ExitCoupon} {top : Bool}
    {ρ : Fin (slitModel h₀).graph.ribbons} {e : Bool} :
    (ρ, e) ∈ (slitModel h₀).graph.legs (slitCoupon h₀ b c) top ↔
      ∃ r ∈ c.modelLegs top, ρ = slitRibbon h₀ b r ∧ e = !top := by
  rw [show (slitModel h₀).graph.legs (slitCoupon h₀ b c) top = _ from
    fragmentModel_legs isBend_slitBend h₀ b c top]
  exact List.mem_map.trans
    ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
      fun ⟨r, hr, h, h'⟩ => ⟨r, hr, Prod.ext h.symm h'.symm⟩⟩

/-- The ribbons which cross the frontier of the region. -/
theorem slitModel_outsideTimes_eq_empty (b : X.Bulk) {r : ExitRibbon}
    (hr : r ≠ .into ∧ r ≠ .out) :
    (slitModel h₀).outsideTimes (fragmentRegion F) (slitRibbon h₀ b r) = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs => hs.2 ?_
  rw [slitModel_point]
  exact mem_iUnion.2 ⟨b, _, ExitRibbon.graphPoint_mem_coreRect hr (r.drawnLevel_mem hs.1), rfl⟩

theorem slitModel_into_start (b : X.Bulk) :
    (0 : ℝ) ∈ (slitModel h₀).outsideTimes (fragmentRegion F) (slitRibbon h₀ b .into) := by
  refine ⟨left_mem_Icc.2 zero_le_one, fun h => ?_⟩
  rw [slitModel_point] at h
  have e : ExitRibbon.into.drawnLevel 0 = -10 := by
    simpa [RibbonGraphB.level, ExitRibbon.drawnSpan, ExitRibbon.modelSpan] using
      ExitRibbon.into.drawnLevel_level false
  rw [e] at h
  have h2 : slitBend (-10) = 2 := slitBend_of_le (by norm_num)
  have hg : ExitRibbon.into.graphPoint (-10) = (2, -10) := Prod.ext h2 rfl
  have hm : ((2 : ℝ), (-10 : ℝ)) ∈ frameRect := by norm_num [frameRect]
  rw [hg, mem_fragmentRegion_iff (fun b b' h => h₀.disjoint b b' h) ((F b).rect_subset hm)] at h
  norm_num at h

theorem slitModel_out_end (b : X.Bulk) :
    (1 : ℝ) ∈ (slitModel h₀).outsideTimes (fragmentRegion F) (slitRibbon h₀ b .out) := by
  refine ⟨right_mem_Icc.2 zero_le_one, fun h => ?_⟩
  rw [slitModel_point] at h
  have e : ExitRibbon.out.drawnLevel 1 = 8 := by
    simpa [RibbonGraphB.level, ExitRibbon.drawnSpan, ExitRibbon.modelSpan] using
      ExitRibbon.out.drawnLevel_level true
  rw [e] at h
  have hg : ExitRibbon.out.graphPoint 8 = (2, 8) := rfl
  have hm : ((2 : ℝ), (8 : ℝ)) ∈ frameRect := by norm_num [frameRect]
  rw [hg, mem_fragmentRegion_iff (fun b b' h => h₀.disjoint b b' h) ((F b).rect_subset hm)] at h
  norm_num at h

namespace Network

variable {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}

/-- A splice of the pushed fragments into a prepared network with standard columns. -/
structure IsSlitSplice (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier)
    (N H : Network X) : Prop where
  prepared : N.IsPrepared D depth proj F
  columns : N.HasStandardColumns D F m κ
  model_spliceable : (slitModel h₀).IsSpliceable (fragmentRegion F) (fragmentBand F)
  old_spliceable : N.unpaired.IsSpliceable (fragmentRegion F) (fragmentBand F)
  splice : IsSplice (fragmentRegion F) (slitModel h₀) N.unpaired H

variable {N H : Network X}

/-- A coupon of a prepared network near the region is the field of an insertion. -/
theorem IsPrepared.exists_bulkField (hN : N.IsPrepared D depth proj F) {c : Fin N.graph.coupons}
    {x : X.carrier} (hx : x ∈ N.plaque c '' unitSquare)
    (hx' : x ∈ closure (fragmentRegion F)) : ∃ b, N.kind c = .bulkField b := by
  obtain ⟨b, hb⟩ := mem_iUnion.1 (closure_fragmentRegion_subset F hx')
  by_contra hne
  exact disjoint_left.1 ((hN.clear b).coupon c fun e => hne ⟨b, e⟩) hx hb

theorem IsPrepared.bulkField_subset (hN : N.IsPrepared D depth proj F) {c : Fin N.graph.coupons}
    {b : X.Bulk} (hk : N.kind c = .bulkField b) :
    N.plaque c '' unitSquare ⊆ fragmentRegion F := by
  rintro _ ⟨q, hq, rfl⟩
  rw [(hN.clear b).field c hk q hq]
  refine mem_iUnion.2 ⟨b, _, fieldRect_subset_coreRect ?_, rfl⟩
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- A standard column is in the region. -/
theorem HasStandardColumns.mem_fragmentRegion (hcol : N.HasStandardColumns D F m κ)
    {b : X.Bulk} {above : Bool} {r : Fin N.graph.ribbons} (h : N.IsVertical b above r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (N.strand r s).1 ∈ fragmentRegion F := by
  obtain ⟨q, -, he, hq⟩ := hcol.strand_fst h hs
  exact he ▸ mem_iUnion.2 ⟨b, q, ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    by linarith [hq.2.1], by linarith [hq.2.2]⟩, rfl⟩

/-- A planar ribbon which starts in the region leaves a field and ends at an edge. -/
theorem IsPrepared.start_mem (hN : N.IsPrepared D depth proj F)
    {r : Fin N.graph.ribbons} (hp : N.IsPlanar r)
    (h : (N.strand r 0).1 ∈ fragmentRegion F) :
    N.colouring.ribbon r = A ∧ N.EndsAtEdge r := by
  obtain ⟨hshape, -, -, -, htarget, hfree⟩ := hN.assembled
  have hnf : ¬ N.graph.IsFree (r, false) := fun hf => by
    rcases ((hfree r false).1 hf).2 with ⟨p, above, hv⟩ | ⟨b, hl⟩
    · exact hp p above hv
    · obtain ⟨b', q, hq, e⟩ := mem_iUnion.1 h
      have hi := (F b').mapsTo_interior ((F b').rect_subset (coreRect_subset hq))
      rw [e, (hN.leg b r hl).1] at hi
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (X.bdryPt_boundary b)
  simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hnf
  obtain ⟨c, top, hmem⟩ := hnf
  obtain ⟨b, hk⟩ := hN.exists_bulkField (x := (N.strand r 0).1)
    (by simpa [level] using point_mem_plaque_of_mem_legs hmem) (subset_closure h)
  obtain ⟨bot, tp, ⟨hb, ht⟩, hbc, htc, -⟩ := hshape c
  rw [hk] at htc
  obtain ⟨r₀, rfl⟩ := List.length_eq_one_iff.1
    (show tp.length = 1 by simpa [CouponKind.top] using congrArg List.length htc)
  cases top
  · rw [hb] at hmem
    obtain ⟨_, -, e⟩ := List.mem_map.1 hmem
    simp at e
  · rw [ht] at hmem
    obtain rfl : r = r₀ := by simpa using hmem
    refine ⟨by simpa [CouponKind.top] using htc, ?_⟩
    have := htarget c 0 r (by rw [ht]; rfl)
    simpa [HasTarget, hk] using this

/-- A planar ribbon which ends in the region ends in the middle of a field. -/
theorem IsPrepared.end_mem (hN : N.IsPrepared D depth proj F)
    {r : Fin N.graph.ribbons} (hp : N.IsPlanar r)
    (h : (N.strand r 1).1 ∈ fragmentRegion F) :
    ∃ b, N.EndsAtBulk b r := by
  obtain ⟨hshape, -, -, -, -, hfree⟩ := hN.assembled
  have hnf : ¬ N.graph.IsFree (r, true) := fun hf => by simpa using ((hfree r true).1 hf).1
  simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hnf
  obtain ⟨c, top, hmem⟩ := hnf
  obtain ⟨b, hk⟩ := hN.exists_bulkField (x := (N.strand r 1).1)
    (by simpa [level] using point_mem_plaque_of_mem_legs hmem) (subset_closure h)
  obtain ⟨bot, tp, ⟨hb, ht⟩, hbc, -, -⟩ := hshape c
  rw [hk] at hbc
  cases top
  swap
  · rw [ht] at hmem
    obtain ⟨_, -, e⟩ := List.mem_map.1 hmem
    simp at e
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  have hlt : i < 3 := by
    have h2 := (List.getElem?_eq_some_iff.1 hi).1
    simp only [hb, List.length_map] at h2
    have h3 : bot.length = 3 := by simpa [CouponKind.bottom] using congrArg List.length hbc
    omega
  interval_cases i
  · exact absurd ⟨c, hk, by simpa using hi⟩ (hp b true)
  · exact ⟨b, c, hk, hi⟩
  · exact absurd ⟨c, hk, by simpa using hi⟩ (hp b false)

namespace IsSlitSplice

variable {h₀} (hS : IsSlitSplice h₀ depth proj N H)

include hS

theorem old_planar_of_outside {r' : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (N.strand r' s).1 ∉ fragmentRegion F) : N.IsPlanar r' := fun _ _ hv =>
  h (hS.columns.mem_fragmentRegion hv hs)

/-- **The two sorts of ribbons**: those of a fragment inside, and those which continue planar
ribbons of the network. -/
theorem ribbon_cases (r : Fin H.graph.ribbons) :
    (∃ b ρ, ρ ≠ ExitRibbon.into ∧ ρ ≠ ExitRibbon.out ∧
      H.strand r = (slitModel h₀).strand (slitRibbon h₀ b ρ) ∧
      H.framing r = (slitModel h₀).framing (slitRibbon h₀ b ρ) ∧
      H.colouring.ribbon r = (slitModel h₀).colouring.ribbon (slitRibbon h₀ b ρ)) ∨
    ∃ (r' : Fin N.graph.ribbons) (a c : ℝ) (σ : ℝ → ℝ),
      H.colouring.ribbon r = N.colouring.ribbon r' ∧ N.IsPlanar r' ∧
      IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r) (H.framing r)
        a c σ := by
  rcases hS.splice.ribbon r with ⟨ρ, hT, e1, e2, e3⟩ | ⟨r', a, c, σ, ecol, hs⟩
  · obtain ⟨b, ρ, rfl⟩ := exists_fragmentRibbon isBend_slitBend h₀ ρ
    refine Or.inl ⟨b, ρ, ?_, ?_, e1, e2, e3⟩ <;> rintro rfl
    · exact (hT ▸ slitModel_into_start h₀ b : (0 : ℝ) ∈ (∅ : Set ℝ))
    · exact (hT ▸ slitModel_out_end h₀ b : (1 : ℝ) ∈ (∅ : Set ℝ))
  · obtain ⟨hI, hout⟩ := hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)
    exact Or.inr ⟨r', a, c, σ, ecol, hS.old_planar_of_outside hI hout, hs⟩

variable {r : Fin H.graph.ribbons} {r' : Fin N.graph.ribbons} {a c : ℝ} {σ : ℝ → ℝ}

omit hS in
/-- Inside the region a continued ribbon begins with `out` or ends with `into`. -/
theorem _root_.DefectTQFT.FRS.Network.IsSplicedStrand.exists_slit
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hin : (H.strand r τ).1 ∈ fragmentRegion F) :
    ∃ b ρ, ∃ s ∈ Icc (0 : ℝ) 1,
      SameAt (H.strand r) (H.framing r) τ ((slitModel h₀).strand (slitRibbon h₀ b ρ))
        ((slitModel h₀).framing (slitRibbon h₀ b ρ)) s ∧
      N.colouring.ribbon r' = (slitModel h₀).colouring.ribbon (slitRibbon h₀ b ρ) ∧
      ((τ < a ∧ ρ = ExitRibbon.out) ∨ (c < τ ∧ ρ = ExitRibbon.into)) := by
  obtain ⟨ρ₁, s, hs', -, hcol, hsame, hside⟩ := hs.exists_inside hτ hin
  obtain ⟨b, ρ, rfl⟩ := exists_fragmentRibbon isBend_slitBend h₀ ρ₁
  refine ⟨b, ρ, s, hs', hsame, hcol.symm, ?_⟩
  rcases hside with ⟨hlt, u, hu, hsu, -, hle⟩ | ⟨hlt, u, hu, hsu, -, hle⟩
  all_goals
    have h2 : ρ = .into ∨ ρ = .out := by
      by_contra hne
      rw [not_or] at hne
      rw [slitModel_outsideTimes_eq_empty h₀ b hne] at hu
      exact hu
  · refine Or.inl ⟨hlt, h2.resolve_left ?_⟩
    rintro rfl
    have h3 : u ≤ 0 := hle (slitModel_into_start h₀ b)
    linarith [hs'.1]
  · refine Or.inr ⟨hlt, h2.resolve_right ?_⟩
    rintro rfl
    have h3 : (1 : ℝ) ≤ u := hle (slitModel_out_end h₀ b)
    linarith [hs'.2]

/-- A continued ribbon starts and ends in the region exactly when its source does. -/
theorem end_mem_iff
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) :
    ((H.strand r 0).1 ∈ fragmentRegion F ↔ 0 < a) ∧
      (0 < a ↔ (N.strand r' 0).1 ∈ fragmentRegion F) ∧
      ((H.strand r 1).1 ∈ fragmentRegion F ↔ c < 1) ∧
      (c < 1 ↔ (N.strand r' 1).1 ∈ fragmentRegion F) := by
  have hO := isOpen_fragmentRegion F
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr : ∀ x ∈ Icc (0 : ℝ) 1, (N.strand r' x).1 ∉ fragmentRegion F ↔ x ∈ Icc (σ a) (σ c) :=
    fun x hx => ⟨fun h => hs.range ▸ (⟨hx, h⟩ : x ∈ N.unpaired.outsideTimes _ r'),
      fun h => (hs.range ▸ h : x ∈ N.unpaired.outsideTimes _ r').2⟩
  have hσa := (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1
  have hσc := (hs.mem_outsideTimes (right_mem_Icc.2 hs.lt.le)).1
  have hac : σ a ≤ σ c := hs.strictMono.monotoneOn (left_mem_Icc.2 hs.lt.le)
    (right_mem_Icc.2 hs.lt.le) hs.lt.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← not_iff_not, hs.outside 0 h01, not_lt]
    exact ⟨fun h => h.1, fun h => ⟨h, hs.nonneg.trans hs.lt.le⟩⟩
  · rw [← not_iff_not, hr 0 h01, not_lt]
    constructor
    · intro h
      have ha : a = 0 := le_antisymm h hs.nonneg
      exact ⟨(hs.start ha).le, hσc.1⟩
    · intro h
      exact ((hs.start_iff hS.old_spliceable hS.model_spliceable hO).2
        (le_antisymm h.1 hσa.1)).le
  · rw [← not_iff_not, hs.outside 1 h11, not_lt]
    exact ⟨fun h => h.2, fun h => ⟨hs.lt.le.trans hs.le_one, h⟩⟩
  · rw [← not_iff_not, hr 1 h11, not_lt]
    constructor
    · intro h
      have hc : c = 1 := le_antisymm hs.le_one h
      exact ⟨hσa.2, (hs.finish hc).ge⟩
    · intro h
      exact ((hs.finish_iff hS.old_spliceable hS.model_spliceable hO).2
        (le_antisymm hσc.2 h.2)).ge

omit hS in
/-- Outside the region a continued ribbon follows its source, and the ends follow ends. -/
theorem _root_.DefectTQFT.FRS.Network.IsSplicedStrand.source_eq
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hout : (H.strand r τ).1 ∉ fragmentRegion F) {r'' : Fin N.graph.ribbons} {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) (e : H.strand r τ = N.strand r'' s) :
    r'' = r' ∧ s = σ τ ∧ τ ∈ Icc a c := by
  have hm := (hs.outside τ hτ).1 hout
  obtain ⟨h1, h2⟩ := N.strand_injective r'' r' s hs' (σ τ) (hs.mem_outsideTimes hm).1
    (e.symm.trans (hs.same τ hm).1)
  exact ⟨h1, h2, hm⟩

/-- The coupons are those of the fragments and those of the network outside the frames. -/
theorem coupon_cases (d : Fin H.graph.coupons) :
    (∃ b e, IsCopy H d (slitModel h₀) (slitCoupon h₀ b e)) ∨
    ∃ d₀, IsCopy H d N.unpaired d₀ ∧ ∀ b, N.kind d₀ ≠ .bulkField b := by
  rcases hS.splice.coupon d with ⟨-, c₀, hc⟩ | ⟨hd, d₀, hd₀⟩
  · obtain ⟨b, e, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c₀
    exact Or.inl ⟨b, e, hc⟩
  · refine Or.inr ⟨d₀, hd₀, fun b hk => ?_⟩
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [RibbonGraphB.unitSquare]
    exact hd.notMem_of_mem_left (mem_image_of_mem _ hq)
      (hd₀.plaque ▸ subset_closure (hS.prepared.bulkField_subset hk (mem_image_of_mem _ hq)))

theorem exists_model_copy (b : X.Bulk) (e : ExitCoupon) :
    ∃ d, IsCopy H d (slitModel h₀) (slitCoupon h₀ b e) := by
  refine hS.splice.coupon_in _ ?_
  rw [slitModel_plaque_image]
  exact fun x ⟨q, hq, hx⟩ => mem_iUnion.2 ⟨b, q, e.rectSet_subset_coreRect hq, hx⟩

/-- Coupons away from the fields stay. -/
theorem exists_old_copy {d₀ : Fin N.graph.coupons} (hne : ∀ b, N.kind d₀ ≠ .bulkField b) :
    ∃ d, IsCopy H d N.unpaired d₀ :=
  hS.splice.coupon_out d₀ (disjoint_left.2 fun _ hx hx' =>
    Exists.elim (hS.prepared.exists_bulkField hx hx') hne)

end IsSlitSplice

end Network

end DefectTQFT.FRS

end
