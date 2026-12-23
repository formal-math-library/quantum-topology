/-
The ends of the ribbons of a splice with the pushed fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitSplice

/-!
# Ends in a splice with the pushed fragments

A ribbon of a fragment ends as in the fragment; one which continues a ribbon of the network begins
with the middle line above a field or where that ribbon begins, and ends at the lower edge of a
fragment or where that ribbon ends.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.endsAt_outer_iff`: ends at boundary coupons are inherited.
* `DefectTQFT.FRS.Network.IsSlitSplice.isVertical_iff`: the vertical ribbons.
* `DefectTQFT.FRS.Network.IsSlitSplice.free`: the free ends.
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

/-- The kind is that of a coupon of the boundary. -/
def CouponKind.IsOuter (x : CouponKind X) : Prop :=
  (∃ y, x = .boundaryVertex y) ∨ ∃ b, x = .boundaryField b

omit [RightRigidCategory C] in
theorem not_isOuter_fragmentKind (b : X.Bulk) (e : ExitCoupon) :
    ¬ (BulkFrame.fragmentKind b e).IsOuter := by
  cases e <;> simp [BulkFrame.fragmentKind, CouponKind.IsOuter]

variable (h₀ : IsColumnData D F m κ)

/-- Where the ribbons of the model end. -/
theorem slitModel_endsAt_iff (b : X.Bulk) (ρ : ExitRibbon) (P : CouponKind X → Prop) (i : ℕ) :
    (∃ c, P ((slitModel h₀).kind c) ∧
        ((slitModel h₀).graph.legs c false)[i]? = some (slitRibbon h₀ b ρ, true)) ↔
      ∃ e, P (BulkFrame.fragmentKind b e) ∧ e.below[i]? = some ρ := by
  constructor
  · rintro ⟨c, hP, hc⟩
    obtain ⟨b', e, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c
    rw [show (slitModel h₀).graph.legs (fragmentCoupon isBend_slitBend h₀ b' e) false = _ from
      fragmentModel_legs isBend_slitBend h₀ b' e false] at hc
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hc)
    obtain ⟨rfl, rfl⟩ := slitRibbon_injective h₀ (congrArg Prod.fst he)
    exact ⟨e, (fragmentModel_plaque isBend_slitBend h₀ b' e).2 ▸ hP, hr⟩
  · rintro ⟨e, hP, he⟩
    refine ⟨slitCoupon h₀ b e, (fragmentModel_plaque isBend_slitBend h₀ b e).2.symm ▸ hP, ?_⟩
    rw [show (slitModel h₀).graph.legs (slitCoupon h₀ b e) false = _ from
      fragmentModel_legs isBend_slitBend h₀ b e false]
    refine (List.getElem?_map ..).trans ?_
    rw [show (e.modelLegs false)[i]? = some ρ from he]
    rfl

/-- The free ends of the model. -/
theorem slitModel_isFree_iff (b : X.Bulk) (ρ : ExitRibbon) (e : Bool) :
    (slitModel h₀).graph.IsFree (slitRibbon h₀ b ρ, e) ↔
      (ρ = .out ∧ e = true) ∨ (e = false ∧ (ρ = .left ∨ ρ = .right ∨ ρ = .into)) := by
  have h : (slitModel h₀).graph.IsFree (slitRibbon h₀ b ρ, e) ↔
      ∀ c : ExitCoupon, ρ ∉ c.modelLegs (!e) := by
    refine ⟨fun hf c hc => hf.2 (slitCoupon h₀ b c) (!e)
      ((slitModel_mem_legs h₀).2 ⟨ρ, hc, rfl, by simp⟩), fun hf => ⟨(slitModel h₀).annular_eq _,
        fun c top hc => ?_⟩⟩
    obtain ⟨b', d, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c
    obtain ⟨r, hr, e1, rfl⟩ := (slitModel_mem_legs h₀).1 hc
    obtain ⟨rfl, rfl⟩ := slitRibbon_injective h₀ e1
    exact hf d (by simpa using hr)
  rw [h]
  cases e <;> cases ρ <;> decide

namespace Network.IsSlitSplice

variable {h₀} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {N H : Network X}
  (hS : IsSlitSplice h₀ depth proj N H)

variable {r : Fin H.graph.ribbons} {b : X.Bulk} {ρ : ExitRibbon}
  {r' : Fin N.graph.ribbons} {a c : ℝ} {σ : ℝ → ℝ}

omit hS in
/-- A ribbon which stays in the region. -/
theorem inner_mem (hρ : ρ ≠ .into ∧ ρ ≠ .out)
    (e : H.strand r = (slitModel h₀).strand (slitRibbon h₀ b ρ)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (H.strand r s).1 ∈ fragmentRegion F := by
  rw [e, slitModel_point]
  exact mem_iUnion.2 ⟨b, _, ExitRibbon.graphPoint_mem_coreRect hρ (ρ.drawnLevel_mem hs), rfl⟩

include hS

/-- A continued ribbon which begins in the region begins as `out`. -/
theorem start_in
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (ha : 0 < a) :
    (H.strand r 0).1 ∈ fragmentRegion F ∧
      ∃ b, H.strand r 0 = (slitModel h₀).strand (slitRibbon h₀ b .out) 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hin := (hS.end_mem_iff hs).1.2 ha
  obtain ⟨b, ρ, s, hsI, hsame, -, hside⟩ := hs.exists_slit h01 hin
  obtain ⟨rfl⟩ : ρ = .out := by
    rcases hside with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · linarith [hs.lt]
  rcases hS.splice.exists_source_level r false with ⟨-, ρ', -, hsame'⟩ | ⟨hout, -⟩
  · refine ⟨hin, b, ?_⟩
    obtain ⟨rfl, h⟩ := (slitModel h₀).strand_injective (slitRibbon h₀ b .out) ρ' s hsI 0 h01
      (hsame.1.symm.trans hsame'.1)
    exact hsame'.1
  · exact absurd hin hout

/-- A continued ribbon which ends in the region ends as `into`. -/
theorem finish_in
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (hc : c < 1) :
    (H.strand r 1).1 ∈ fragmentRegion F ∧
      ∃ b, H.strand r 1 = (slitModel h₀).strand (slitRibbon h₀ b .into) 1 := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hin := (hS.end_mem_iff hs).2.2.1.2 hc
  obtain ⟨b, ρ, s, hsI, hsame, -, hside⟩ := hs.exists_slit h11 hin
  obtain ⟨rfl⟩ : ρ = .into := by
    rcases hside with ⟨h, -⟩ | ⟨-, h⟩
    · linarith [hs.lt, hs.le_one]
    · exact h
  rcases hS.splice.exists_source_level r true with ⟨-, ρ', -, hsame'⟩ | ⟨hout, -⟩
  · refine ⟨hin, b, ?_⟩
    obtain ⟨rfl, h⟩ := (slitModel h₀).strand_injective (slitRibbon h₀ b .into) ρ' s hsI 1 h11
      (hsame.1.symm.trans hsame'.1)
    exact hsame'.1
  · exact absurd hin hout

/-- A continued ribbon which begins outside begins as its source. -/
theorem start_out
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (ha : a = 0) :
    (H.strand r 0).1 ∉ fragmentRegion F ∧ H.strand r 0 = N.strand r' 0 := by
  refine ⟨fun h => ha.not_gt ((hS.end_mem_iff hs).1.1 h), ?_⟩
  have h := (hs.same a (left_mem_Icc.2 hs.lt.le)).1
  rwa [hs.start ha, ha] at h

/-- A continued ribbon which ends outside ends as its source. -/
theorem finish_out
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (hc : c = 1) :
    (H.strand r 1).1 ∉ fragmentRegion F ∧ H.strand r 1 = N.strand r' 1 := by
  refine ⟨fun h => hc.not_lt ((hS.end_mem_iff hs).2.2.1.1 h), ?_⟩
  have h := (hs.same c (right_mem_Icc.2 hs.lt.le)).1
  rwa [hs.finish hc, hc] at h

/-- The ribbons of a fragment end as in the fragment. -/
theorem endsAt_inner_iff (hρ : ρ ≠ .into ∧ ρ ≠ .out)
    (e : H.strand r = (slitModel h₀).strand (slitRibbon h₀ b ρ))
    (P : CouponKind X → Prop) (i : ℕ) :
    (∃ d, P (H.kind d) ∧ (H.graph.legs d false)[i]? = some (r, true)) ↔
      ∃ x, P (BulkFrame.fragmentKind b x) ∧ x.below[i]? = some ρ :=
  ((hS.splice.endsAt_iff hS.model_spliceable hS.old_spliceable P i r).1
    (inner_mem hρ e (right_mem_Icc.2 zero_le_one)) _ (congrFun e 1)).trans
    (slitModel_endsAt_iff h₀ b ρ P i)

/-- **Ends at boundary coupons are inherited** by continued ribbons. -/
theorem endsAt_outer_iff
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (hp : N.IsPlanar r') {P : CouponKind X → Prop}
    (hP : ∀ x, P x → x.IsOuter) (i : ℕ) :
    (∃ d, P (H.kind d) ∧ (H.graph.legs d false)[i]? = some (r, true)) ↔
      ∃ d, P (N.kind d) ∧ (N.graph.legs d false)[i]? = some (r', true) := by
  have hE := hS.splice.endsAt_iff hS.model_spliceable hS.old_spliceable P i r
  rcases hs.le_one.eq_or_lt with hc | hc
  · obtain ⟨hout, e⟩ := hS.finish_out hs hc
    refine (hE.2 hout r' e).trans (exists_congr fun d => and_congr_left' ?_)
    constructor
    · intro h
      have hne : ∀ b, N.kind d ≠ .pair b := fun b hb => by
        rw [N.unpaired_kind_of_pair hb] at h
        simpa [CouponKind.IsOuter] using hP _ h
      rwa [N.unpaired_kind hne] at h
    · intro h
      have hne : ∀ b, N.kind d ≠ .pair b := fun b hb => by
        simpa [CouponKind.IsOuter, hb] using hP _ h
      rwa [N.unpaired_kind hne]
  · obtain ⟨hin, b, e⟩ := hS.finish_in hs hc
    rw [hE.1 hin _ e, slitModel_endsAt_iff]
    refine iff_of_false (fun ⟨x, hx, _⟩ => not_isOuter_fragmentKind b x (hP _ hx)) ?_
    rintro ⟨d, hd, hdl⟩
    obtain ⟨b', d', hk, hdl'⟩ := hS.prepared.end_mem hp ((hS.end_mem_iff hs).2.2.2.1 hc)
    obtain rfl := (N.graph.eq_of_mem_legs (List.mem_of_getElem? hdl)
      (List.mem_of_getElem? hdl')).1
    simpa [CouponKind.IsOuter, hk] using hP _ hd

/-- **The vertical ribbons** are the two of each fragment. -/
theorem isVertical_iff {p : X.Bulk} {above : Bool} : H.IsVertical p above r ↔
    H.strand r = (slitModel h₀).strand (slitRibbon h₀ p (bif above then .left else .right)) := by
  constructor
  · intro hv
    rcases hS.ribbon_cases r with ⟨b, ρ, h1, h2, e, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
    · obtain ⟨x, hx, hx'⟩ := (hS.endsAt_inner_iff ⟨h1, h2⟩ e (· = .bulkField p) _).1 hv
      cases x <;> simp only [BulkFrame.fragmentKind, CouponKind.bulkField.injEq, reduceCtorEq]
        at hx
      subst hx
      rw [e]
      congr 2
      cases above <;> simpa [ExitCoupon.below] using hx'.symm
    · exfalso
      rcases hs.le_one.eq_or_lt with hc | hc
      · obtain ⟨hout, e⟩ := hS.finish_out hs hc
        exact hp p above (N.isVertical_unpaired.1 (((hS.splice.endsAt_iff hS.model_spliceable
          hS.old_spliceable (· = .bulkField p) _ r).2 hout r' e).1 hv))
      · obtain ⟨hin, b, e⟩ := hS.finish_in hs hc
        obtain ⟨x, hx, hx'⟩ := (slitModel_endsAt_iff h₀ b .into (· = .bulkField p) _).1
          (((hS.splice.endsAt_iff hS.model_spliceable hS.old_spliceable (· = .bulkField p) _ r).1
            hin _ e).1 hv)
        cases x <;> simp only [BulkFrame.fragmentKind, CouponKind.bulkField.injEq, reduceCtorEq]
          at hx
        cases above <;> simp [ExitCoupon.below] at hx'
  · intro e
    refine (hS.endsAt_inner_iff ?_ e (· = .bulkField p) _).2 ⟨.field, rfl, ?_⟩ <;>
      cases above <;> simp [ExitCoupon.below]

/-- Continued ribbons are planar. -/
theorem isPlanar_continued
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) : H.IsPlanar r := fun p above hv => by
  refine hs.outside a ⟨hs.nonneg, hs.lt.le.trans hs.le_one⟩ |>.2 (left_mem_Icc.2 hs.lt.le) ?_
  refine inner_mem (b := p) (ρ := bif above then .left else .right) ?_ (hS.isVertical_iff.1 hv)
    ⟨hs.nonneg, hs.lt.le.trans hs.le_one⟩
  cases above <;> simp

/-- A fragment's planar ribbons. -/
theorem isPlanar_inner_iff (e : H.strand r = (slitModel h₀).strand (slitRibbon h₀ b ρ)) :
    H.IsPlanar r ↔ ρ.side = none := by
  have hinj : ∀ p ρ', H.strand r = (slitModel h₀).strand (slitRibbon h₀ p ρ') → p = b ∧ ρ' = ρ :=
    fun p ρ' h => slitRibbon_injective h₀ ((slitModel h₀).strand_injective _ _ 0
      (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      ((congrFun h 0).symm.trans (congrFun e 0))).1
  constructor
  · intro hp
    cases ρ <;> try rfl
    · exact absurd ((hS.isVertical_iff (above := true)).2 e) (hp b true)
    · exact absurd ((hS.isVertical_iff (above := false)).2 e) (hp b false)
  · intro h p above hv
    obtain ⟨-, rfl⟩ := hinj p _ (hS.isVertical_iff.1 hv)
    cases above <;> simp [ExitRibbon.side] at h

/-- The legs of boundary fields continue those of the network. -/
theorem isBoundaryLeg_iff
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (hp : N.IsPlanar r') {q : X.Bdry} :
    H.IsBoundaryLeg q r ↔ N.IsBoundaryLeg q r' :=
  hS.endsAt_outer_iff hs hp (P := (· = .boundaryField q)) (fun _ h => Or.inr ⟨q, h⟩) 1

/-- Module ribbons continue those of the network. -/
theorem endsAsModule_iff
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) (hp : N.IsPlanar r') : H.EndsAsModule r ↔ N.EndsAsModule r' :=
  hS.endsAt_outer_iff hs hp (P := CouponKind.IsOuter) (fun _ h => h) 0

/-- Boundary legs and module ribbons run outside the fragments. -/
theorem not_endsAt_outer_inner (hρ : ρ ≠ .into ∧ ρ ≠ .out)
    (e : H.strand r = (slitModel h₀).strand (slitRibbon h₀ b ρ)) {P : CouponKind X → Prop}
    (hP : ∀ x, P x → x.IsOuter) (i : ℕ) :
    ¬ ∃ d, P (H.kind d) ∧ (H.graph.legs d false)[i]? = some (r, true) := fun h =>
  let ⟨x, hx, _⟩ := (hS.endsAt_inner_iff hρ e P i).1 h
  not_isOuter_fragmentKind b x (hP _ hx)

/-- The source of a leg of a boundary field is one. -/
theorem exists_leg_source {q : X.Bdry} (hl : H.IsBoundaryLeg q r) :
    ∃ (r' : Fin N.graph.ribbons) (a c : ℝ) (σ : ℝ → ℝ), a = 0 ∧ N.IsPlanar r' ∧
      N.IsBoundaryLeg q r' ∧
      IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r) (H.framing r)
        a c σ := by
  rcases hS.ribbon_cases r with ⟨b, ρ, h1, h2, e, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
  · exact absurd hl (hS.not_endsAt_outer_inner ⟨h1, h2⟩ e (fun _ h => Or.inr ⟨q, h⟩) 1)
  · have hl' := (hS.isBoundaryLeg_iff hs hp).1 hl
    refine ⟨r', a, c, σ, (hs.nonneg.eq_or_lt.resolve_right fun ha => ?_).symm, hp, hl', hs⟩
    obtain ⟨b, p, hq, e⟩ := mem_iUnion.1 ((hS.end_mem_iff hs).2.1.1 ha)
    have hi := (F b).mapsTo_interior ((F b).rect_subset (coreRect_subset hq))
    rw [e, (hS.prepared.leg q r' hl').1] at hi
    exact ((𝓡∂ 2).disjoint_interior_boundary).ne_of_mem hi (X.bdryPt_boundary q) rfl

omit hS in
/-- An end is free exactly when that of the model is, inside. -/
theorem isFree_iff_in (hS : IsSlitSplice h₀ depth proj N H) {e : Bool}
    {ρ₀ : Fin (slitModel h₀).graph.ribbons}
    (hin : (H.strand r (level e)).1 ∈ fragmentRegion F)
    (heq : H.strand r (level e) = (slitModel h₀).strand ρ₀ (level e)) :
    H.graph.IsFree (r, e) ↔ (slitModel h₀).graph.IsFree (ρ₀, e) := by
  constructor
  · intro hf
    rcases hS.splice.isFree_source hS.model_spliceable hS.old_spliceable hf with
      ⟨-, ρ₁, h1, h2⟩ | ⟨hout, -⟩
    · rwa [((slitModel h₀).strand_injective ρ₀ ρ₁ _ (level_mem_Icc e) _ (level_mem_Icc e)
        (heq.symm.trans h2)).1]
    · exact absurd hin hout
  · refine fun hf => ⟨H.annular_eq r, fun d top hd => ?_⟩
    obtain ⟨q, hq, hqe⟩ := point_mem_plaque_of_mem_legs hd
    obtain ⟨c₀, hc⟩ := hS.splice.exists_copy_in hq (by rw [hqe]; exact hin)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact hf.2 c₀ top (List.mem_of_getElem?
      ((hc.getElem?_eq_iff (b := (r, e)) (b₀ := (ρ₀, e)) rfl heq).1 hi))

omit hS in
/-- An end is free exactly when that of the network is, outside. -/
theorem isFree_iff_out (hS : IsSlitSplice h₀ depth proj N H) {e : Bool}
    (hout : (H.strand r (level e)).1 ∉ fragmentRegion F)
    (heq : H.strand r (level e) = N.strand r' (level e)) :
    H.graph.IsFree (r, e) ↔ N.graph.IsFree (r', e) := by
  constructor
  · intro hf
    rcases hS.splice.isFree_source hS.model_spliceable hS.old_spliceable hf with
      ⟨hin, -⟩ | ⟨-, r₁, h1, h2⟩
    · exact absurd hin hout
    · rwa [(N.strand_injective r' r₁ _ (level_mem_Icc e) _ (level_mem_Icc e)
        (heq.symm.trans h2)).1]
  · refine fun hf => ⟨H.annular_eq r, fun d top hd => ?_⟩
    obtain ⟨q, hq, hqe⟩ := point_mem_plaque_of_mem_legs hd
    obtain ⟨c₀, hc⟩ := hS.splice.exists_copy_out hq (by rw [hqe]; exact hout)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact hf.2 c₀ top (List.mem_of_getElem?
      ((hc.getElem?_eq_iff (b := (r, e)) (b₀ := (r', e)) rfl heq).1 hi))

/-- **The free ends** are the starts of the vertical ribbons and of the boundary legs. -/
theorem free (r : Fin H.graph.ribbons) (e : Bool) : H.graph.IsFree (r, e) ↔
    e = false ∧ ((∃ p above, H.IsVertical p above r) ∨ ∃ q, H.IsBoundaryLeg q r) := by
  rcases hS.ribbon_cases r with ⟨b, ρ, h1, h2, es, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
  · have hl : ¬ ∃ q, H.IsBoundaryLeg q r := fun ⟨q, hq⟩ =>
      hS.not_endsAt_outer_inner ⟨h1, h2⟩ es (fun _ h => Or.inr ⟨q, h⟩) 1 hq
    have hv : (∃ p above, H.IsVertical p above r) ↔ ρ.side ≠ none := by
      rw [← not_iff_not, not_not, ← hS.isPlanar_inner_iff es]
      simp only [IsPlanar, not_exists]
    rw [isFree_iff_in hS (inner_mem ⟨h1, h2⟩ es (level_mem_Icc e)) (congrFun es _),
      slitModel_isFree_iff, hv, or_iff_left hl]
    cases ρ <;> simp_all [ExitRibbon.side]
  · have hnv : ¬ ∃ p above, H.IsVertical p above r := fun ⟨p, ab, h⟩ =>
      hS.isPlanar_continued hs p ab h
    obtain ⟨-, -, -, -, -, hfree⟩ := hS.prepared.assembled
    rw [or_iff_right hnv, exists_congr fun q => hS.isBoundaryLeg_iff hs hp (q := q)]
    cases e
    · rcases hs.nonneg.eq_or_lt with ha | ha
      · obtain ⟨hout, heq⟩ := hS.start_out hs ha.symm
        rw [isFree_iff_out hS hout heq, hfree]
        exact and_congr_right fun _ => or_iff_right fun ⟨p, ab, h⟩ => hp p ab h
      · obtain ⟨hin, b, heq⟩ := hS.start_in hs ha
        rw [isFree_iff_in hS hin heq, slitModel_isFree_iff]
        refine iff_of_false (by simp) fun ⟨_, q, hq⟩ => ?_
        obtain ⟨b', p, hp', e⟩ := mem_iUnion.1 ((hS.end_mem_iff hs).2.1.1 ha)
        have hi := (F b').mapsTo_interior ((F b').rect_subset (coreRect_subset hp'))
        rw [e, (hS.prepared.leg q r' hq).1] at hi
        exact ((𝓡∂ 2).disjoint_interior_boundary).ne_of_mem hi (X.bdryPt_boundary q) rfl
    · rcases hs.le_one.eq_or_lt with hc | hc
      · obtain ⟨hout, heq⟩ := hS.finish_out hs hc
        rw [isFree_iff_out hS hout heq, hfree]
        simp
      · obtain ⟨hin, b, heq⟩ := hS.finish_in hs hc
        rw [isFree_iff_in hS hin heq, slitModel_isFree_iff]
        simp

end Network.IsSlitSplice

end DefectTQFT.FRS

end
