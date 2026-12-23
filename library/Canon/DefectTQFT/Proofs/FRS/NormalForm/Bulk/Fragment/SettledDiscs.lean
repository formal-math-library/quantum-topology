/-
With the bend pushed down the fragments at the bulk insertions are settled.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitDiscs

/-!
# Settled fragments

A prepared network with standard columns into which the fragments with the bend pushed down are
spliced is settled in the discs of the frames, and one ribbon leaves the smaller discs of radius
`29 / 10`.

## Main results

* `DefectTQFT.FRS.IsColumnData.isInsertionDiscs`: the discs of the frames.
* `DefectTQFT.FRS.Network.IsPrepared.isSettled_splice`: the splice is settled in them.
-/

open CategoryTheory MonoidalCategory Set Metric Real
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The height of a standard column is below its bound from the middle of its times on. -/
theorem columnHeight_le {R m s : ℝ} (hm : 0 ≤ m) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    columnHeight R m s ≤ m := by
  rw [columnHeight, smoothTransition.one_of_one_le (by linarith [hs.1]), sub_self, mul_zero,
    zero_add]
  refine mul_le_of_le_one_right hm ((div_le_one (expNegInvGlue.pos_of_pos one_pos)).2 ?_)
  exact expNegInvGlue.monotone (by linarith [hs.1])

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

namespace Network.IsSlitSplice

variable {h₀ : IsColumnData D F m κ} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N H : Network X} (hS : IsSlitSplice h₀ depth proj N H)

include hS

/-- A vertical ribbon, in its frame. -/
theorem column_point {b : X.Bulk} {i : Fin H.graph.ribbons} {above : Bool}
    (hv : H.IsVertical b above i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    H.strand i s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
    ∃ q ∈ frameRect, discSq q < 841 / 100 ∧ (H.strand i s).1 = F b q := by
  have e := hS.isVertical_iff.1 hv
  set ρ : ExitRibbon := bif above then .left else .right
  have hstrand : H.strand i s =
      (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s := by
    rw [e, (fragmentModel_strand isBend_slitBend h₀ b ρ).1]
    cases above <;> rfl
  refine ⟨hstrand, ρ.graphPoint (ρ.drawnLevel s), ρ.drawnSpan_subset (ρ.drawnLevel_mem hs),
    ExitRibbon.discSq_graphPoint_inner ρ (ρ.drawnLevel_mem hs) ?_, ?_⟩
  · cases above <;> simp [ρ]
  · rw [e, slitModel_point]

/-- The coupons of vertices and edges avoid the circle of each disc. -/
theorem apart {d : Fin H.graph.coupons} (b : X.Bulk) :
    Disjoint (H.plaque d '' unitSquare) (F b).insertionDisc.carrier ∨
      H.plaque d '' unitSquare ⊆ (F b).insertionDisc.openPart := by
  by_cases h : ∃ x ∈ H.plaque d '' unitSquare, x ∈ (F b).insertionDisc.carrier
  · obtain ⟨_, hx, hxW⟩ := h
    obtain ⟨q, hq, hqf, -, rfl, -⟩ := (F b).exists_of_mem_insertionDisc hxW
    obtain ⟨x, hxq, himg, -⟩ := hS.coupon_at hqf hx
    refine Or.inr ?_
    rw [himg]
    rintro _ ⟨p, hp, rfl⟩
    refine ((F b).mem_insertionDisc ((F b).rect_subset (coreRect_subset
      (x.rectSet_subset_coreRect hp)))).2.1.2 ?_
    have h1 := x.discSq_rectSet hp
    have h2 := x.discSq_rectSet hxq
    cases x <;> simp only [mem_Ioo] at h1 h2 <;> linarith
  · exact Or.inl (disjoint_left.2 fun x hx hxW => h ⟨x, hx, hxW⟩)

/-- **The spliced network is settled** in the discs of the frames. -/
theorem isSettled : H.IsSettled D depth proj fun b => (F b).insertionDisc where
  isCollar := hS.prepared.isCollar
  shifted := hS.isShiftedBoundary
  faces := hS.hasDiscFaces_coned
  fragment b := by
    obtain ⟨hf, hfl⟩ := hS.existsUnique_fragment b (x := .field) (Or.inr rfl)
    obtain ⟨hp, hpl⟩ := hS.existsUnique_fragment b (x := .pair) (Or.inl rfl)
    refine ⟨hf, hp, fun d hd => ?_⟩
    obtain ⟨x, hx, hsh, himg⟩ : ∃ x : ExitCoupon, (x = .pair ∨ x = .field) ∧ H.HasShape d ∧
        H.plaque d '' unitSquare = F b '' x.rectSet := by
      rcases hd with hd | hd
      exacts [⟨.pair, Or.inl rfl, hpl d hd⟩, ⟨.field, Or.inr rfl, hfl d hd⟩]
    refine ⟨hsh, himg ▸ image_subset_iff.2 fun q hq => ?_⟩
    refine ((F b).mem_insertionDisc ((F b).rect_subset (coreRect_subset
      (x.rectSet_subset_coreRect hq)))).2.1.2 ?_
    have := x.discSq_rectSet hq
    rcases hx with rfl | rfl <;> simp only at this <;> linarith
  boundaryField := hS.existsUnique_boundaryField
  boundary d hd := by
    obtain ⟨hsh, hdis⟩ := hS.outer_laws d (Or.symm hd)
    exact ⟨hsh, fun b => (hdis b).mono_right (F b).carrier_insertionDisc⟩
  vertex := hS.vertex_laws
  edge := hS.edge_laws
  apart _ _ b := hS.apart b
  target := hS.target
  free := hS.free
  slice := hS.slice
  inside r _ := hS.inside r
  framing := hS.framing
  leg := hS.leg
  disc_deep b x hx := by
    obtain ⟨q, hq, rfl⟩ := (F b).carrier_insertionDisc hx
    exact hS.prepared.deep b q hq
  region := hS.isInRegion
  column b i above hv s hs := by
    obtain ⟨-, q, hq, hd, e⟩ := hS.column_point hv hs
    rw [e]
    exact ((F b).mem_insertionDisc ((F b).rect_subset hq)).2.1.2 (hd.trans (by norm_num))
  slab b i above hv s hs hne y hy := by
    obtain ⟨e, -⟩ := hS.column_point hv hs
    have hhalf : 1 / 2 < s := by
      by_contra h
      refine hne ?_
      rw [e, BulkFrame.columnStrand, columnProfile_of_le (not_lt.1 h), mul_zero]
      exact (F b).map_zero
    obtain ⟨p, hp, rfl⟩ := (F b).carrier_insertionDisc hy
    refine lt_of_le_of_lt ?_ (h₀.below b p hp)
    rw [e, BulkFrame.columnStrand, mul_pow,
      show columnSide above ^ 2 = 1 by rw [sq, columnSide_mul_self], one_mul]
    exact pow_le_pow_left₀ (columnHeight_nonneg (h₀.pos b)
      (BulkFrame.bound_le_sqrt D (F b) (h₀.below b)) hs.2)
      (columnHeight_le (h₀.pos b).le ⟨hhalf.le, hs.2⟩) 2
  exits := hS.exits

/-- Between the two circles the network is planar. -/
theorem isPlanarIn (b : X.Bulk)
    (hb : 0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) ≤ (F b).insertionDisc.radius) :
    H.IsPlanarIn ((F b).insertionDisc.carrier \
      ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart) := by
  have hmem : ∀ {q}, q ∈ frameRect → (F b q ∈ (F b).insertionDisc.carrier \
      ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart ↔
        discSq q ∈ Icc (841 / 100 : ℝ) (576 / 25)) := fun {q} hq => by
    have h1 := ((F b).mem_insertionDisc ((F b).rect_subset hq)).1
    have h2 := ((F b).mem_shrink_insertionDisc hb.1 hb.2 ((F b).rect_subset hq)).2.1
    rw [show (29 / 10 : ℝ) ^ 2 = 841 / 100 by norm_num] at h2
    simp only [mem_sdiff, h1, h2, not_lt, mem_Icc, and_comm]
  have hcoupon : ∀ d, ∀ p ∈ unitSquare, H.plaque d p ∈ (F b).insertionDisc.carrier \
      ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart →
      H.plaque d '' unitSquare ⊆ (F b).insertionDisc.carrier \
        ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart ∧ H.IsFanOrEdge d := by
    intro d p hp hx
    obtain ⟨q, -, hqf, -, e, -⟩ := (F b).exists_of_mem_insertionDisc hx.1
    obtain ⟨x, hxq, himg, hk⟩ := hS.coupon_at hqf (d := d) (b := b) (e ▸ mem_image_of_mem _ hp)
    rw [← e] at hx
    have hd := (hmem hqf).1 hx
    have h1 := x.discSq_rectSet hxq
    have hsub : H.plaque d '' unitSquare ⊆ (F b).insertionDisc.carrier \
        ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart := by
      rw [himg]
      rintro _ ⟨p', hp', rfl⟩
      refine (hmem (coreRect_subset (x.rectSet_subset_coreRect hp'))).2 ?_
      have h2 := x.discSq_rectSet hp'
      cases x <;> simp only [mem_Ioo] at h1 h2 <;>
        constructor <;> linarith [hd.1, hd.2]
    refine ⟨hsub, ?_⟩
    cases x <;> simp only [mem_Ioo] at h1
    case fan =>
      obtain ⟨n, top, hn, hl, -, hm⟩ := hS.vertex_laws d hk
      exact Or.inl ⟨n, top, hn, hl, hm⟩
    case leftEdge =>
      obtain ⟨a, c, hl, -, -, hm⟩ := hS.edge_laws d hk
      exact Or.inr ⟨a, c, hl, hm⟩
    all_goals linarith [hd.1, hd.2]
  have hribbon : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (H.strand r s).1 ∈ (F b).insertionDisc.carrier \
      ((F b).insertionDisc.shrink (29 / 10) hb.1 hb.2).openPart →
      (H.strand r s).2 = 0 ∧ H.framing r s = (0, 1) ∧ H.colouring.ribbon r = A := by
    intro r s hs hx
    obtain ⟨q, -, hqf, hqr, e, -⟩ := (F b).exists_of_mem_insertionDisc hx.1
    rw [← e] at hx
    have hd := (hmem hqf).1 hx
    obtain ⟨ρ₀, u, hu, hcol, hsame⟩ := hS.splice.exists_source_in r hs
      (e ▸ mem_iUnion.2 ⟨b, q, hqr, rfl⟩)
    obtain ⟨b', ρ, rfl⟩ := exists_fragmentRibbon isBend_slitBend h₀ ρ₀
    obtain ⟨-, hgr⟩ := frame_unique h₀ (ρ.drawnSpan_subset (ρ.drawnLevel_mem hu)) hqf
      ((slitModel_point h₀ b' ρ u).symm.trans ((congrArg Prod.fst hsame.1).symm.trans e.symm))
    have hside : ρ.side = none := by
      by_contra h
      have hlt := ExitRibbon.discSq_graphPoint_inner ρ (ρ.drawnLevel_mem hu) (by
        cases ρ <;> simp [ExitRibbon.side] at h ⊢)
      rw [hgr] at hlt
      linarith [hd.1]
    refine ⟨by rw [hsame.1]; exact (slitModel_planar h₀ b' hside u).1,
      by rw [hsame.2.1]; exact (slitModel_planar h₀ b' hside u).2, ?_⟩
    rw [hcol, (fragmentModel_strand isBend_slitBend h₀ b' ρ).2.2]
    cases ρ <;> first
      | rfl
      | simp [ExitRibbon.side] at hside
  exact ⟨fun d p hp hx => (hcoupon d p hp hx).1, fun d p hp hx => (hcoupon d p hp hx).2,
    fun r s hs hx => (hribbon r s hs hx).1, fun r s hs hx => (hribbon r s hs hx).2.1,
    fun r s hs hx => (hribbon r s hs hx).2.2⟩

/-- **One ribbon leaves the smaller discs.** -/
theorem hasSingleExit :
    H.HasSingleExit (fun b => (F b).insertionDisc) fun _ => (29 / 10 : ℝ) := by
  have bound : ∀ b, 0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) < (F b).insertionDisc.radius := fun b => by
    rw [(F b).insertionDisc_spec.2.1]
    norm_num
  have hin : ∀ (b : X.Bulk) {q}, q ∈ frameRect → discSq q < 841 / 100 →
      F b q ∈ ((F b).insertionDisc.shrink (29 / 10) (bound b).1 (bound b).2.le).openPart :=
    fun b {q} hq h => ((F b).mem_shrink_insertionDisc (bound b).1 (bound b).2.le
      ((F b).rect_subset hq)).2.1.2 (h.trans_eq (by norm_num))
  refine ⟨bound, fun b => hS.cutsCleanly b ⟨(bound b).1, (bound b).2.le⟩, fun b => ?_,
    fun b => hS.isPlanarIn b ⟨(bound b).1, (bound b).2.le⟩, fun b d hd => ?_,
    fun b i above hv s hs => ?_, fun b => ⟨-(π / 2), fun ρ hρ => ?_⟩⟩
  · rw [hS.trace_inter_annulus b ⟨(bound b).1, (bound b).2.le⟩]
    refine isPreconnected_framePicture_annulus.image _ ((F b).contMDiffOn.continuousOn.mono ?_)
    exact fun q hq => (F b).rect_subset
      (mem_frameRect_of_discSq (hq.2.2.trans (by norm_num)))
  · obtain ⟨x, hx, himg⟩ : ∃ x : ExitCoupon, (x = .pair ∨ x = .field) ∧
        H.plaque d '' unitSquare = F b '' x.rectSet := by
      rcases hd with hd | hd
      · exact ⟨.pair, Or.inl rfl,
          ((hS.existsUnique_fragment b (x := .pair) (Or.inl rfl)).2 d hd).2⟩
      · exact ⟨.field, Or.inr rfl,
          ((hS.existsUnique_fragment b (x := .field) (Or.inr rfl)).2 d hd).2⟩
    rw [himg]
    rintro _ ⟨q, hq, rfl⟩
    refine hin b (coreRect_subset (x.rectSet_subset_coreRect hq)) ?_
    have := x.discSq_rectSet hq
    rcases hx with rfl | rfl <;> simpa using this
  · obtain ⟨-, q, hq, hd, e⟩ := hS.column_point hv hs
    rw [e]
    exact hin b hq hd
  · obtain ⟨hρ1, hρ2⟩ := hρ
    obtain ⟨hc, hR, -⟩ := (F b).insertionDisc_spec
    rw [hR] at hρ2
    have hl : lineShift (-ρ) = 0 := lineShift_of_le (by linarith)
    have hd : discSq (0, -ρ) ≤ 576 / 25 := by
      simp only [discSq, hl]
      nlinarith
    rw [show Net.polar (F b).insertionDisc.centre ρ (-(π / 2)) = insertionPoint (0, -ρ) by
      rw [hc]
      ext i
      fin_cases i <;> simp [Net.polar, insertionPoint, discCentre, hl],
      (F b).coord_symm_insertionDisc hd,
      hS.mem_trace_iff (mem_frameRect_of_discSq (hd.trans (by norm_num)))]
    exact framePicture_gap ⟨by linarith, by linarith⟩

end Network.IsSlitSplice

omit [RightRigidCategory C] in
/-- The radius `29 / 10` is inside the disc of an insertion. -/
theorem BulkFrame.insertionRadius_bound {b : X.Bulk} (F : BulkFrame X b) :
    0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) < F.insertionDisc.radius := by
  rw [F.insertionDisc_spec.2.1]
  norm_num

omit [RightRigidCategory C] in
/-- **The discs of the frames** are discs of the insertions. -/
theorem IsColumnData.isInsertionDiscs (h₀ : IsColumnData D F m κ) :
    IsInsertionDiscs fun b => (F b).insertionDisc :=
  ⟨fun b => (F b).centrePt_insertionDisc, fun b => (F b).insertionDisc_spec.2.2.2.1,
    fun b b' hne => ((h₀.disjoint b b' hne).mono_left ((F b).carrier_insertionDisc.trans
      (image_mono (F b).rect_subset))).mono_right
        ((F b').carrier_insertionDisc.trans (image_mono (F b').rect_subset))⟩

omit [RightRigidCategory C] in
/-- The discs lie in the region of the fragments and in the frames. -/
theorem carrier_insertionDisc_subset_region (F : ∀ b, BulkFrame X b) (b : X.Bulk) :
    (F b).insertionDisc.carrier ⊆ fragmentRegion F ∩ F b '' (F b).dom := fun x hx => by
  obtain ⟨q, -, hqf, hqr, rfl, -⟩ := (F b).exists_of_mem_insertionDisc hx
  exact ⟨mem_iUnion.2 ⟨b, q, hqr, rfl⟩, mem_image_of_mem _ ((F b).rect_subset hqf)⟩

/-- **With the bend pushed down the fragments are settled**: a prepared network with standard
columns is settled in the discs of the frames with a single exit from those of radius `29 / 10`
once the fragments are spliced in. -/
theorem Network.IsPrepared.isSettled_splice {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
    {N H : Network X} (hN : N.IsPrepared D depth proj F) (hcol : N.HasStandardColumns D F m κ)
    (h₀ : IsColumnData D F m κ)
    (hH : Network.IsSplice (fragmentRegion F) (fragmentModel isBend_slitBend h₀) N.unpaired H) :
    H.IsSettled D depth proj (fun b => (F b).insertionDisc) ∧
      H.HasSingleExit (fun b => (F b).insertionDisc) fun _ => (29 / 10 : ℝ) := by
  obtain ⟨h1, h2, -⟩ := hN.isSpliceable_fragments isBend_slitBend h₀ hcol
    fun y hy => slitBend_of_le hy
  have hS : Network.IsSlitSplice h₀ depth proj N H := ⟨hN, hcol, h1, h2, hH⟩
  exact ⟨hS.isSettled, hS.hasSingleExit⟩

end DefectTQFT.FRS

end
