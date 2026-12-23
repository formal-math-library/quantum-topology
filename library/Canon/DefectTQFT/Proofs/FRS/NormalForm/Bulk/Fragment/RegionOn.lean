/-
The fragments at some of the insertions replaced in a carried network.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.StandardColumns
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Along
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Replacing the fragments at some insertions

In the rectangles of any set of insertions the model fragments replace what a prepared network
with standard columns shows there; the result is carried when the network is.  Away from the
insertions it lies over the closed rectangles in the slice or on the standard columns, and near
the insertions both networks show only the columns.

## Main definitions

* `DefectTQFT.FRS.fragmentRegionOn`: the rectangles of some insertions.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.exists_partReplaced`: the replaced network is carried.
-/

open CategoryTheory Set Filter DGGPR
open RibbonGraphB (level unitSquare)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Splice

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

/-- A network which can be cut along the frontier of a region can be cut along that of an open
part of it whose rest is open. -/
theorem IsSpliceable.restrict {N : Network X} {O O₁ O₂ U : Set X.carrier}
    (hN : N.IsSpliceable O U) (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hO : O = O₁ ∪ O₂)
    (hd : Disjoint O₁ O₂) : N.IsSpliceable O₁ U := by
  have hcl : closure O₁ ⊆ O₂ᶜ :=
    closure_minimal (fun x hx hx' => hd.ne_of_mem hx hx' rfl) h₂.isClosed_compl
  have hsub : ∀ x ∈ frontier O₁, x ∈ frontier O := fun x hx => by
    rw [h₁.frontier_eq] at hx
    rw [(hO ▸ h₁.union h₂ : IsOpen O).frontier_eq]
    exact ⟨closure_mono (hO ▸ subset_union_left) hx.1, fun h =>
      (hO ▸ h : x ∈ O₁ ∪ O₂).elim hx.2 (hcl hx.1)⟩
  -- a connected stretch of a ribbon inside the region is in one of the two parts
  have hside : ∀ r (J : Set ℝ), _root_.IsPreconnected J → J ⊆ Icc (0 : ℝ) 1 →
      (∀ s ∈ J, (N.strand r s).1 ∈ O) → (∀ s ∈ J, (N.strand r s).1 ∈ O₁) ∨
        ∀ s ∈ J, (N.strand r s).1 ∈ O₂ := fun r J hJ hJI h => by
    have hc : _root_.IsPreconnected ((fun s => (N.strand r s).1) '' J) :=
      hJ.image _ ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono hJI)
    exact (hc.subset_or_subset h₁ h₂ hd
      (image_subset_iff.2 fun s hs => show (N.strand r s).1 ∈ O₁ ∪ O₂ from hO ▸ h s hs)).imp
      (fun h s hs => h (mem_image_of_mem _ hs)) fun h s hs => h (mem_image_of_mem _ hs)
  refine ⟨fun c => ?_, fun r => ⟨fun h => (hN.ends r).1 (hsub _ h),
    fun h => (hN.ends r).2 (hsub _ h)⟩, fun r => ⟨fun s₁ g₁ s₂ g₂ s hs => ?_⟩, fun r hne => ?_,
    hN.band⟩
  · rcases hN.coupon c with h | h
    · have hc : _root_.IsPreconnected (N.plaque c '' unitSquare) :=
        ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _
          (N.plaque_contMDiffOn c).continuousOn
      exact (hc.subset_or_subset h₁ h₂ hd (hO ▸ h)).imp id fun h =>
        disjoint_left.2 fun x hx hx' => hcl hx' (h hx)
    · exact Or.inr (h.mono_right (closure_mono (hO ▸ subset_union_left)))
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨g₁.1.1.trans hs.1, hs.2.trans g₂.1.2⟩
    refine ⟨hs01, fun h => ?_⟩
    have hsO : (N.strand r s).1 ∈ O := hO ▸ Or.inl h
    by_cases hbefore : ∀ z ∈ Icc 0 s, (N.strand r z).1 ∈ O
    · rcases hside r (Icc 0 s) isPreconnected_Icc (Icc_subset_Icc_right hs01.2) hbefore with
        h' | h'
      · exact g₁.2 (h' s₁ ⟨g₁.1.1, hs.1⟩)
      · exact hd.ne_of_mem h (h' s (right_mem_Icc.2 hs01.1)) rfl
    · push Not at hbefore
      obtain ⟨z₀, hz₀, hout⟩ := hbefore
      have hafter : ∀ z ∈ Icc s 1, (N.strand r z).1 ∈ O := fun z hz => by
        by_contra hz'
        exact ((hN.interval r).out ⟨⟨hz₀.1, hz₀.2.trans hs01.2⟩, hout⟩
          ⟨⟨hs01.1.trans hz.1, hz.2⟩, hz'⟩ ⟨hz₀.2, hz.1⟩).2 hsO
      rcases hside r (Icc s 1) isPreconnected_Icc (Icc_subset_Icc_left hs01.1) hafter with
        h' | h'
      · exact g₂.2 (h' s₂ ⟨hs.2, g₂.1.2⟩)
      · exact hd.ne_of_mem h (h' s (left_mem_Icc.2 hs01.2)) rfl
  · obtain ⟨s₀, hs₀, hout⟩ := hne
    by_cases h : (N.outsideTimes O r).Nonempty
    · exact (hN.nontrivial r h).mono fun z hz => ⟨hz.1, fun h' => hz.2 (hO ▸ Or.inl h')⟩
    · have hall : ∀ z ∈ Icc (0 : ℝ) 1, (N.strand r z).1 ∈ O := fun z hz =>
        by_contra fun h' => h ⟨z, hz, h'⟩
      rcases hside r _ isPreconnected_Icc Subset.rfl hall with h' | h'
      · exact absurd (h' s₀ hs₀) hout
      · refine ⟨0, ⟨left_mem_Icc.2 zero_le_one, fun h'' => ?_⟩, 1,
          ⟨right_mem_Icc.2 zero_le_one, fun h'' => ?_⟩, zero_ne_one⟩
        · exact hd.ne_of_mem h'' (h' 0 (left_mem_Icc.2 zero_le_one)) rfl
        · exact hd.ne_of_mem h'' (h' 1 (right_mem_Icc.2 zero_le_one)) rfl

end Network

variable {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} {a : ℝ → ℝ}

/-- The rectangles of the given insertions. -/
def fragmentRegionOn (F : ∀ b, BulkFrame X b) (S : Set X.Bulk) : Set X.carrier :=
  ⋃ b ∈ S, F b '' coreRect

omit [RightRigidCategory C] in
theorem isOpen_fragmentRegionOn (F : ∀ b, BulkFrame X b) (S : Set X.Bulk) :
    IsOpen (fragmentRegionOn F S) :=
  isOpen_biUnion fun b _ => (F b).chart.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
    (Subset.trans (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num)
      (by norm_num))) (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))))
      (F b).rect_subset)

omit [RightRigidCategory C] in
theorem fragmentRegionOn_union_compl (F : ∀ b, BulkFrame X b) (S : Set X.Bulk) :
    fragmentRegion F = fragmentRegionOn F S ∪ fragmentRegionOn F Sᶜ := by
  ext x
  simp only [fragmentRegion, fragmentRegionOn, mem_union, mem_iUnion, mem_compl_iff, exists_prop]
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : b ∈ S
    exacts [Or.inl ⟨b, h, hb⟩, Or.inr ⟨b, h, hb⟩]
  · rintro (⟨b, -, hb⟩ | ⟨b, -, hb⟩) <;> exact ⟨b, hb⟩

omit [RightRigidCategory C] in
theorem disjoint_fragmentRegionOn_compl
    (hd : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom)) (S : Set X.Bulk) :
    Disjoint (fragmentRegionOn F S) (fragmentRegionOn F Sᶜ) := by
  simp only [fragmentRegionOn, disjoint_iUnion_left, disjoint_iUnion_right]
  exact fun b hb b' hb' => (hd b' b fun e => hb (e ▸ hb')).mono
    (image_mono (coreRect_subset.trans (F b').rect_subset))
      (image_mono (coreRect_subset.trans (F b).rect_subset))

/-- The small squares at the insertions, in which only the vertical ribbons are. -/
def insertionHoles (F : ∀ b, BulkFrame X b) : Set X.carrier :=
  ⋃ b, F b '' (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(1 / 2)) (1 / 2))

omit [RightRigidCategory C] in
theorem insertionHole_subset :
    (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(1 / 2)) (1 / 2) : Set (ℝ × ℝ)) ⊆ frameRect :=
  prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))

omit [RightRigidCategory C] in
theorem isOpen_insertionHoles (F : ∀ b, BulkFrame X b) : IsOpen (insertionHoles F) :=
  isOpen_iUnion fun b => (F b).chart.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
    (insertionHole_subset.trans (F b).rect_subset)

omit [RightRigidCategory C] in
theorem bulkPt_mem_insertionHoles (F : ∀ b, BulkFrame X b) (b : X.Bulk) :
    X.bulkPt b ∈ insertionHoles F :=
  mem_iUnion.2 ⟨b, (0, 0), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, (F b).map_zero⟩

omit [RightRigidCategory C] in
/-- A point of a frame in a small square has its place in that square. -/
theorem of_mem_insertionHoles
    (hd : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom))
    {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ (F b).dom) (h : F b q ∈ insertionHoles F) :
    q.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ q.2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨b', q', hq', he⟩ := mem_iUnion.1 h
  have hq'd : q' ∈ (F b').dom := (F b').rect_subset (insertionHole_subset hq')
  obtain rfl : b' = b := by
    by_contra hne
    exact (hd b' b hne).ne_of_mem (mem_image_of_mem _ hq'd) (mem_image_of_mem _ hq) he
  rwa [← (F b').injOn hq'd hq he]

namespace Network

variable {N : Network X}

/-- A ribbon of a prepared network over a small square is vertical. -/
theorem IsPrepared.vertical_of_mem_holes (hN : N.IsPrepared D depth proj F)
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (N.strand r s).1 ∈ insertionHoles F) : ∃ b above, N.IsVertical b above r := by
  by_contra hno
  push Not at hno
  obtain ⟨b, q, hq, he⟩ := mem_iUnion.1 h
  obtain ⟨h2, -⟩ := hN.middle_of_mem (fun b above => hno b above) hs (insertionHole_subset hq)
    (by linarith [hq.2.1]) (by linarith [hq.2.2])
    (fun hf => by linarith [hq.2.2, hf.2.1]) he.symm
  linarith [hq.1.2]

/-- **Near the insertions the model and a prepared network show the same columns.** -/
theorem IsPrepared.agreeOn_holes (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) (h₀ : IsColumnData D F m κ) (ha : IsBend a) :
    AgreeOn D.height (fragmentModel ha h₀) N (insertionHoles F) := by
  have hside : ∀ b r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s).1 ∈ insertionHoles F →
        r.side ≠ none := by
    intro b r s hs h hn
    rcases fragmentModel_strand_fst ha h₀ b r hs with ⟨-, he⟩ | ⟨hne, -⟩
    · rw [he] at h
      have h1 := of_mem_insertionHoles h₀.disjoint
        ((F b).rect_subset (r.modelCurve_mem_frameRect ha hs)) h
      have h2 := r.modelPlace_mem ha (r.modelLevel_mem hs)
      have h3 : r.modelPlace a (r.modelLevel s) < 1 / 2 := h1.1.2
      linarith [h2.1]
    · exact hne hn
  have hsame : ∀ b r above, r.side = some above → ∀ r', N.IsVertical b above r' →
      ∀ s ∈ Icc (0 : ℝ) 1,
        SameAt ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r))
            ((fragmentModel ha h₀).framing (fragmentRibbon ha h₀ b r)) s (N.strand r')
            (N.framing r') s ∧
          (fragmentModel ha h₀).colouring.ribbon (fragmentRibbon ha h₀ b r) =
            N.colouring.ribbon r' := by
    intro b r above hr r' hv s hs
    obtain ⟨e1, e2, e3⟩ := fragmentModel_strand ha h₀ b r
    simp only [BulkFrame.fragmentStrand, BulkFrame.fragmentFraming, hr] at e1 e2
    have heq : EqOn ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r)) (N.strand r')
        (Icc 0 1) := fun t ht => by rw [e1, (hcol b above r' hv t ht).1]
    refine ⟨⟨heq hs, by rw [e2, (hcol b above r' hv s hs).2], 1, one_pos,
      (curveVelocity_congr heq hs).trans (one_smul ℝ _).symm⟩, ?_⟩
    rw [e3, IsVertical.colour hN.assembled hv]
    cases r <;> simp [ExitRibbon.side] at hr <;> subst hr <;> rfl
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨ρ, s, hs, ht, α, hα, β, hβ, γ, rfl⟩, hz⟩
    obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    obtain ⟨above, hr⟩ := Option.ne_none_iff_exists'.1 (hside b r s hs hz)
    obtain ⟨r', hv⟩ := hN.exists_isVertical b above
    obtain ⟨h1, h2⟩ := hsame b r above hr r' hv s hs
    exact ⟨mem_strandFigure_of_sameAt hs h1 h2 ht hα hβ, hz⟩
  · rintro ⟨⟨r', s, hs, ht, α, hα, β, hβ, γ, rfl⟩, hz⟩
    obtain ⟨b, above, hv⟩ := hN.vertical_of_mem_holes hs hz
    obtain ⟨r, hr⟩ : ∃ r : ExitRibbon, r.side = some above := by
      cases above
      exacts [⟨.right, rfl⟩, ⟨.left, rfl⟩]
    obtain ⟨h1, h2⟩ := hsame b r above hr r' hv s hs
    exact ⟨mem_strandFigure_of_sameAt hs h1.symm h2.symm ht hα hβ, hz⟩
  · have hempty : ∀ {K : Network X}, (∀ c, ∀ q ∈ unitSquare, K.plaque c q ∉ insertionHoles F) →
        {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ insertionHoles F} = ∅ := by
      intro K hK
      refine eq_empty_iff_forall_notMem.2 fun w ⟨⟨c, _, ρ, hρ, _⟩, q, hq⟩ => ?_
      rw [hρ q] at hq
      exact hK c _ (ρ q).2 hq
    refine (hempty (K := fragmentModel ha h₀) fun c q hq h => ?_).trans
      (hempty (K := N) fun c q hq h => ?_).symm
    · obtain ⟨b, d, rfl⟩ := exists_fragmentCoupon ha h₀ c
      rw [(fragmentModel_plaque ha h₀ b d).1] at h
      have h1 := (of_mem_insertionHoles h₀.disjoint
        ((F b).rect_subset (d.modelSquare_mem_frameRect hq)) h).2.2
      obtain ⟨-, hy⟩ := d.modelSquare_mem hq
      have := chartEps_le
      cases d <;> simp only [ExitCoupon.rect, mem_Icc] at hy <;> linarith [hy.1]
    · obtain ⟨b, q', hq', he⟩ := mem_iUnion.1 h
      by_cases hk : N.kind c = .bulkField b
      · rw [(hN.clear b).field c hk q hq] at he
        have := congrArg Prod.snd ((F b).injOn ((F b).rect_subset (insertionHole_subset hq'))
          ((F b).rect_subset ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
            by linarith [hq.2.1], by linarith [hq.2.2]⟩) he)
        have h' : q'.2 = 1 + q.2 := this
        linarith [hq'.2.2, hq.2.1]
      · exact ((hN.clear b).coupon c hk).ne_of_mem (mem_image_of_mem _ hq)
          (mem_image_of_mem _ (insertionHole_subset hq')) he.symm

omit [RightRigidCategory C] in
/-- The free ends of the fragment: those of the vertical ribbons and the two far ends. -/
theorem exists_leg_or_free (r : ExitRibbon) (e : Bool) :
    (r.side ≠ none ∧ e = false) ∨ (r = .into ∧ e = false) ∨ (r = .out ∧ e = true) ∨
      ∃ (c : ExitCoupon) (top : Bool), r ∈ c.modelLegs top ∧ e = !top := by
  cases r <;> cases e
  case left.false => exact Or.inl ⟨by simp [ExitRibbon.side], rfl⟩
  case left.true => exact Or.inr (Or.inr (Or.inr
    ⟨.field, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case right.false => exact Or.inl ⟨by simp [ExitRibbon.side], rfl⟩
  case right.true => exact Or.inr (Or.inr (Or.inr
    ⟨.field, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case into.false => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  case into.true => exact Or.inr (Or.inr (Or.inr
    ⟨.rightEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case out.true => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  case out.false => exact Or.inr (Or.inr (Or.inr
    ⟨.fan, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case pairField.false => exact Or.inr (Or.inr (Or.inr
    ⟨.pair, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case pairField.true => exact Or.inr (Or.inr (Or.inr
    ⟨.field, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case pairEdge.false => exact Or.inr (Or.inr (Or.inr
    ⟨.pair, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case pairEdge.true => exact Or.inr (Or.inr (Or.inr
    ⟨.stubEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case stub.false => exact Or.inr (Or.inr (Or.inr
    ⟨.stub, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case stub.true => exact Or.inr (Or.inr (Or.inr
    ⟨.stubEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case exit.false => exact Or.inr (Or.inr (Or.inr
    ⟨.field, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case exit.true => exact Or.inr (Or.inr (Or.inr
    ⟨.leftEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case fanLeft.false => exact Or.inr (Or.inr (Or.inr
    ⟨.fan, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case fanLeft.true => exact Or.inr (Or.inr (Or.inr
    ⟨.leftEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))
  case fanRight.false => exact Or.inr (Or.inr (Or.inr
    ⟨.fan, true, by simp [ExitCoupon.modelLegs, ExitCoupon.above], rfl⟩))
  case fanRight.true => exact Or.inr (Or.inr (Or.inr
    ⟨.rightEdge, false, by simp [ExitCoupon.modelLegs, ExitCoupon.below], rfl⟩))

/-- A ribbon of the model which is partly inside and partly outside the chosen rectangles is
planar. -/
theorem side_none_of_crossing (h₀ : IsColumnData D F m κ) (ha : IsBend a) (b : X.Bulk)
    (r : ExitRibbon) {S : Set X.Bulk} {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) s).1 ∉ fragmentRegionOn F S)
    (hz : z ∈ Icc (0 : ℝ) 1)
    (hin : ((fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) z).1 ∈ fragmentRegionOn F S) :
    r.side = none := by
  obtain ⟨q, hq, -, he, -⟩ := exists_modelPoint ha h₀ b r hz
  obtain ⟨b', hb, q', hq', he'⟩ := mem_iUnion₂.1 hin
  obtain rfl : b' = b := by
    by_contra hne
    exact (h₀.disjoint b' b hne).ne_of_mem
      (mem_image_of_mem _ ((F b').rect_subset ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩,
        by linarith [hq'.2.1], by linarith [hq'.2.2]⟩))
      (mem_image_of_mem _ ((F b).rect_subset hq)) (he'.trans he)
  rcases fragmentModel_strand_fst ha h₀ b' r hs with ⟨hn, -⟩ | ⟨-, p, hp, hpe⟩
  · exact hn
  · exact absurd (hpe ▸ mem_iUnion₂.2 ⟨b', hb, p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩) hout

/-- **The fragments at some insertions replaced**: a carried network agrees with the model in
their rectangles and with the prepared network outside. -/
theorem IsPrepared.exists_partReplaced {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hN : N.IsPrepared D depth proj F) (hcol : N.HasStandardColumns D F m κ)
    (h₀ : IsColumnData D F m κ) (ha : IsBend a) (hlow : ∀ y ≤ -8, a y = 2) (hM : IsCarried D N M)
    (S : Set X.Bulk) :
    ∃ (H : Network X) (M' : DecoratedCobordism DecoratedSurface.empty D.surface),
      IsCarried D H M' ∧
      AgreeOn D.height H (fragmentModel ha h₀) (fragmentRegionOn F S) ∧
      AgreeOn D.height H N (fragmentRegionOn F S)ᶜ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hN.isSpliceable_fragments ha h₀ hcol hlow
  set O := fragmentRegionOn F S
  have hO : IsOpen O := isOpen_fragmentRegionOn F S
  have hOO := fragmentRegionOn_union_compl F S
  have hd := disjoint_fragmentRegionOn_compl h₀.disjoint S
  have s1 := p1.restrict hO (isOpen_fragmentRegionOn F Sᶜ) hOO hd
  have s2 := p2.restrict hO (isOpen_fragmentRegionOn F Sᶜ) hOO hd
  have hclO : closure O ⊆ closure (fragmentRegion F) := closure_mono (hOO ▸ subset_union_left)
  have hOU : frontier O ⊆ fragmentBand F := fun x hx => by
    rw [hO.frontier_eq] at hx
    refine p3 ?_
    rw [(isOpen_fragmentRegion F).frontier_eq]
    refine ⟨hclO hx.1, fun h => ?_⟩
    rw [hOO] at h
    exact h.elim hx.2 fun h' => (closure_minimal (fun y hy hy' => hd.ne_of_mem hy hy' rfl)
      (isOpen_fragmentRegionOn F Sᶜ).isClosed_compl) hx.1 h'
  have hU := isOpen_fragmentBand F
  obtain ⟨H, hH⟩ := exists_isSplice s1 s2 hO hU hOU p4 p5
  have hin : AgreeOn D.height H (fragmentModel ha h₀) O := hH.agreeOn_in s1.coupon
  have hout : AgreeOn D.height H N Oᶜ := hH.agreeOn_out (h := D.height) s2.coupon
  -- the model lies in the region
  have hmodel : ∀ ρ, ∀ s ∈ Ioo (0 : ℝ) 1,
      ((fragmentModel ha h₀).strand ρ s).2 ^ 2 < D.height ((fragmentModel ha h₀).strand ρ s).1 := by
    intro ρ s hs
    obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    rw [(fragmentModel_strand ha h₀ b r).1]
    cases hr : r.side with
    | none =>
      simp only [BulkFrame.fragmentStrand, hr]
      rw [zero_pow two_ne_zero]
      exact (sq_nonneg (m b)).trans_lt
        (h₀.below b _ (r.modelCurve_mem_frameRect ha (Ioo_subset_Icc_self hs)))
    | some above =>
      simp only [BulkFrame.fragmentStrand, hr]
      exact ((F b).columnStrand_side (h₀.pos b) (h₀.below b) hs).2
  -- free ends: at insertions, or those of the prepared network
  have hfree : ∀ p, H.graph.IsFree p →
      ((H.strand p.1 (level p.2)).1 ∈ insertionHoles F ∨
        (H.strand p.1 (level p.2)).1 ∉ closure O) ∧
      (H.strand p.1 (level p.2)).2 ^ 2 = D.height (H.strand p.1 (level p.2)).1 := by
    intro p hp
    rcases hH.isFree_source s1 s2 hp with ⟨hpO, ρ, hf, e⟩ | ⟨hpO, r', hf, e⟩
    · obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
      rw [e] at hpO ⊢
      have hr : r.side ≠ none ∧ p.2 = false := by
        have hlev : r.modelLevel (level p.2) ∈ Ioo (-9 : ℝ) 7 := by
          rw [← mem_fragmentRegion_model ha h₀ b r (by cases p.2 <;> simp [level]), hOO]
          exact Or.inl hpO
        rw [r.modelLevel_level] at hlev
        rcases exists_leg_or_free r p.2 with h | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨c, top, hc, he⟩
        · exact h
        · rw [he] at hlev
          exact absurd hlev.1 (by norm_num [ExitRibbon.modelSpan])
        · rw [he] at hlev
          exact absurd hlev.2 (by norm_num [ExitRibbon.modelSpan])
        · refine absurd ?_ (hf.2 (fragmentCoupon ha h₀ b c) top)
          erw [fragmentModel_legs]
          exact List.mem_map.2 ⟨r, hc, Prod.ext rfl he.symm⟩
      obtain ⟨above, hs⟩ := Option.ne_none_iff_exists'.1 hr.1
      rw [(fragmentModel_strand ha h₀ b r).1, hr.2]
      simp only [BulkFrame.fragmentStrand, hs]
      have h0 : ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above (level false)) =
          (X.bulkPt b, columnSide above * Real.sqrt (D.height (X.bulkPt b))) := by
        refine Prod.ext ?_ ?_
        · show F b _ = X.bulkPt b
          rw [columnProfile_of_le (by simp [level]), mul_zero]
          exact (F b).map_zero
        · show columnSide above * columnHeight _ _ (level false) = _
          rw [show level false = (0 : ℝ) from rfl, columnHeight_zero]
      rw [h0]
      refine ⟨Or.inl (bulkPt_mem_insertionHoles F b), ?_⟩
      rw [mul_pow, ← sq_abs (columnSide above), abs_columnSide, one_pow, _root_.one_mul]
      exact Real.sq_sqrt (D.isBoundaryDefining.nonneg _)
    · rw [e] at hpO ⊢
      refine ⟨Or.inr fun h => ?_, hN.region.free_end (r', p.2) hf⟩
      have hfr : (N.strand r' (level p.2)).1 ∈ frontier O := by
        rw [hO.frontier_eq]
        exact ⟨h, hpO⟩
      cases hp2 : p.2 <;> rw [hp2] at hfr
      exacts [(s2.ends r').1 hfr, (s2.ends r').2 hfr]
  have hregion : H.IsInRegion D := by
    refine ⟨fun r τ hτ => ?_, fun p hp => (hfree p hp).2⟩
    rcases hH.ribbon r with ⟨ρ, -, e1, -, -⟩ | ⟨r', a', b', σ, -, hsp⟩
    · rw [e1]
      exact hmodel ρ τ hτ
    · rcases hsp.exists_inner hO
        (fun r e => by cases e <;> [exact (s2.ends r).1; exact (s2.ends r).2]) hτ with
        ⟨ρ, s, hs, e⟩ | ⟨ρ, s, hs, e⟩
      · rw [e]
        exact hmodel ρ s hs
      · rw [e]
        exact hN.region.inner ρ s hs
  set K := closure O \ insertionHoles F with hKdef
  have hK : IsClosed K := isClosed_closure.sdiff (isOpen_insertionHoles F)
  have hKc : AgreeOn D.height H N Kᶜ := by
    refine AgreeOn.of_inter_of_sdiff (O := O) ?_ (hout.mono fun x hx => hx.2)
    exact (hin.mono fun x hx => hx.2).trans ((hN.agreeOn_holes hcol h₀ ha).mono fun x hx =>
      not_not.1 fun h => hx.1 ⟨subset_closure hx.2, h⟩)
  refine ⟨H, (exists_isCarried_of_agreeOn hM hK hKc (fun r s hs => hregion.le hs)
    (fun r s hs hne => hregion.lt hs hne) (fun p hp => ⟨fun h => ?_, (hfree p hp).2⟩)
    (fun mk hmk h => ?_) fun r s hs hsK => ?_).choose,
    Exists.choose_spec _, hin, hout⟩
  · exact (hfree p hp).1.elim h.2 fun h' => h' h.1
  · rcases D.marks_over mk hmk with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact h.2 (hb ▸ bulkPt_mem_insertionHoles F b)
    · obtain ⟨b', q, hq, he⟩ := mem_iUnion.1 (closure_fragmentRegion_subset F (hclO h.1))
      have h1 := (F b').mapsTo_interior ((F b').rect_subset hq)
      rw [he, ← hb] at h1
      exact ((𝓡∂ 2).disjoint_interior_boundary).ne_of_mem h1 (X.bdryPt_boundary b) rfl
  · -- the framing over the closed rectangles
    rcases hH.ribbon r with ⟨ρ, -, e1, e2, -⟩ | ⟨r', a', b', σ, -, hsp⟩
    · obtain ⟨b, e, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
      obtain ⟨f1, f2, -⟩ := fragmentModel_strand ha h₀ b e
      cases he : e.side with
      | none =>
        refine HasSmoothFramingAt.of_vertical univ_mem fun t _ => ?_
        rw [e2, f2]
        simp [BulkFrame.fragmentFraming, he]
      | some above =>
        simp only [BulkFrame.fragmentStrand, BulkFrame.fragmentFraming, he] at f1 f2
        refine ⟨univ, univ_mem, H.framing r, ?_, fun t _ => ⟨1, 0, one_pos, by simp⟩⟩
        rw [univ_inter, e1, e2, f1, f2]
        exact (F b).contMDiff_columnFraming _ _ _ above
    · -- near `s` only planar ribbons of the model and the band of the network
      obtain ⟨V, hV, hVs⟩ : ∃ V, IsOpen V ∧ (H.strand r s).1 ∈ V ∧
          ∀ x ∈ V, x ∈ O ∨ x ∈ fragmentBand F := by
        by_cases hsO : (H.strand r s).1 ∈ O
        · exact ⟨O, hO, hsO, fun x hx => Or.inl hx⟩
        · refine ⟨_, hU, hOU ?_, fun x hx => Or.inr hx⟩
          rw [hO.frontier_eq]
          exact ⟨hsK.1, hsO⟩
      obtain ⟨T, hT, hTsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((((continuous_fst.comp_continuousOn (H.strand_contMDiffOn r).continuousOn) s hs)
          |>.preimage_mem_nhdsWithin (hV.mem_nhds hVs.1)))
      refine HasSmoothFramingAt.of_vertical hT fun t ht => ?_
      have htV : (H.strand r t).1 ∈ V := hTsub ht
      by_cases htO : (H.strand r t).1 ∈ O
      · obtain ⟨ρ, z, hz, hzO, -, hsame, hu⟩ := hsp.exists_inside ht.2 htO
        obtain ⟨b, e, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
        rw [hsame.2.1, (fragmentModel_strand ha h₀ b e).2.1]
        obtain ⟨w, hw⟩ : ((fragmentModel ha h₀).outsideTimes O
            (fragmentRibbon ha h₀ b e)).Nonempty := by
          rcases hu with ⟨-, u, hu, -⟩ | ⟨-, u, hu, -⟩ <;> exact ⟨u, hu⟩
        simp [BulkFrame.fragmentFraming, side_none_of_crossing h₀ ha b e hw.1 hw.2 hz hzO]
      · obtain ⟨r'', z, hz, -, hsame⟩ := hH.exists_source_out r ht.2 htO
        rw [hsame.2.1]
        exact (s2.band r'' z hz (hsame.1 ▸ (hVs.2 _ htV).resolve_left htO)).2

end Network

end Splice

end DefectTQFT.FRS

end
