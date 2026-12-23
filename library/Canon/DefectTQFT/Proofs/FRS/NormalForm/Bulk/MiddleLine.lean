/-
The ribbons on the middle line of a clear frame.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnRead
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.FieldShadow
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared

/-!
# The middle line

In a clear frame the line through the middle of the field is covered, below the field, by the
middle ribbon of its bottom base, and above it by the ribbon of its top base, both running up.

## Main results

* `DefectTQFT.FRS.exists_linePath`: a curve confined to a line in a rectangle crosses it.
* `DefectTQFT.FRS.Network.IsPrepared.exists_middle`: the ribbons on the middle line.
-/

open CategoryTheory Set
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The part of the middle line below the field, or above it. -/
def middleSpan (e : Bool) : Set ℝ :=
  if e then Icc (-12) 1 else Icc 2 10

theorem middleSpan_subset (e : Bool) : middleSpan e ⊆ Icc (-12) 10 := by
  cases e <;> refine Icc_subset_Icc ?_ ?_ <;> norm_num

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

omit [RightRigidCategory C] in
theorem isCompact_image_frameRect (F : BulkFrame X b) : IsCompact (F '' frameRect) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (F.contMDiffOn.continuousOn.mono F.rect_subset)

omit [RightRigidCategory C] in
/-- The place of the middle line read from a point in the rectangle. -/
theorem continuousOn_inv (F : BulkFrame X b) {P : ℝ → X.carrier} {K : Set ℝ}
    (hP : ContinuousOn P K) (hK : ∀ s ∈ K, P s ∈ F '' frameRect) :
    ContinuousOn (fun s => F.chart.inv (P s)) K := fun s hs =>
  ((F.chart.contMDiffAt_inv (image_mono F.rect_subset (hK s hs))).continuousAt
    ).comp_continuousWithinAt (hP s hs)

omit [RightRigidCategory C] in
/-- A curve which, where it is in the rectangle, runs on the line `x = 2` in two spans of it, and
ends in one of them, crosses that span. -/
theorem exists_linePath (F : BulkFrame X b) {P : ℝ → X.carrier} (hP : ContinuousOn P (Icc 0 1))
    (e : Bool) {x : ℝ} (hx : x ∈ Ioo (-10 : ℝ) 12) (h1 : P 1 = F (x, if e then 1 else 2))
    (hline : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frameRect, P s = F q →
      q.1 = 2 ∧ q.2 ∈ middleSpan e ∪ middleSpan !e)
    (h0 : ∀ q ∈ frameRect, P 0 = F q → q.2 ∈ middleSpan !e) :
    x = 2 ∧ ∃ t ∈ Ico (0 : ℝ) 1, ∃ y : ℝ → ℝ, ContinuousOn y (Icc t 1) ∧
      y t = (if e then -12 else 10) ∧ y 1 = (if e then 1 else 2) ∧
      MapsTo y (Icc t 1) (middleSpan e) ∧ ∀ s ∈ Icc t 1, P s = F (2, y s) := by
  set y₁ : ℝ := if e then 1 else 2 with hy₁
  set O : Set (ℝ × ℝ) := Ioo (-10) 12 ×ˢ Ioo (-12) 10
  have hOr : O ⊆ frameRect := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hOo : IsOpen (F '' O) :=
    F.chart.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (hOr.trans F.rect_subset)
  have hrect : IsClosed (F '' frameRect) := (isCompact_image_frameRect F).isClosed
  have h1O : P 1 ∈ F '' O := h1 ▸ mem_image_of_mem F ⟨hx, by cases e <;> norm_num [y₁]⟩
  have hq1 : F.chart.inv (P 1) = (x, y₁) := by
    rw [h1]
    exact F.chart.inv_apply (F.rect_subset (hOr ⟨hx, by cases e <;> norm_num [y₁]⟩))
  have hclosed : IsClosed ({2} ×ˢ (middleSpan e ∪ middleSpan !e) : Set (ℝ × ℝ)) :=
    isClosed_singleton.prod (by cases e <;> exact isClosed_Icc.union isClosed_Icc)
  have hread : ∀ s ∈ Ioo (0 : ℝ) 1, P s ∈ F '' frameRect →
      F.chart.inv (P s) ∈ ({2} ×ˢ (middleSpan e ∪ middleSpan !e) : Set (ℝ × ℝ)) := by
    rintro s hs ⟨q, hq, hqe⟩
    rw [← hqe, show F.chart.inv (F q) = q from F.chart.inv_apply (F.rect_subset hq)]
    exact hline s hs q hq hqe.symm
  -- a closed interval on which the curve is in the rectangle
  have hspan : ∀ t ∈ Ico (0 : ℝ) 1, (∀ s ∈ Ioo t 1, P s ∈ F '' O) →
      (∀ s ∈ Icc t 1, P s ∈ F '' frameRect) ∧
      ContinuousOn (fun s => F.chart.inv (P s)) (Icc t 1) ∧
      (∀ s ∈ Icc t 1, F.chart.inv (P s) ∈ ({2} ×ˢ (middleSpan e ∪ middleSpan !e) : Set (ℝ × ℝ))) ∧
      ∀ s ∈ Icc t 1, (F.chart.inv (P s)).2 ∈ middleSpan e := by
    intro t ht hin
    have hcl : closure (Ioo t 1) = Icc t 1 := closure_Ioo ht.2.ne
    have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
    have hm : ∀ s ∈ Icc t 1, P s ∈ F '' frameRect := fun s hs => by
      have := ((hP.mono hsub).continuousWithinAt hs).mono Ioo_subset_Icc_self
      have hs' : s ∈ closure (Ioo t 1) := hcl.symm ▸ hs
      exact hrect.closure_subset (this.mem_closure hs' fun u hu => image_mono hOr (hin u hu))
    have hc := continuousOn_inv F (hP.mono hsub) hm
    have hset : ∀ s ∈ Icc t 1,
        F.chart.inv (P s) ∈ ({2} ×ˢ (middleSpan e ∪ middleSpan !e) : Set (ℝ × ℝ)) := fun s hs => by
      have hs' : s ∈ closure (Ioo t 1) := hcl.symm ▸ hs
      exact hclosed.closure_subset (((hc s hs).mono Ioo_subset_Icc_self).mem_closure hs' fun u hu =>
        hread u ⟨ht.1.trans_lt hu.1, hu.2⟩ (hm u (Ioo_subset_Icc_self hu)))
    refine ⟨hm, hc, hset, fun s hs => ?_⟩
    by_contra hne
    have hJ : (F.chart.inv (P s)).2 ∈ middleSpan !e := (hset s hs).2.resolve_left hne
    have hmid : (3 / 2 : ℝ) ∈ uIcc (F.chart.inv (P s)).2 (F.chart.inv (P 1)).2 := by
      rw [hq1]
      cases e <;> simp [middleSpan, y₁, mem_uIcc] at hJ ⊢ <;>
        first
          | exact Or.inl ⟨by linarith, by norm_num⟩
          | exact Or.inr ⟨by norm_num, by linarith⟩
    obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc
      ((continuous_snd.comp_continuousOn hc).mono (by
        rw [uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)) hmid
    rw [uIcc_of_le hs.2] at hu
    have := (hset u ⟨hs.1.trans hu.1, hu.2⟩).2
    rw [show (F.chart.inv (P u)).2 = 3 / 2 from hue] at this
    cases e <;> simp [middleSpan] at this <;> norm_num at this
  -- the curve leaves the open rectangle
  set S := Icc (0 : ℝ) 1 ∩ P ⁻¹' (F '' O)ᶜ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hP.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl) inter_subset_left
  have hSne : S.Nonempty := by
    by_contra hne
    have hin : ∀ s ∈ Icc (0 : ℝ) 1, P s ∈ F '' O := fun s hs => by_contra fun h => hne ⟨s, hs, h⟩
    obtain ⟨hm, -, -, hy⟩ := hspan 0 ⟨le_rfl, zero_lt_one⟩ fun s hs => hin s
      (Ioo_subset_Icc_self hs)
    obtain ⟨q, hq, hqe⟩ := hm 0 (left_mem_Icc.2 zero_le_one)
    have h2 := h0 q hq hqe.symm
    have h3 := hy 0 (left_mem_Icc.2 zero_le_one)
    rw [← hqe, show F.chart.inv (F q) = q from F.chart.inv_apply (F.rect_subset hq)] at h3
    cases e <;> simp [middleSpan] at h2 h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨⟨ht0, ht1⟩, htO⟩ : sSup S ∈ S := hS.sSup_mem hSne
  set t := sSup S
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, lt_of_le_of_ne ht1 fun h => htO (h ▸ h1O)⟩
  obtain ⟨hm, hc, hset, hy⟩ := hspan t ht fun s hs => by_contra fun h =>
    absurd (le_csSup hS.bddAbove (show s ∈ S from ⟨⟨ht0.trans hs.1.le, hs.2.le⟩, h⟩))
      (not_le.2 hs.1)
  have hx2 : x = 2 := by
    have := (hset 1 (right_mem_Icc.2 ht.2.le)).1
    rwa [hq1] at this
  have heq : ∀ s ∈ Icc t 1, P s = F (2, (F.chart.inv (P s)).2) := fun s hs =>
    (show F (F.chart.inv (P s)) = P s from
      F.chart.apply_inv (image_mono F.rect_subset (hm s hs))).symm.trans
      (congrArg F.toFun (Prod.ext (hset s hs).1 rfl))
  refine ⟨hx2, t, ht, fun s => (F.chart.inv (P s)).2, continuous_snd.comp_continuousOn hc, ?_,
    congrArg Prod.snd hq1, hy, heq⟩
  by_contra hne
  have h3 := hy t (left_mem_Icc.2 ht.2.le)
  refine htO (heq t (left_mem_Icc.2 ht.2.le) ▸ mem_image_of_mem F
    ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩)
  all_goals
    show _ < _
    rcases lt_or_gt_of_ne hne with h | h <;>
      cases e <;> simp [middleSpan] at h3 h ⊢ <;> linarith [h3.1, h3.2]

variable {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {N : Network X}

namespace Network

/-- An end of a ribbon on a base of a bulk field is on no place of a boundary field. -/
theorem not_isBoundaryLeg_of_bulk {c : Fin N.graph.coupons} {b : X.Bulk}
    (hk : N.kind c = .bulkField b) {top e : Bool} {r : Fin N.graph.ribbons}
    (hr : (r, e) ∈ N.graph.legs c top) (he : e = true) (b' : X.Bdry) : ¬ N.IsBoundaryLeg b' r := by
  rintro ⟨c', hc', h⟩
  obtain ⟨rfl, -⟩ := N.graph.eq_of_mem_legs (he ▸ hr) (List.mem_of_getElem? h)
  rw [hk] at hc'
  cases hc'

/-- A ribbon end on a base is attached there. -/
theorem exists_isAttachedAt (N : Network X) {c : Fin N.graph.coupons} {top e : Bool}
    {r : Fin N.graph.ribbons} (h : (r, e) ∈ N.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, IsAttachedAt (N.strand r) (N.framing r) (N.plaque c) e top x := by
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c top
  obtain ⟨i, hi⟩ := List.get_of_mem h
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have := hget i i.2 (hlen ▸ i.2)
  rw [hi] at this
  exact ⟨_, hxs _ (List.get_mem _ _), this⟩

/-- **The middle line of a clear frame**: below the field it is covered by the middle ribbon of
the bottom base, above by the ribbon of the top base; they run up. -/
theorem IsPrepared.exists_middle (hN : N.IsPrepared D depth proj F) {b : X.Bulk}
    {c : Fin N.graph.coupons} (hk : N.kind c = .bulkField b) {r : Fin N.graph.ribbons} (e : Bool)
    (hr : (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e)) :
    N.IsPlanar r ∧ N.strand r (level e) = (F b (2, if e then 1 else 2), 0) ∧
      ∀ y ∈ middleSpan e, y ≠ -12 → y ≠ 10 →
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ l : ℝ, 0 < l ∧ N.strand r s = (F b (2, y), 0) ∧
          N.framing r s = (0, 1) ∧
          curveVelocity (N.strand r) s = ((F b).diff (2, y) (0, l), 0) := by
  have hmem : (r, e) ∈ N.graph.legs c !e := List.mem_of_getElem? hr
  have hclear := hN.clear b
  obtain ⟨u, m, v, tp, hlb, hlt⟩ := bulkField_legs hk (hN.assembled.1 c)
  have hplanar : N.IsPlanar r := by
    rintro p above ⟨c', hc', h⟩
    cases e
    · exact ((hN.assembled.2.2.2.2.2 r false).2 ⟨rfl, Or.inl ⟨p, above, c', hc', h⟩⟩).2 c true hmem
    · obtain ⟨-, hi⟩ := eq_of_bulk_leg (N := N) h hr
      cases above <;> simp at hi
  have hnotleg : e = true → ∀ b', ¬ N.IsBoundaryLeg b' r :=
    fun he => not_isBoundaryLeg_of_bulk hk hmem he
  set f := N.strand r
  have hf0 : ∀ s ∈ Icc (0 : ℝ) 1, f s = ((f s).1, 0) := fun s hs =>
    Prod.ext rfl (hN.slice r hplanar s hs)
  obtain ⟨x, hx, hx0, -, hν1⟩ := exists_isAttachedAt N hmem
  have hsq : ((x, level !e) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases e <;> simp [level]⟩
  rw [hclear.field c hk _ hsq, show (1 : ℝ) + level (!e) = (if e then 1 else 2) by
    cases e <;> norm_num [level]] at hx0
  -- the line
  set P : ℝ → X.carrier := fun τ => (f (if e then τ else 1 - τ)).1
  have hρ : ∀ τ ∈ Icc (0 : ℝ) 1, (if e then τ else 1 - τ) ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    cases e <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  have hρo : ∀ τ ∈ Ioo (0 : ℝ) 1, (if e then τ else 1 - τ) ∈ Ioo (0 : ℝ) 1 := fun τ hτ => by
    cases e <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  have hline : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q ∈ frameRect, P s = F b q →
      q.1 = 2 ∧ q.2 ∈ middleSpan e ∪ middleSpan !e := by
    intro s hs q hq hqe
    have hnf : q ∉ fieldRect := fun hfield => by
      have hq' : ((q.1 / 4, q.2 - 1) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨by linarith [hfield.1.1], by linarith [hfield.1.2]⟩, by linarith [hfield.2.1],
          by linarith [hfield.2.2]⟩
      obtain ⟨e', -, -, hs', -⟩ := N.strand_plaque r c _ (Ioo_subset_Icc_self (hρo s hs)) _ hq'
        ((hf0 _ (Ioo_subset_Icc_self (hρo s hs))).trans (Prod.ext (by
          rw [hclear.field c hk _ hq']
          show P s = _
          rw [hqe]
          congr 1
          ext <;> simp <;> ring) rfl))
      have := hρo s hs
      rw [hs'] at this
      cases e' <;> simp [level] at this
    have hsh : F b q ∈ N.shadow := hqe ▸ Or.inr (mem_iUnion₂.2
      ⟨r, hplanar, _, Ioo_subset_Icc_self (hρo s hs), rfl⟩)
    have h2 := ((hclear.shadow q hq).1 hsh).resolve_left hnf
    refine ⟨h2, ?_⟩
    rcases le_or_gt q.2 1 with h | h
    · cases e <;> simp [middleSpan, h, hq.2.1]
    · have h' : 2 < q.2 := not_le.1 fun h' => hnf ⟨by rw [h2]; norm_num, h.le, h'⟩
      cases e <;> simp [middleSpan, h'.le, hq.2.2]
  have h0 : ∀ q ∈ frameRect, P 0 = F b q → q.2 ∈ middleSpan !e := by
    intro q hq hqe
    have hlev : (if e then (0 : ℝ) else 1 - 0) = level !e := by cases e <;> simp [level]
    obtain ⟨c', top', hc'⟩ : ∃ c' top', (r, !e) ∈ N.graph.legs c' top' := by
      by_contra hno
      push Not at hno
      obtain ⟨he, hfree⟩ := (hN.assembled.2.2.2.2.2 r !e).1 ⟨N.annular_eq r, hno⟩
      rcases hfree with ⟨p, above, hv⟩ | ⟨b', hl⟩
      · exact hplanar p above hv
      · cases e
        · simp at he
        · exact hnotleg rfl b' hl
    obtain ⟨x', hx', hx0', -, -⟩ := exists_isAttachedAt N hc'
    have hq' : ((x', level top') : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hx', by cases top' <;> simp [level]⟩
    have hp0 : P 0 = N.plaque c' (x', level top') := by
      show (f _).1 = _
      rw [hlev]
      exact congrArg Prod.fst hx0'
    by_cases hcc : c' = c
    · subst hcc
      rw [hclear.field _ hk _ hq', hqe] at hp0
      rw [(F b).injOn ((F b).rect_subset hq) ((F b).rect_subset
        ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
          by cases top' <;> norm_num [level]⟩) hp0]
      cases e <;> cases top' <;> simp [hlb, hlt] at hc' <;> norm_num [middleSpan, level]
    · refine absurd ?_ ((hclear.coupon c' fun hk' =>
        hcc ((hN.assembled.2.1 b).unique hk' hk)).notMem_of_mem_left (mem_image_of_mem _ hq'))
      rw [← hp0, hqe]
      exact mem_image_of_mem _ hq
  have hPc : ContinuousOn P (Icc 0 1) :=
    (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).comp
      (by cases e <;> simp <;> fun_prop) fun τ hτ => hρ τ hτ
  have hP1 : P 1 = F b (4 * x, if e then 1 else 2) := by
    show (f _).1 = _
    rw [show (if e then (1 : ℝ) else 1 - 1) = level e by cases e <;> simp [level]]
    exact congrArg Prod.fst hx0
  obtain ⟨h42, t, ht, y, hyc, hyt, hy1, hyspan, hyP⟩ :=
    exists_linePath (F b) hPc e (x := 4 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hP1 hline h0
  refine ⟨hplanar, ?_, fun y₀ hy₀ hne hne' => ?_⟩
  · exact hx0.trans (by rw [show 4 * ((x, level !e) : ℝ × ℝ).1 = 2 from h42])
  obtain ⟨τ, hτ, hτy⟩ : ∃ τ ∈ Icc t 1, y τ = y₀ := by
    have hsub : y₀ ∈ uIcc (y t) (y 1) := ?_
    · obtain ⟨τ, hτ, h⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le ht.2.le]) hsub
      exact ⟨τ, by rwa [uIcc_of_le ht.2.le] at hτ, h⟩
    rw [hyt, hy1]
    cases e <;> simp [middleSpan, mem_uIcc] at hy₀ ⊢
    · exact Or.inr ⟨hy₀.1, hy₀.2⟩
    · exact Or.inl ⟨hy₀.1, hy₀.2⟩
  have hτt : t < τ := lt_of_le_of_ne hτ.1 fun h => by
    rw [← h, hyt] at hτy
    cases e <;> simp at hτy <;> [exact hne' hτy.symm; exact hne hτy.symm]
  set lo : ℝ := if e then t else 0
  set hi : ℝ := if e then 1 else 1 - t
  have hlohi : lo < hi := by cases e <;> simp [lo, hi] <;> linarith [ht.1, ht.2]
  have hK : Icc lo hi ⊆ Icc (0 : ℝ) 1 := fun s hs => by
    cases e <;> simp [lo, hi] at hs ⊢ <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  set yy : ℝ → ℝ := fun s => ((F b).chart.inv (f s).1).2
  have hyK : ∀ s ∈ Icc lo hi, ∃ τ' ∈ Icc t 1, (f s).1 = F b (2, y τ') ∧ y τ' ∈ Icc (-12 : ℝ) 10 ∧
      (s = if e then τ' else 1 - τ') := fun s hs => by
    have hs' : (if e then s else 1 - s) ∈ Icc t 1 := by
      cases e <;> simp [lo, hi] at hs ⊢ <;> constructor <;> linarith [hs.1, hs.2]
    refine ⟨_, hs', ?_, middleSpan_subset e (hyspan hs'), by cases e <;> simp⟩
    have := hyP _ hs'
    cases e <;> simpa [P] using this
  have hdomy : ∀ z ∈ Icc (-12 : ℝ) 10, ((2, z) : ℝ × ℝ) ∈ (F b).dom := fun z hz =>
    (F b).rect_subset ⟨⟨by norm_num, by norm_num⟩, hz⟩
  have hyy : ∀ s ∈ Icc lo hi,
      (f s).1 = F b (2, yy s) ∧ ((2, yy s) : ℝ × ℝ) ∈ (F b).dom := fun s hs => by
    obtain ⟨τ', -, h1, h2, -⟩ := hyK s hs
    have e1 : yy s = y τ' := by
      show ((F b).chart.inv (f s).1).2 = _
      rw [h1, show (F b).chart.inv (F b (2, y τ')) = (2, y τ') from
        (F b).chart.inv_apply (hdomy _ h2)]
    exact ⟨e1 ▸ h1, e1 ▸ hdomy _ h2⟩
  set s₀ : ℝ := if e then τ else 1 - τ
  have hs₀ : s₀ ∈ Icc lo hi := by
    cases e <;> simp [s₀, lo, hi] <;> constructor <;> linarith [hτ.1, hτ.2]
  have hs01 : s₀ ∈ Icc (0 : ℝ) 1 := hK hs₀
  have hs₀y : yy s₀ = y₀ := by
    show ((F b).chart.inv (f s₀).1).2 = _
    rw [show (f s₀).1 = F b (2, y τ) from hyP τ hτ, hτy,
      show (F b).chart.inv (F b (2, y₀)) = (2, y₀) from
        (F b).chart.inv_apply (hdomy _ (middleSpan_subset e hy₀))]
  have hcd : ContDiffWithinAt ℝ ∞ yy (Icc 0 1) s₀ :=
    contDiff_snd.contDiffAt.comp_contDiffWithinAt s₀ (contMDiffWithinAt_iff_contDiffWithinAt.1
      (((F b).chart.contMDiffAt_inv
        ((hyy s₀ hs₀).1 ▸ mem_image_of_mem _ (hyy s₀ hs₀).2)).comp_contMDiffWithinAt
        s₀ (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt s₀ (N.strand_contMDiffOn r s₀ hs01))))
  set d := derivWithin yy (Icc 0 1) s₀
  have hd : HasDerivWithinAt yy d (Icc 0 1) s₀ :=
    (hcd.differentiableWithinAt (by simp)).hasDerivWithinAt
  have hnear : Icc lo hi ∈ 𝓝[Icc 0 1] s₀ := by
    cases e <;> simp only [s₀, lo, hi, Bool.false_eq_true, if_false, if_true]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show 1 - τ < 1 - t by linarith))] with z hz hz'
      exact ⟨hz.1, le_of_lt hz'⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτt)] with z hz
        hz'
      exact ⟨le_of_lt hz', hz.2⟩
  have hv : curveVelocity f s₀ = ((F b).diff (2, y₀) (0, d), 0) := by
    have hev : f =ᶠ[𝓝[Icc 0 1] s₀]
        fun z => (F b).liftMap D.height 1 ((0 : ℝ), (2 : ℝ), yy z) := by
      filter_upwards [hnear] with z hz
      rw [hf0 z (hK hz), (hyy z hz).1]
      simp [BulkFrame.liftMap, BulkFrame.liftHeight, squash_zero]
    rw [(F b).curveVelocity_eq_liftDiff D 1 hs01 hev (hyy s₀ hs₀).2
      ((hasDerivWithinAt_const s₀ _ (0 : ℝ)).prodMk
        ((hasDerivWithinAt_const s₀ _ (2 : ℝ)).prodMk hd)), hs₀y]
    exact Prod.ext rfl ((F b).liftDiff_slice D 1 (hdomy _ (middleSpan_subset e hy₀)) _)
  have hd0 : d ≠ 0 := fun h => by
    have := (N.framing_independent r s₀ hs01).ne_zero 0
    rw [Matrix.cons_val_zero, hv, h, Prod.mk_zero_zero, map_zero, Prod.mk_zero_zero] at this
    exact this rfl
  have hmono : StrictMonoOn yy (Icc lo hi) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hlohi.le ?_
      (continuous_snd.comp_continuousOn (continuousOn_inv (F b)
        ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono hK)
        fun z hz => ?_)) fun z hz z' hz' hzz => ?_
    · have hval : ∀ z ∈ Icc lo hi, ∀ τ' ∈ Icc t 1, (z = if e then τ' else 1 - τ') → yy z = y τ' :=
        fun z hz τ' hτ' hzτ => by
          show ((F b).chart.inv (f z).1).2 = _
          rw [hzτ, show (f (if e then τ' else 1 - τ')).1 = F b (2, y τ') from hyP τ' hτ',
            show (F b).chart.inv (F b (2, y τ')) = (2, y τ') from
              (F b).chart.inv_apply (hdomy _ (middleSpan_subset e (hyspan hτ')))]
      rw [hval lo (left_mem_Icc.2 hlohi.le) (if e then t else 1)
          (by cases e <;> simp [ht.2.le]) (by cases e <;> simp [lo]),
        hval hi (right_mem_Icc.2 hlohi.le) (if e then 1 else t)
          (by cases e <;> simp [ht.2.le]) (by cases e <;> simp [hi])]
      cases e <;> simp [hyt, hy1] <;> norm_num
    · rw [(hyy z hz).1]
      exact mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩,
        (hyK z hz).elim fun τ' h => by
          have e2 : yy z = y τ' := by
            show ((F b).chart.inv (f z).1).2 = _
            rw [h.2.1, show (F b).chart.inv (F b (2, y τ')) = (2, y τ') from
              (F b).chart.inv_apply (hdomy _ h.2.2.1)]
          exact e2 ▸ h.2.2.1⟩
    · refine (N.strand_injective r r z (hK hz) z' (hK hz') ?_).2
      show f z = f z'
      rw [hf0 z (hK hz), hf0 z' (hK hz'), (hyy z hz).1, (hyy z' hz').1, show yy z = yy z' from hzz]
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne ?_ hd0.symm
    rw [← (hd.mono hK).derivWithin (uniqueDiffOn_Icc hlohi s₀ hs₀)]
    exact hmono.monotoneOn.derivWithin_nonneg
  refine ⟨s₀, hs01, d, hdpos, ?_, ?_, hv⟩
  · rw [hf0 s₀ hs01, (hyy s₀ hs₀).1, hs₀y]
  · rcases hτ.2.eq_or_lt with rfl | h1
    · rw [show s₀ = level e by cases e <;> simp [s₀, level]]
      exact hν1
    · refine hN.framing r hplanar (fun b' hl => ?_) s₀ (hρo τ ⟨ht.1.trans_lt hτt, h1⟩)
      cases e
      · exact ((hN.assembled.2.2.2.2.2 r false).2 ⟨rfl, Or.inr ⟨b', hl⟩⟩).2 c true hmem |>.elim
      · exact (hnotleg rfl b' hl).elim

end Network

end DefectTQFT.FRS

end
