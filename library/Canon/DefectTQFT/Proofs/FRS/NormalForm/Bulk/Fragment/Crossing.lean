/-
A prepared network and the model of the fragments cross the band of the fragments alike.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeFigure
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Model
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Squares
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Overlap

/-!
# Crossing the band of the fragments

In the band around the rectangle of each frame a prepared network shows only the middle line,
running up, and so does the model of the fragments when its bend is straight there; both can be
cut along the frontier of the rectangles.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.middle_of_mem`: a planar point in a clear frame off the
  field is on a middle ribbon.
* `DefectTQFT.FRS.Network.IsPrepared.isSpliceable_fragments`: both networks are spliceable and
  they agree on the band.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} {a : ℝ → ℝ}

/-- A rectangle of a frame which contains the region. -/
theorem fragmentRect_subset :
    (Icc (-7) 11 ×ˢ Icc (-(19 / 2)) (15 / 2) : Set (ℝ × ℝ)) ⊆ frameRect :=
  prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))

omit [RightRigidCategory C] in
/-- A point of a frame is in the region when its place is in the rectangle. -/
theorem mem_fragmentRegion_iff
    (hd : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom))
    {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ (F b).dom) :
    F b q ∈ fragmentRegion F ↔ q ∈ Ioo (-6 : ℝ) 10 ×ˢ Ioo (-9 : ℝ) 7 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨b, mem_image_of_mem _ h⟩⟩
  obtain ⟨b', q', hq', he⟩ := mem_iUnion.1 h
  have hq'd : q' ∈ (F b').dom :=
    (F b').rect_subset ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩,
      by linarith [hq'.2.1], by linarith [hq'.2.2]⟩
  obtain rfl : b' = b := by
    by_contra hne
    exact (hd b' b hne).ne_of_mem (mem_image_of_mem _ hq'd) (mem_image_of_mem _ hq) he
  rwa [← (F b').injOn hq'd hq he]

omit [RightRigidCategory C] in
/-- A point of a frame in the band has its place in the band. -/
theorem of_mem_fragmentBand
    (hd : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom))
    {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ (F b).dom) (h : F b q ∈ fragmentBand F) :
    q ∈ Ioo (-7 : ℝ) 11 ×ˢ Ioo (-(19 / 2) : ℝ) (15 / 2) ∧
      q ∉ Icc (-(11 / 2) : ℝ) 9 ×ˢ Icc (-(17 / 2) : ℝ) (13 / 2) := by
  obtain ⟨b', q', hq', he⟩ := mem_iUnion.1 h
  have hq'd : q' ∈ (F b').dom := (F b').rect_subset (fragmentRect_subset
    ⟨Ioo_subset_Icc_self hq'.1.1, Ioo_subset_Icc_self hq'.1.2⟩)
  obtain rfl : b' = b := by
    by_contra hne
    exact (hd b' b hne).ne_of_mem (mem_image_of_mem _ hq'd) (mem_image_of_mem _ hq) he
  rwa [← (F b').injOn hq'd hq he]

omit [RightRigidCategory C] in
/-- The closure of the region is covered by the closed rectangles. -/
theorem closure_fragmentRegion_subset_rects :
    closure (fragmentRegion F) ⊆ ⋃ b, F b '' (Icc (-6) 10 ×ˢ Icc (-9) 7) := by
  refine closure_minimal (iUnion_mono fun b => image_mono
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) (isClosed_iUnion_of_finite fun b => ?_)
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((F b).contMDiffOn.continuousOn.mono (fun q hq => (F b).rect_subset
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
        by linarith [hq.2.2]⟩))).isClosed

omit [RightRigidCategory C] in
/-- A point of the frontier of the region is a point on the edge of a rectangle. -/
theorem frontier_fragmentRegion_subset :
    frontier (fragmentRegion F) ⊆ ⋃ b, F b '' ((Icc (-6) 10 ×ˢ Icc (-9) 7) \
      (Ioo (-6) 10 ×ˢ Ioo (-9) 7)) := by
  intro x hx
  rw [(isOpen_fragmentRegion F).frontier_eq] at hx
  obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 (closure_fragmentRegion_subset_rects hx.1)
  exact mem_iUnion.2 ⟨b, q, ⟨hq, fun h => hx.2 (mem_iUnion.2 ⟨b, mem_image_of_mem _ h⟩)⟩, rfl⟩

omit [RightRigidCategory C] in
theorem frontier_fragmentRegion_subset_band :
    frontier (fragmentRegion F) ⊆ fragmentBand F := by
  intro x hx
  obtain ⟨b, q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩, rfl⟩ :=
    mem_iUnion.1 (frontier_fragmentRegion_subset hx)
  refine mem_iUnion.2 ⟨b, q, ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun ⟨⟨a1, a2⟩, a3, a4⟩ => hn ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩, rfl⟩

namespace Network

variable {N : Network X}

/-- **A planar point in a clear frame off the field is on a middle ribbon**, which runs up
there. -/
theorem IsPrepared.middle_of_mem (hN : N.IsPrepared D depth proj F) {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {b : X.Bulk} {q : ℝ × ℝ}
    (hq : q ∈ frameRect) (hne : q.2 ≠ -12) (hne' : q.2 ≠ 10) (hnf : q ∉ fieldRect)
    (he : (N.strand r s).1 = F b q) :
    q.1 = 2 ∧ ∃ (e : Bool) (c : Fin N.graph.coupons), N.kind c = .bulkField b ∧
      (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e) ∧ q.2 ∈ middleSpan e ∧
      N.colouring.ribbon r = A ∧ N.framing r s = (0, 1) ∧
      ∃ l : ℝ, 0 < l ∧ curveVelocity (N.strand r) s = ((F b).diff q (0, l), 0) := by
  have hsh : F b q ∈ N.shadow := he ▸ Or.inr (mem_iUnion₂.2 ⟨r, hr, s, hs, rfl⟩)
  have h2 := (((hN.clear b).shadow q hq).1 hsh).resolve_left hnf
  obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
  obtain ⟨u, m', v, t, hlb, hlt, -, hmA, -, htA, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
  obtain ⟨e, r', hr', hcol, hspan⟩ : ∃ (e : Bool) (r' : Fin N.graph.ribbons),
      (N.graph.legs c !e)[if e then 1 else 0]? = some (r', e) ∧ N.colouring.ribbon r' = A ∧
        q.2 ∈ middleSpan e := by
    rcases le_or_gt q.2 1 with h | h
    · exact ⟨true, m', by simp [hlb], hmA, by simpa [middleSpan] using ⟨hq.2.1, h⟩⟩
    · refine ⟨false, t, by simp [hlt], htA, ?_⟩
      have : 2 < q.2 := not_le.1 fun h' => hnf ⟨by rw [h2]; norm_num, h.le, h'⟩
      simpa [middleSpan] using ⟨this.le, hq.2.2⟩
  obtain ⟨-, -, hmid⟩ := hN.exists_middle hk e hr'
  obtain ⟨s', hs', l, hl, hf, hν, hv⟩ := hmid q.2 hspan hne hne'
  obtain ⟨rfl, rfl⟩ := N.strand_injective r r' s hs s' hs' (by
    rw [hf]
    exact Prod.ext (he.trans (congrArg (F b).toFun (Prod.ext h2 rfl))) (hN.slice r hr s hs))
  exact ⟨h2, e, c, hk, hr', hspan, hcol, hν, l, hl, hv.trans
    (by rw [show ((2 : ℝ), q.2) = q from Prod.ext h2.symm rfl])⟩

/-- A planar point in the field is an end. -/
theorem IsPrepared.end_of_mem_field (hN : N.IsPrepared D depth proj F) {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {b : X.Bulk} {q : ℝ × ℝ}
    (hq : q ∈ fieldRect) : (N.strand r s).1 ≠ F b q := by
  intro he
  obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
  have hq' : ((q.1 / 4, q.2 - 1) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨e, -, -, rfl, -⟩ := N.strand_plaque r c s (Ioo_subset_Icc_self hs) _ hq' (Prod.ext (by
    rw [he, (hN.clear b).field c hk _ hq']
    congr 1
    ext
    · simp
      ring
    · simp) (hN.slice r hr _ (Ioo_subset_Icc_self hs)))
  cases e <;> simp [level] at hs

/-- **Between a point of a middle ribbon and the field the ribbon stays on the line.** -/
theorem IsPrepared.middle_between (hN : N.IsPrepared D depth proj F) {b : X.Bulk}
    {c : Fin N.graph.coupons} (hk : N.kind c = .bulkField b) {r : Fin N.graph.ribbons} (e : Bool)
    (hr : (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ middleSpan e) (hne : y ≠ -12) (hne' : y ≠ 10)
    (he : (N.strand r s).1 = F b (2, y)) {s' : ℝ} (hs' : s' ∈ uIcc s (level e)) :
    ∃ y' ∈ uIcc y (if e then 1 else 2), (N.strand r s').1 = F b (2, y') := by
  obtain ⟨hplanar, hend, hmid⟩ := hN.exists_middle hk e hr
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hsub : uIcc s (level e) ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs hl
  have hy01 : (if e then (1 : ℝ) else 2) ∈ middleSpan e := by
    cases e <;> norm_num [middleSpan]
  have hspan : ∀ y' ∈ uIcc y (if e then 1 else 2),
      y' ∈ middleSpan e ∧ y' ≠ -12 ∧ y' ≠ 10 := fun y' hy' => by
    have hoc : uIcc y (if e then 1 else 2) ⊆ middleSpan e := by
      cases e <;> exact uIcc_subset_Icc hy hy01
    refine ⟨hoc hy', ?_⟩
    cases e
    · replace hy : y ∈ Icc (2 : ℝ) 10 := by simpa [middleSpan] using hy
      replace hy' : y' ∈ Icc (2 : ℝ) y := by simpa [uIcc_of_ge hy.1] using hy'
      exact ⟨by linarith [hy'.1], fun h => hne' (le_antisymm hy.2 (h ▸ hy'.2))⟩
    · replace hy : y ∈ Icc (-12 : ℝ) 1 := by simpa [middleSpan] using hy
      replace hy' : y' ∈ Icc y (1 : ℝ) := by simpa [uIcc_of_le hy.2] using hy'
      exact ⟨fun h => hne (le_antisymm (h ▸ hy'.1) hy.1), by linarith [hy'.2]⟩
  set seg := (fun y' => F b (2, y')) '' uIcc y (if e then 1 else 2)
  have hdom : ∀ y' ∈ uIcc y (if e then 1 else 2), ((2, y') : ℝ × ℝ) ∈ (F b).dom := fun y' hy' =>
    (F b).rect_subset ⟨⟨by norm_num, by norm_num⟩, middleSpan_subset e (hspan y' hy').1⟩
  have hc : ContinuousOn (fun y' => F b (2, y')) (uIcc y (if e then 1 else 2)) :=
    (F b).contMDiffOn.continuousOn.comp (by fun_prop) hdom
  by_contra hcon
  have hnot : (N.strand r s').1 ∉ seg := fun ⟨y', hy', h⟩ => hcon ⟨y', hy', h.symm⟩
  have hP : ContinuousOn (fun z => (N.strand r z).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
  set T := Icc (0 : ℝ) 1 ∩ (fun z => (N.strand r z).1) ⁻¹' seg
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hP.preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_uIcc.image_of_continuousOn hc).isClosed) inter_subset_left
  have hcl : ∀ K : Set ℝ, IsClosed K → IsClosed ((fun z => (N.strand r z).1) '' (T ∩ K)) :=
    fun K hK => ((hT.inter_right hK).image_of_continuousOn
      (hP.mono fun z hz => hz.1.1)).isClosed
  have hcover : seg ⊆ (fun z => (N.strand r z).1) '' (T ∩ Iic s') ∪
      (fun z => (N.strand r z).1) '' (T ∩ Ici s') := by
    rintro _ ⟨y', hy', rfl⟩
    obtain ⟨h1, h2, h3⟩ := hspan y' hy'
    obtain ⟨z, hz, -, -, hf, -⟩ := hmid y' h1 h2 h3
    have hzT : z ∈ T := ⟨hz, y', hy', (congrArg Prod.fst hf).symm⟩
    rcases le_total z s' with h | h
    exacts [Or.inl ⟨z, ⟨hzT, h⟩, congrArg Prod.fst hf⟩, Or.inr ⟨z, ⟨hzT, h⟩, congrArg Prod.fst hf⟩]
  have hsT : s ∈ T := ⟨hs, y, left_mem_uIcc, he.symm⟩
  have hlT : level e ∈ T := ⟨hl, _, right_mem_uIcc, (congrArg Prod.fst hend).symm⟩
  have hps : (N.strand r s).1 ∈ seg := hsT.2
  have hpl : (N.strand r (level e)).1 ∈ seg := hlT.2
  obtain ⟨x, hx, ⟨z₁, ⟨hz₁, hz₁'⟩, e₁⟩, z₂, ⟨hz₂, hz₂'⟩, e₂⟩ :
      (seg ∩ ((fun z => (N.strand r z).1) '' (T ∩ Iic s') ∩
        (fun z => (N.strand r z).1) '' (T ∩ Ici s'))).Nonempty := by
    refine isPreconnected_closed_iff.1 (isPreconnected_uIcc.image _ hc) _ _ (hcl _ isClosed_Iic)
      (hcl _ isClosed_Ici) hcover ?_ ?_
    all_goals rcases mem_uIcc.1 hs' with h | h
    exacts [⟨_, hps, s, ⟨hsT, h.1⟩, rfl⟩, ⟨_, hpl, level e, ⟨hlT, h.1⟩, rfl⟩,
      ⟨_, hpl, level e, ⟨hlT, h.2⟩, rfl⟩, ⟨_, hps, s, ⟨hsT, h.2⟩, rfl⟩]
  obtain ⟨-, hzz⟩ := N.strand_injective r r z₁ hz₁.1 z₂ hz₂.1
    (Prod.ext (e₁.trans e₂.symm) ((hN.slice r hplanar z₁ hz₁.1).trans
      (hN.slice r hplanar z₂ hz₂.1).symm))
  have hz : z₁ = s' := le_antisymm hz₁' (hzz ▸ hz₂')
  exact hnot (hz ▸ hz₁.2)

/-- The projection of a standard column. -/
theorem HasStandardColumns.strand_fst (hcol : N.HasStandardColumns D F m κ) {b : X.Bulk}
    {above : Bool} {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ frameRect, (N.strand r s).1 = F b q ∧ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1 := by
  have h := columnProfile_mem_Icc hs
  refine ⟨(columnSlot above * columnProfile s, columnProfile s), ?_, ?_, ?_⟩
  · refine ⟨?_, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    cases above <;> simp [columnSlot] <;> constructor <;> linarith [h.1, h.2]
  · exact congrArg Prod.fst (hcol b above r hr s hs).1
  · refine ⟨?_, h⟩
    cases above <;> simp [columnSlot] <;> constructor <;> linarith [h.1, h.2]

/-- A point of the prepared network in the band is on a middle line. -/
theorem IsPrepared.band_of_mem (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : (N.strand r s).1 ∈ fragmentBand F) :
    N.IsPlanar r ∧ ∃ (b : X.Bulk) (y : ℝ), (N.strand r s).1 = F b (2, y) ∧
      y ∈ Ioo (-(19 / 2) : ℝ) (-(17 / 2)) ∪ Ioo (13 / 2 : ℝ) (15 / 2) ∧
      N.colouring.ribbon r = A ∧ N.framing r s = (0, 1) ∧
      ∃ l : ℝ, 0 < l ∧ curveVelocity (N.strand r) s = ((F b).diff (2, y) (0, l), 0) := by
  have hr : N.IsPlanar r := fun b above hv => by
    obtain ⟨q, hq, he, hqc⟩ := hcol.strand_fst hv hs
    refine (of_mem_fragmentBand hN.disjoint ((F b).rect_subset hq) (he ▸ h)).2 ⟨?_, ?_⟩ <;>
      constructor <;> linarith [hqc.1.1, hqc.1.2, hqc.2.1, hqc.2.2]
  obtain ⟨b, q, ⟨hq, hq'⟩, he⟩ := mem_iUnion.1 h
  have hnf : q ∉ fieldRect := fun hf => hq'
    ⟨⟨by linarith [hf.1.1], by linarith [hf.1.2]⟩, by linarith [hf.2.1], by linarith [hf.2.2]⟩
  obtain ⟨h2, e, c, -, -, -, hA, hν, hv⟩ := hN.middle_of_mem hr hs
    (fragmentRect_subset ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩)
    (by linarith [hq.2.1]) (by linarith [hq.2.2]) hnf he.symm
  refine ⟨hr, b, q.2, by rw [← he, show ((2 : ℝ), q.2) = q from Prod.ext h2.symm rfl], ?_, hA,
    hν, by rwa [show ((2 : ℝ), q.2) = q from Prod.ext h2.symm rfl]⟩
  rcases lt_or_ge q.2 (-(17 / 2)) with h' | h'
  · exact Or.inl ⟨hq.2.1, h'⟩
  · refine Or.inr ⟨not_le.1 fun h'' => hq' ⟨?_, h', h''⟩, hq.2.2⟩
    rw [h2]
    norm_num

/-- No ribbon of a prepared network ends on the frontier of the region. -/
theorem IsPrepared.ends_fragments (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) (r : Fin N.graph.ribbons) (e : Bool) :
    (N.strand r (level e)).1 ∉ frontier (fragmentRegion F) := by
  intro hx
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  by_cases hc : ∃ c top, (r, e) ∈ N.graph.legs c top
  · obtain ⟨c, top, hmem⟩ := hc
    obtain ⟨x, hx01, hx0, -⟩ := exists_isAttachedAt N hmem
    have hmemi : (N.strand r (level e)).1 ∈ N.plaque c '' unitSquare :=
      ⟨(x, level top), ⟨Ioo_subset_Icc_self hx01, by cases top <;> simp [level]⟩,
        (congrArg Prod.fst hx0).symm⟩
    rcases hN.plaque_unpaired_subset_or_disjoint c with h | h
    · rw [(isOpen_fragmentRegion F).frontier_eq] at hx
      exact hx.2 (h hmemi)
    · exact h.ne_of_mem hmemi (frontier_subset_closure hx) rfl
  · push Not at hc
    obtain ⟨rfl, hfree⟩ := (hN.assembled.2.2.2.2.2 r e).1 ⟨N.annular_eq r, hc⟩
    obtain ⟨b, q, ⟨hq, -⟩, he⟩ := mem_iUnion.1 (frontier_fragmentRegion_subset hx)
    have hqd : q ∈ (F b).dom := (F b).rect_subset
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    rcases hfree with ⟨b', above, hv⟩ | ⟨b', hleg⟩
    · exact (hN.band_of_mem hcol hl (frontier_fragmentRegion_subset_band hx)).1 b' above hv
    · have h1 := (F b).mapsTo_interior hqd
      rw [he, show level false = (0 : ℝ) from rfl, (hN.leg b' r hleg).1] at h1
      exact ((𝓡∂ 2).disjoint_interior_boundary).ne_of_mem h1 (X.bdryPt_boundary b') rfl

/-- A time at which a ribbon of a prepared network is in the region lies, with the times up to
one of its ends, inside. -/
theorem IsPrepared.mem_region_toward (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : (N.strand r s).1 ∈ fragmentRegion F) :
    ∃ e, ∀ s' ∈ uIcc s (level e), (N.strand r s').1 ∈ fragmentRegion F := by
  by_cases hr : N.IsPlanar r
  · obtain ⟨b, q, hq, he⟩ := mem_iUnion.1 h
    have hqr : q ∈ frameRect :=
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    obtain ⟨h2, e, c, hk, hg, hspan, -⟩ := hN.middle_of_mem hr (Ioo_subset_Icc_self hs) hqr
      (by linarith [hq.2.1]) (by linarith [hq.2.2])
      (fun hf => hN.end_of_mem_field hr hs hf he.symm) he.symm
    refine ⟨e, fun s' hs' => ?_⟩
    obtain ⟨y', hy', he'⟩ := hN.middle_between hk e hg (Ioo_subset_Icc_self hs) hspan
      (by linarith [hq.2.1]) (by linarith [hq.2.2])
      (by rw [← he, show ((2 : ℝ), q.2) = q from Prod.ext h2.symm rfl]) hs'
    rw [he']
    refine mem_iUnion.2 ⟨b, _, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, rfl⟩
    cases e <;> simp [middleSpan] at hspan <;> simp [mem_uIcc] at hy' <;>
      rcases hy' with h' | h' <;> constructor <;> linarith [hq.2.1, hq.2.2, h'.1, h'.2]
  · simp only [IsPlanar, not_forall, not_not] at hr
    obtain ⟨b, above, hv⟩ := hr
    refine ⟨true, fun s' hs' => ?_⟩
    obtain ⟨q, -, he, hqc⟩ := hcol.strand_fst hv (uIcc_subset_Icc (Ioo_subset_Icc_self hs)
      (show level true ∈ Icc (0 : ℝ) 1 by simp [level]) hs')
    rw [he]
    exact mem_iUnion.2 ⟨b, q, ⟨⟨by linarith [hqc.1.1], by linarith [hqc.1.2]⟩,
      by linarith [hqc.2.1], by linarith [hqc.2.2]⟩, rfl⟩

/-- The prepared network, pairs made vertices, can be cut along the frontier of the region. -/
theorem IsPrepared.isSpliceable_unpaired (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) :
    N.unpaired.IsSpliceable (fragmentRegion F) (fragmentBand F) where
  coupon := hN.plaque_unpaired_subset_or_disjoint
  ends r := ⟨hN.ends_fragments hcol r false, hN.ends_fragments hcol r true⟩
  interval r := ⟨fun s₁ h₁ s₂ h₂ s hs => by
    refine ⟨⟨h₁.1.1.trans hs.1, hs.2.trans h₂.1.2⟩, fun h => ?_⟩
    rcases hs.1.eq_or_lt with rfl | h1
    · exact h₁.2 h
    rcases hs.2.eq_or_lt with rfl | h2
    · exact h₂.2 h
    obtain ⟨e, he⟩ := hN.mem_region_toward hcol
      (show s ∈ Ioo (0 : ℝ) 1 from ⟨h₁.1.1.trans_lt h1, h2.trans_le h₂.1.2⟩) h
    cases e
    · exact h₁.2 (he s₁ (mem_uIcc.2 (Or.inr ⟨h₁.1.1, h1.le⟩)))
    · exact h₂.2 (he s₂ (mem_uIcc.2 (Or.inl ⟨h2.le, h₂.1.2⟩)))⟩
  nontrivial r := fun ⟨s₀, hs₀, hout⟩ => by
    by_cases hcl : (N.strand r s₀).1 ∈ closure (fragmentRegion F)
    · have hfr : (N.strand r s₀).1 ∈ frontier (fragmentRegion F) := by
        rw [(isOpen_fragmentRegion F).frontier_eq]
        exact ⟨hcl, hout⟩
      obtain ⟨hr, -⟩ := hN.band_of_mem hcol hs₀ (frontier_fragmentRegion_subset_band hfr)
      obtain ⟨b, q, ⟨hq, hq'⟩, he⟩ := mem_iUnion.1 (frontier_fragmentRegion_subset hfr)
      have hqr : q ∈ frameRect :=
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have hnf : q ∉ fieldRect := fun hf => hq'
        ⟨⟨by linarith [hf.1.1], by linarith [hf.1.2]⟩, by linarith [hf.2.1], by linarith [hf.2.2]⟩
      obtain ⟨-, e, c, hk, hg, -⟩ := hN.middle_of_mem hr hs₀ hqr
        (by linarith [hq.2.1]) (by linarith [hq.2.2]) hnf he.symm
      obtain ⟨-, -, hmid⟩ := hN.exists_middle hk e hg
      obtain ⟨y, hy, hy1, hy2, hy3⟩ : ∃ y ∈ middleSpan e, y ≠ -12 ∧ y ≠ 10 ∧
          y ∉ Icc (-9 : ℝ) 7 := by
        cases e
        · exact ⟨8, by norm_num [middleSpan], by norm_num, by norm_num, by norm_num⟩
        · exact ⟨-10, by norm_num [middleSpan], by norm_num, by norm_num, by norm_num⟩
      obtain ⟨s₁, hs₁, -, -, hf, -⟩ := hmid y hy hy1 hy2
      have hyd : ((2, y) : ℝ × ℝ) ∈ (F b).dom :=
        (F b).rect_subset ⟨⟨by norm_num, by norm_num⟩, middleSpan_subset e hy⟩
      have hout₁ : s₁ ∈ N.unpaired.outsideTimes (fragmentRegion F) r := by
        refine ⟨hs₁, fun h => hy3 ?_⟩
        replace h : (N.strand r s₁).1 ∈ fragmentRegion F := h
        rw [show (N.strand r s₁).1 = F b (2, y) from congrArg Prod.fst hf] at h
        exact Ioo_subset_Icc_self ((mem_fragmentRegion_iff hN.disjoint hyd).1 h).2
      refine ⟨s₀, ⟨hs₀, hout⟩, s₁, hout₁, fun hne => ?_⟩
      rw [← hne] at hf
      have hyq := (F b).injOn ((F b).rect_subset hqr) hyd (he.trans (congrArg Prod.fst hf))
      exact hy3 (by rw [show q = (2, y) from hyq] at hq; exact hq.2)
    · have hP : ContinuousOn (fun z => (N.strand r z).1) (Icc 0 1) :=
        continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
      have hev : ∀ᶠ z in 𝓝[Icc 0 1] s₀, z ∈ N.unpaired.outsideTimes (fragmentRegion F) r := by
        filter_upwards [self_mem_nhdsWithin,
          (hP s₀ hs₀).preimage_mem_nhdsWithin (isClosed_closure.isOpen_compl.mem_nhds hcl)]
          with z hz hz'
        exact ⟨hz, fun h => hz' (subset_closure h)⟩
      obtain ⟨z, hz, hne⟩ : ∃ z ∈ N.unpaired.outsideTimes (fragmentRegion F) r, z ≠ s₀ := by
        rcases hs₀.2.lt_or_eq with h | h
        · obtain ⟨z, hz1, hz2⟩ := (((nhdsWithin_Ioc_eq_nhdsGT h) ▸
            (hev.filter_mono (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_left hs₀.1))))).and self_mem_nhdsWithin).exists
          exact ⟨z, hz1, (mem_Ioi.1 hz2).ne'⟩
        · obtain ⟨z, hz1, hz2⟩ := (((nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < s₀ by linarith)) ▸
            (hev.filter_mono (nhdsWithin_mono _ (Ico_subset_Icc_self.trans
              (Icc_subset_Icc_right hs₀.2))))).and self_mem_nhdsWithin).exists
          exact ⟨z, hz1, (mem_Iio.1 hz2).ne⟩
      exact ⟨s₀, ⟨hs₀, hout⟩, z, hz, hne.symm⟩
  band r s hs h := by
    obtain ⟨hr, -, -, -, -, -, hν, -⟩ := hN.band_of_mem hcol hs h
    exact ⟨hN.slice r hr s hs, hν⟩

end Network

end DefectTQFT.FRS
