/-
The points of a splice with the pushed fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitSplice
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.BentFaces

/-!
# The points of the pushed fragments

In a frame a network spliced with the pushed fragments shows the fragment and the middle line,
outside the frames the shadow of the network it is made from.  With the discs of the insertions
coned it shows in each frame the bent line, so its faces stay discs.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.mem_trace_iff`: the points in a frame.
* `DefectTQFT.FRS.Network.IsSlitSplice.hasDiscFaces_coned`: the faces.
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

theorem ExitRibbon.drawnSpan_subset (r : ExitRibbon) {y : ℝ}
    (hy : y ∈ Icc r.drawnSpan.1 r.drawnSpan.2) : r.graphPoint y ∈ frameRect := by
  by_cases h : r ≠ .into ∧ r ≠ .out
  · exact coreRect_subset (ExitRibbon.graphPoint_mem_coreRect h hy)
  · have hb := isBend_slitBend.mem y
    rw [not_and_or, not_not, not_not] at h
    rcases h with rfl | rfl <;>
      simp only [ExitRibbon.drawnSpan, ExitRibbon.modelSpan, mem_Icc] at hy <;>
      simp only [ExitRibbon.graphPoint, ExitRibbon.modelPlace, ExitRibbon.place] <;>
      exact ⟨⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩, by linarith [hy.1, hy.2],
        by linarith [hy.1, hy.2]⟩

/-- The drawn fragment in a frame. -/
def fragmentPicture : Set (ℝ × ℝ) :=
  (⋃ c : ExitCoupon, c.rectSet) ∪
    ⋃ r : ExitRibbon, r.graphPoint '' Icc r.drawnSpan.1 r.drawnSpan.2

/-- Inside the rectangle the picture is the fragment. -/
theorem framePicture_iff_fragment {q : ℝ × ℝ} (hq : q ∈ coreRect) :
    q ∈ framePicture ↔ q ∈ fragmentPicture := by
  refine ⟨fun h => h.resolve_right fun ⟨_, hy⟩ => ?_, Or.inl⟩
  rcases hy with hy | hy <;> linarith [hq.2.1, hq.2.2]

/-- Outside it the picture is the middle line. -/
theorem framePicture_iff_middle {q : ℝ × ℝ} (hq : q ∈ frameRect) (hn : q ∉ coreRect) :
    q ∈ framePicture ↔ q.1 = 2 := by
  constructor
  · rintro ((hc | hr) | ⟨hx, -⟩)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
      exact absurd (c.rectSet_subset_coreRect hc) hn
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hr
      by_cases h : r ≠ .into ∧ r ≠ .out
      · exact absurd (ExitRibbon.graphPoint_mem_coreRect h hy) hn
      rw [not_and_or, not_not, not_not] at h
      rcases h with rfl | rfl
      · obtain ⟨hy1, hy2⟩ : (-10 : ℝ) ≤ y ∧ y ≤ 49 / 10 := hy
        have hb := isBend_slitBend.mem y
        refine slitBend_of_le (le_trans (not_lt.1 fun h => hn ?_) (by norm_num : (-9 : ℝ) ≤ -8))
        show (slitBend y, y) ∈ coreRect
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, h, by linarith⟩
      · rfl
    · exact hx
  · intro hx
    refine Or.inr ⟨hx, ?_⟩
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hn ⟨by rw [hx]; norm_num, h.1, h.2⟩

variable (h₀ : IsColumnData D F m κ)

/-- **The points of the model** in a frame. -/
theorem mem_trace_slitModel_iff {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect) :
    F b q ∈ (slitModel h₀).trace ↔ q ∈ fragmentPicture := by
  have hback : ∀ b' p, p ∈ frameRect → F b' p = F b q → b' = b ∧ p = q := fun b' p hp e => by
    obtain rfl : b' = b := by
      by_contra hne
      exact (h₀.disjoint b' b hne).ne_of_mem (mem_image_of_mem _ ((F b').rect_subset hp))
        (mem_image_of_mem _ ((F b).rect_subset hq)) e
    exact ⟨rfl, (F b').injOn ((F b').rect_subset hp) ((F b').rect_subset hq) e⟩
  constructor
  · rintro (hx | hx)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      obtain ⟨b', d, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c
      rw [slitModel_plaque_image] at hc
      obtain ⟨p, hp, e⟩ := hc
      obtain ⟨-, rfl⟩ := hback b' p (coreRect_subset (d.rectSet_subset_coreRect hp)) e
      exact Or.inl (mem_iUnion.2 ⟨d, hp⟩)
    · obtain ⟨ρ, s, hs, e⟩ := mem_iUnion.1 hx
      obtain ⟨b', r, rfl⟩ := exists_fragmentRibbon isBend_slitBend h₀ ρ
      simp only [slitModel_point] at e
      obtain ⟨-, e'⟩ := hback b' _ (r.drawnSpan_subset (r.drawnLevel_mem hs)) e
      exact Or.inr (mem_iUnion.2 ⟨r, _, r.drawnLevel_mem hs, e'⟩)
  · rintro (h | h)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨slitCoupon h₀ b d,
        slitModel_plaque_image h₀ b d ▸ mem_image_of_mem _ hd⟩)
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 h
      rw [← r.image_drawnLevel] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨slitRibbon h₀ b r, s, hs, slitModel_point h₀ b r s⟩)

namespace Network.IsSlitSplice

variable {h₀} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {N H : Network X}
  (hS : IsSlitSplice h₀ depth proj N H)

include hS

theorem trace_diff : N.trace \ fragmentRegion F = N.shadow \ fragmentRegion F := by
  refine Subset.antisymm ?_ (sdiff_subset_sdiff_left (union_subset_union_right _
    (iUnion_subset fun r => iUnion_subset fun _ =>
      subset_iUnion (fun r => (fun s => (N.strand r s).1) '' Icc 0 1) r)))
  rintro x ⟨hx | hx, hn⟩
  · exact ⟨Or.inl hx, hn⟩
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    exact ⟨Or.inr (mem_iUnion₂.2 ⟨r, hS.old_planar_of_outside hs hn, s, hs, rfl⟩), hn⟩

theorem trace_splice :
    H.trace = (slitModel h₀).trace ∩ fragmentRegion F ∪ N.shadow \ fragmentRegion F := by
  rw [← hS.trace_diff]
  exact hS.splice.trace_eq hS.model_spliceable.coupon hS.old_spliceable.coupon

/-- **The points in a frame** are the fragment and the middle line. -/
theorem mem_trace_iff {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect) :
    F b q ∈ H.trace ↔ q ∈ framePicture := by
  have hO : F b q ∈ fragmentRegion F ↔ q ∈ coreRect :=
    mem_fragmentRegion_iff (fun _ _ h => h₀.disjoint _ _ h) ((F b).rect_subset hq)
  rw [hS.trace_splice]
  by_cases h : q ∈ coreRect
  · rw [framePicture_iff_fragment h, ← mem_trace_slitModel_iff h₀ hq]
    exact ⟨fun hx => hx.elim And.left fun hx => absurd (hO.2 h) hx.2,
      fun hx => Or.inl ⟨hx, hO.2 h⟩⟩
  · rw [framePicture_iff_middle hq h]
    constructor
    · rintro (⟨-, hx⟩ | ⟨hx, -⟩)
      · exact absurd (hO.1 hx) h
      · exact (((hS.prepared.clear b).shadow q hq).1 hx).resolve_left
          fun hf => h (fieldRect_subset_coreRect hf)
    · exact fun hx => Or.inr
        ⟨((hS.prepared.clear b).shadow q hq).2 (Or.inr hx), fun hx' => h (hO.1 hx')⟩

/-- Outside the frames the network is as before. -/
theorem mem_trace_iff_of_notMem {x : X.carrier} (hx : ∀ b, x ∉ F b '' frameRect) :
    x ∈ H.trace ↔ x ∈ N.shadow := by
  have hn : x ∉ fragmentRegion F := fun h => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact hx b (image_mono coreRect_subset hb)
  rw [hS.trace_splice]
  exact ⟨fun h => h.elim (fun h => absurd h.2 hn) And.left, fun h => Or.inr ⟨h, hn⟩⟩

end Network.IsSlitSplice

omit [RightRigidCategory C] in
/-- The discs of the insertions lie in the frames. -/
theorem BulkFrame.carrier_insertionDisc {b : X.Bulk} (G : BulkFrame X b) :
    G.insertionDisc.carrier ⊆ G '' frameRect :=
  G.insertionDisc_spec.2.2.1 ▸ image_mono fun q hq =>
    mem_frameRect_of_discSq (show discSq q ≤ 25 by linarith [show discSq q ≤ 576 / 25 from hq])

include h₀ in
omit [RightRigidCategory C] in
/-- A point of one frame is in the disc of no other insertion. -/
theorem mem_insertionDisc_unique {b b' : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect)
    (h : F b q ∈ (F b').insertionDisc.carrier) : b' = b := by
  by_contra hne
  obtain ⟨p, hp, e⟩ := (F b').carrier_insertionDisc h
  exact (h₀.disjoint b' b hne).ne_of_mem (mem_image_of_mem _ ((F b').rect_subset hp))
    (mem_image_of_mem _ ((F b).rect_subset hq)) e

/-- Where a radius leaves the disc of an insertion. -/
theorem exists_rim_on_exitRays {q : ℝ × ℝ} (hd : discSq q ≤ 576 / 25) (h : q ∈ exitRays) :
    ∃ p ∈ exitRays, discSq p = 576 / 25 ∧ ∃ s ∈ Icc (0 : ℝ) 1, unbend q = s • unbend p := by
  obtain ⟨hv, hu⟩ := h
  set κ : ℝ := if q.1 - lineShift q.2 = 0 then 24 / 5 else √(2304 / 125)
  have hκ : 0 < κ := by
    simp only [κ]
    split <;> positivity
  refine ⟨rebend ((if q.1 - lineShift q.2 = 0 then 0 else κ / 2), κ), ?_, ?_, q.2 / κ, ?_, ?_⟩
  · refine ⟨hκ.le, ?_⟩
    simp only [rebend, add_sub_cancel_right]
    split <;> simp
  · simp only [discSq, rebend, add_sub_cancel_right, κ]
    split
    · norm_num
    · rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  · refine ⟨div_nonneg hv hκ.le, (div_le_one hκ).2 ?_⟩
    simp only [discSq, κ] at hd ⊢
    split
    · nlinarith [sq_nonneg (q.1 - lineShift q.2)]
    · have hu' := hu.resolve_left ‹_›
      rw [hu'] at hd
      exact (Real.le_sqrt hv (by norm_num)).2 (by nlinarith)
  · rw [unbend_rebend]
    rcases eq_or_ne (q.1 - lineShift q.2) 0 with h0 | h0
    · rw [if_pos h0]
      exact Prod.ext (by simp [unbend, h0]) (by simp [unbend]; field_simp)
    · rw [if_neg h0]
      exact Prod.ext (by simp [unbend, hu.resolve_left h0]; field_simp)
        (by simp [unbend]; field_simp)

theorem mem_exitRays_of_smul {q p : ℝ × ℝ} (hp : p ∈ exitRays) {s : ℝ} (hs : 0 ≤ s)
    (e : unbend q = s • unbend p) : q ∈ exitRays := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [unbend, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  obtain ⟨hv, hu⟩ := hp
  refine ⟨e2 ▸ mul_nonneg hs hv, ?_⟩
  rcases hu with hu | hu
  · exact Or.inl (by rw [e1, hu, mul_zero])
  · exact Or.inr (by rw [e1, hu, e2]; ring)

theorem discPoint_eq_iff {q p : ℝ × ℝ} {s : ℝ} :
    insertionPoint q = discCentre + s • (insertionPoint p - discCentre) ↔
      unbend q = s • unbend p := by
  rw [← sub_eq_iff_eq_add', discPoint_sub, discPoint_sub]
  constructor
  · intro e
    refine Prod.ext ?_ ?_
    · simpa [unbend] using congrArg (fun z : Net.Plane => z 0) e
    · simpa [unbend] using congrArg (fun z : Net.Plane => z 1) e
  · intro e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    ext i
    fin_cases i <;> simpa [unbend] using ‹_›

namespace Network.IsSlitSplice

variable {h₀} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {N H : Network X}
  (hS : IsSlitSplice h₀ depth proj N H)

include hS

/-- In a disc the cone is the two radii. -/
theorem mem_cone_iff {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect) :
    F b q ∈ (F b).insertionDisc.cone H.trace ↔ discSq q ≤ 576 / 25 ∧ q ∈ exitRays := by
  obtain ⟨hc, -, hcar, -, hco⟩ := (F b).insertionDisc_spec
  have hmem := fun {p : ℝ × ℝ} (hp : p ∈ frameRect) =>
    (F b).mem_insertionDisc ((F b).rect_subset hp)
  constructor
  · rintro ⟨hx, p', ⟨hp', hrim⟩, s, hs, e⟩
    have hd : discSq q ≤ 576 / 25 := (hmem hq).1.1 hx
    obtain ⟨p, hp, rfl⟩ := (F b).carrier_insertionDisc (Net.Disc.rim_subset_carrier _ hrim)
    have hpr : discSq p = 576 / 25 := (hmem hp).2.2.1 hrim
    rw [hco q (by linarith), hco p (by linarith), hc, discPoint_eq_iff] at e
    exact ⟨hd, mem_exitRays_of_smul ((framePicture_iff_onRays (by linarith) hpr.le).1
      ((hS.mem_trace_iff hp).1 hp')) hs.1 e⟩
  · rintro ⟨hd, hr⟩
    obtain ⟨p, hp, hpr, s, hs, e⟩ := exists_rim_on_exitRays hd hr
    have hpf : p ∈ frameRect := mem_frameRect_of_discSq (by linarith)
    refine ⟨(hmem hq).1.2 hd, F b p, ⟨(hS.mem_trace_iff hpf).2 ((framePicture_iff_onRays
      (by linarith) hpr.le).2 hp), (hmem hpf).2.2.2 hpr⟩, s, hs, ?_⟩
    rwa [hco q (by linarith), hco p (by linarith), hc, discPoint_eq_iff]

/-- **With the discs coned a frame shows the bent line.** -/
theorem mem_coned_iff {b : X.Bulk} {q : ℝ × ℝ} (hq : q ∈ frameRect) :
    F b q ∈ H.coned (fun b => (F b).insertionDisc) ↔ q ∈ bentLine slitBend := by
  have hm := (F b).mem_insertionDisc ((F b).rect_subset hq)
  have huniq : ∀ {b'}, F b q ∈ (F b').insertionDisc.carrier → b' = b := fun h =>
    mem_insertionDisc_unique h₀ hq h
  rcases le_or_gt (discSq q) (576 / 25) with hd | hd
  · rw [bentLine_iff_onRays hd]
    constructor
    · rintro (⟨hx, hn⟩ | hx)
      · have hge : 576 / 25 ≤ discSq q := not_lt.1 fun h =>
          hn (mem_iUnion.2 ⟨b, hm.2.1.2 h⟩)
        exact (framePicture_iff_onRays (by linarith) hd).1 ((hS.mem_trace_iff hq).1 hx)
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 hx
        obtain rfl := huniq hb'.1
        exact ((hS.mem_cone_iff hq).1 hb').2
    · exact fun h => Or.inr (mem_iUnion.2 ⟨b, (hS.mem_cone_iff hq).2 ⟨hd, h⟩⟩)
  · rw [← framePicture_iff_bentLine hq hd.le, ← hS.mem_trace_iff hq]
    constructor
    · rintro (⟨hx, -⟩ | hx)
      · exact hx
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 hx
        obtain rfl := huniq hb'.1
        linarith [hm.1.1 hb'.1]
    · refine fun hx => Or.inl ⟨hx, fun h => ?_⟩
      obtain ⟨b', hb'⟩ := mem_iUnion.1 h
      obtain rfl := huniq (Net.Disc.openPart_subset_carrier _ hb')
      linarith [hm.2.1.1 hb']

theorem mem_coned_iff_of_notMem {x : X.carrier} (hx : ∀ b, x ∉ F b '' frameRect) :
    x ∈ H.coned (fun b => (F b).insertionDisc) ↔ x ∈ N.shadow := by
  rw [← hS.mem_trace_iff_of_notMem hx]
  have hn : ∀ b, x ∉ (F b).insertionDisc.carrier := fun b h =>
    hx b ((F b).carrier_insertionDisc h)
  refine ⟨fun h => h.elim And.left fun h => ?_, fun h => Or.inl ⟨h, fun h' => ?_⟩⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact absurd hb.1 (hn b)
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h'
    exact hn b (Net.Disc.openPart_subset_carrier _ hb)

/-- **The faces stay discs.** -/
theorem hasDiscFaces_coned : HasDiscFaces depth (H.coned fun b => (F b).insertionDisc) := by
  classical
  have hdis : ∀ b b', b ≠ b' → ∀ q ∈ frameRect, F b q ∉ F b' '' frameRect :=
    fun b b' hne q hq h => disjoint_left.1 (h₀.disjoint b b' hne)
      (mem_image_of_mem _ ((F b).rect_subset hq)) (image_mono (F b').rect_subset h)
  set S : Finset X.Bulk → Set X.carrier := fun T =>
    {x | (∀ b ∈ T, x ∉ F b '' frameRect) ∧ x ∈ N.shadow ∨
      ∃ b ∈ T, x ∈ F b '' (frameRect ∩ bentLine slitBend)}
  have hS' : ∀ T b q, q ∈ frameRect →
      (F b q ∈ S T ↔ if b ∈ T then q ∈ bentLine slitBend else F b q ∈ N.shadow) := by
    intro T b q hq
    split_ifs with hb
    · refine ⟨?_, fun h => Or.inr ⟨b, hb, q, ⟨hq, h⟩, rfl⟩⟩
      rintro (⟨h, -⟩ | ⟨b', -, p, ⟨hp, hp'⟩, e⟩)
      · exact absurd (mem_image_of_mem _ hq) (h b hb)
      · obtain rfl : b' = b := by
          by_contra hne
          exact hdis b b' (Ne.symm hne) q hq ⟨p, hp, e⟩
        rwa [← (F b').injOn ((F b').rect_subset hp) ((F b').rect_subset hq) e]
    · refine ⟨?_, fun h => Or.inl ⟨fun b' hb' => hdis b b' (fun e => hb (e ▸ hb')) q hq, h⟩⟩
      rintro (⟨-, h⟩ | ⟨b', hb', p, ⟨hp, -⟩, e⟩)
      · exact h
      · exact absurd ⟨p, hp, e⟩ (hdis b b' (fun e => hb (e ▸ hb')) q hq)
  have hall : ∀ T, HasDiscFaces depth (S T) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      rw [show S ∅ = N.shadow from Set.ext fun x => by simp [S]]
      exact hS.prepared.faces
    | @insert b T hb ih =>
      have hbend := isBend_slitBend
      refine hasDiscFaces_bentLine (F b) hbend.contDiff.continuous hbend.mem
        (fun y hy => slitBend_of_le hy) (fun y hy => ?_) ?_ (hS.prepared.deep b) ih
        (fun q hq => ?_) (fun q hq => ?_) fun x hx => ?_
      · rw [slitBend_of_ge hy.1]
        norm_num
      · rw [slitBend_of_ge (by norm_num)]
        norm_num
      · rw [hS' T b q hq, if_neg hb]
        exact (hS.prepared.clear b).shadow q hq
      · rw [hS' _ b q hq, if_pos (Finset.mem_insert_self b T)]
      · have hx' : ∀ K : Set (ℝ × ℝ), x ∉ F b '' (frameRect ∩ K) :=
          fun K h => hx (image_mono inter_subset_left h)
        simp only [S, mem_ofPred_eq, Finset.forall_mem_insert, Finset.exists_mem_insert]
        simp [hx, hx']
  rw [show H.coned (fun b => (F b).insertionDisc) = S Finset.univ from Set.ext fun x => ?_]
  · exact hall _
  · by_cases hx : ∃ b, x ∈ F b '' frameRect
    · obtain ⟨b, q, hq, rfl⟩ := hx
      rw [hS' _ b q hq, if_pos (Finset.mem_univ b), hS.mem_coned_iff hq]
    · simp only [not_exists] at hx
      rw [hS.mem_coned_iff_of_notMem hx]
      exact ⟨fun h => Or.inl ⟨fun b _ => hx b, h⟩, fun h => h.elim And.right
        fun ⟨b, _, hb⟩ => absurd (image_mono inter_subset_left hb) (hx b)⟩

end Network.IsSlitSplice

end DefectTQFT.FRS

end
