/-
The leftmost part of a sided finger in the diagram of the finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.BP.SidedFinger
import Canon.Lemmas.Topology.DiffOfPieces
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The start of a sided finger

The first region of a sided finger stays connected without the rectangle around the two new
circles, since only its cells at the two ends of the finger meet this rectangle.  So the leftmost
part of the finger stays in the region of the basepoint at its start.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isPreconnected_diff_coreBox`: regions with a basepoint.
* `FloerAnalysis.BP.IsSidedFinger.start_stabilised`: the leftmost part.
-/

open Set Metric Manifold3

noncomputable section

namespace FloerAnalysis.BP

/-- A rectangle that reaches past one end of a smaller one stays connected without it. -/
theorem isPreconnected_rect_diff {a b : ℝ} (hab : a < b) (h : a < -(3 / 2) ∨ 8 / 5 < b) :
    IsPreconnected ((Ioo a b ×ℂ Ioo (-4 : ℝ) 3) \
      (Icc (-(3 / 2) : ℝ) (8 / 5) ×ℂ Icc (-1 : ℝ) 1)) := by
  have hbox : ∀ s t : Set ℝ, Convex ℝ s → Convex ℝ t → IsPreconnected (s ×ℂ t) := fun s t hs ht =>
    ((hs.linear_preimage Complex.reLm).inter (ht.linear_preimage Complex.imLm)).isPreconnected
  set top := Ioo a b ×ℂ Ioo (1 : ℝ) 3
  set bot := Ioo a b ×ℂ Ioo (-4 : ℝ) (-1)
  set le := (Ioo a b ∩ Iio (-(3 / 2))) ×ℂ Ioo (-4 : ℝ) 3
  set ri := (Ioo a b ∩ Ioi (8 / 5)) ×ℂ Ioo (-4 : ℝ) 3
  have htop := hbox _ _ (convex_Ioo a b) (convex_Ioo (1 : ℝ) 3)
  have hbot := hbox _ _ (convex_Ioo a b) (convex_Ioo (-4 : ℝ) (-1))
  have hle := hbox _ _ ((convex_Ioo a b).inter (convex_Iio (-(3 / 2) : ℝ)))
    (convex_Ioo (-4 : ℝ) 3)
  have hri := hbox _ _ ((convex_Ioo a b).inter (convex_Ioi (8 / 5 : ℝ))) (convex_Ioo (-4 : ℝ) 3)
  have heq : (Ioo a b ×ℂ Ioo (-4 : ℝ) 3) \ (Icc (-(3 / 2) : ℝ) (8 / 5) ×ℂ Icc (-1 : ℝ) 1) =
      (top ∪ le ∪ bot) ∪ ri := by
    ext z
    simp only [top, le, bot, ri, Set.mem_sdiff, Complex.mem_reProdIm, mem_union, mem_inter_iff,
      mem_Ioo, mem_Icc, mem_Iio, mem_Ioi, not_and_or, not_le]
    constructor
    · rintro ⟨⟨hr, hi⟩, (h1 | h1) | (h1 | h1)⟩
      exacts [Or.inl (Or.inl (Or.inr ⟨⟨hr, h1⟩, hi⟩)), Or.inr ⟨⟨hr, h1⟩, hi⟩,
        Or.inl (Or.inr ⟨hr, hi.1, h1⟩), Or.inl (Or.inl (Or.inl ⟨hr, h1, hi.2⟩))]
    · rintro (((⟨hr, hi⟩ | ⟨⟨hr, h1⟩, hi⟩) | ⟨hr, hi⟩) | ⟨⟨hr, h1⟩, hi⟩)
      exacts [⟨⟨hr, by linarith [hi.1], hi.2⟩, Or.inr (Or.inr hi.1)⟩,
        ⟨⟨hr, hi⟩, Or.inl (Or.inl h1)⟩,
        ⟨⟨hr, hi.1, by linarith [hi.2]⟩, Or.inr (Or.inl hi.2)⟩, ⟨⟨hr, hi⟩, Or.inl (Or.inr h1)⟩]
  rw [heq]
  rcases h with h | h
  · obtain ⟨x, hx, hx'⟩ := exists_between (lt_min h hab)
    have hxb := lt_min_iff.1 hx'
    have htl : IsPreconnected (top ∪ le) :=
      IsPreconnected.union' ⟨⟨x, 2⟩, ⟨⟨hx, hxb.2⟩, by norm_num⟩, ⟨⟨hx, hxb.2⟩, hxb.1⟩, by norm_num⟩
        htop hle
    have hcore : IsPreconnected (top ∪ le ∪ bot) :=
      IsPreconnected.union' ⟨⟨x, -2⟩, Or.inr ⟨⟨⟨hx, hxb.2⟩, hxb.1⟩, by norm_num⟩,
        ⟨hx, hxb.2⟩, by norm_num⟩ htl hbot
    rcases eq_empty_or_nonempty ri with e | ⟨z, hz⟩
    · rwa [e, union_empty]
    · exact hcore.union' ⟨⟨z.re, 2⟩, Or.inl (Or.inl ⟨hz.1.1, by norm_num⟩), hz.1, by norm_num⟩ hri
  · obtain ⟨x, hx, hx'⟩ := exists_between (max_lt h hab)
    have hxa := max_lt_iff.1 hx
    have htr : IsPreconnected (top ∪ ri) :=
      IsPreconnected.union' ⟨⟨x, 2⟩, ⟨⟨hxa.2, hx'⟩, by norm_num⟩, ⟨⟨hxa.2, hx'⟩, hxa.1⟩,
        by norm_num⟩ htop hri
    have hcore : IsPreconnected (top ∪ ri ∪ bot) :=
      IsPreconnected.union' ⟨⟨x, -2⟩, Or.inr ⟨⟨⟨hxa.2, hx'⟩, hxa.1⟩, by norm_num⟩,
        ⟨hxa.2, hx'⟩, by norm_num⟩ htr hbot
    rw [show top ∪ le ∪ bot ∪ ri = top ∪ ri ∪ bot ∪ le by ac_rfl]
    rcases eq_empty_or_nonempty le with e | ⟨z, hz⟩
    · rwa [e, union_empty]
    · exact hcore.union' ⟨⟨z.re, 2⟩, Or.inl (Or.inl ⟨hz.1.1, by norm_num⟩), hz.1, by norm_num⟩ hle

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}

/-- A convex part of the base of the rectangle without a point of `C` has its cell above it, off
the circles and in one region. -/
theorem IsSidedFinger.slab_subset (h : IsSidedFinger D R φ C j) {s : Set ℝ} (hs : Convex ℝ s)
    (hbox : s ⊆ Ioo (-(11 / 5)) 3) (hC : ∀ c ∈ C, c ∉ s) {x : ℝ} (hx : x ∈ s) :
    φ '' (s ×ℂ Ioo (-4 : ℝ) 3) ⊆ cellRegion D φ x := by
  have hsub : s ×ℂ Ioo (-4 : ℝ) 3 ⊆ sidedBox := fun z hz =>
    ⟨hbox hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  refine (((hs.linear_preimage Complex.reLm).inter
    ((convex_Ioo (-4 : ℝ) 3).linear_preimage Complex.imLm)).isPreconnected.image φ
      (h.isDisc.contMDiffOn.continuousOn.mono hsub)).subset_connectedComponentIn
    (mem_image_of_mem φ (show (x : ℂ) ∈ s ×ℂ Ioo (-4 : ℝ) 3 from
      ⟨by simpa using hx, by norm_num⟩)) ?_
  rintro _ ⟨z, hz, rfl⟩ (hl | hu)
  · exact hC _ ((h.mem_lower z (hsub hz)).1 hl) hz.1
  · linarith [h.mem_upper z (hsub hz) hu, show (-4 : ℝ) < z.im from hz.2.1]

/-- The rectangle around the two new circles. -/
def coreBox : Set ℂ :=
  Icc (-(3 / 2) : ℝ) (8 / 5) ×ℂ Icc (-1 : ℝ) 1

/-- A region with a basepoint stays connected without the rectangle around the new circles. -/
theorem IsSidedFinger.isPreconnected_diff_coreBox (h : IsSidedFinger D R φ C j)
    {U : Set D.Surface} {y : D.Surface}
    (hU : U = connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ y) {m₀ : Fin D.k}
    (hm₀ : D.w m₀ ∈ U) : IsPreconnected (U \ φ '' coreBox) := by
  rw [coreBox]
  classical
  set T : Set ℂ := Icc (-(3 / 2) : ℝ) (8 / 5) ×ℂ Icc (-1 : ℝ) 1
  have hTbox : T ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hTc : IsClosed (φ '' T) := ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (h.isDisc.contMDiffOn.continuousOn.mono hTbox)).isClosed
  obtain ⟨m, M, hm, hM, hleft, hright, hmid⟩ : ∃ m M : ℝ, (0 < m ∧ m ≤ 3) ∧
      m ≤ M ∧ (∀ c ∈ C, c ∉ Ioo (-(11 / 5) : ℝ) m) ∧
      (∀ c ∈ C, c ∉ Ioo M 3) ∧ ∀ x : ℝ, m ≤ x → x ≤ M → x < 3 → x ∉ C →
        (∃ c ∈ C, c < x) ∧ ∃ c ∈ C, x < c := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨3, 3, by norm_num, le_rfl, by simp, by simp,
        fun x h1 _ h3 => absurd h1 (not_le.2 h3)⟩
    · have h1 := h.lt _ (C.min'_mem hne)
      have h2 := h.lt_three_halves _ (C.min'_mem hne)
      refine ⟨C.min' hne, C.max' hne, ⟨by linarith, by linarith⟩,
        C.min'_le _ (C.max'_mem hne),
        fun c hc hc' => not_lt.2 (C.min'_le c hc) hc'.2,
        fun c hc hc' => not_lt.2 (C.le_max' c hc) hc'.1, fun x ha hb _ hx => ?_⟩
      exact ⟨⟨_, C.min'_mem hne, ha.lt_of_ne fun e => hx (e ▸ C.min'_mem hne)⟩,
        _, C.max'_mem hne, hb.lt_of_ne fun e => hx (e.symm ▸ C.max'_mem hne)⟩
  set NL := φ '' (Ioo (-(11 / 5) : ℝ) m ×ℂ Ioo (-4 : ℝ) 3)
  set NR := φ '' (Ioo M 3 ×ℂ Ioo (-4 : ℝ) 3)
  have hboxL : Ioo (-(11 / 5) : ℝ) m ⊆ Ioo (-(11 / 5)) 3 := Ioo_subset_Ioo_right hm.2
  have hboxR : Ioo M 3 ⊆ Ioo (-(11 / 5)) 3 := Ioo_subset_Ioo_left (by linarith [hm.1])
  set N : Bool → Set D.Surface := fun b =>
    cond b (if NL ⊆ U then NL else ∅) (if NR ⊆ U then NR else ∅)
  have hsub : ∀ {s : Set ℝ}, s ⊆ Ioo (-(11 / 5)) 3 → s ×ℂ Ioo (-4 : ℝ) 3 ⊆ sidedBox :=
    fun hs z hz => ⟨hs hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hopen : ∀ {a b : ℝ}, Ioo a b ⊆ Ioo (-(11 / 5)) 3 →
      IsOpen (φ '' (Ioo a b ×ℂ Ioo (-4 : ℝ) 3)) := fun hs =>
    h.isDisc.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) (hsub hs)
  have hpiece : ∀ {a b : ℝ}, Ioo a b ⊆ Ioo (-(11 / 5)) 3 → (a < b → a < -(3 / 2) ∨ 8 / 5 < b) →
      IsPreconnected (φ '' (Ioo a b ×ℂ Ioo (-4 : ℝ) 3) \ φ '' T) := by
    intro a b hs hab
    rw [show φ '' (Ioo a b ×ℂ Ioo (-4 : ℝ) 3) \ φ '' T = φ '' ((Ioo a b ×ℂ Ioo (-4 : ℝ) 3) \ T)
      from Subset.antisymm (by
        rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
        exact mem_image_of_mem φ ⟨hz, fun hm' => hn (mem_image_of_mem φ hm')⟩) (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨mem_image_of_mem φ hz.1,
          fun hm' => hz.2 ((h.isDisc.injOn.mem_image_iff hTbox (hsub hs hz.1)).1 hm')⟩)]
    refine IsPreconnected.image ?_ φ
      (h.isDisc.contMDiffOn.continuousOn.mono (sdiff_subset.trans (hsub hs)))
    rcases lt_or_ge a b with hlt | hge
    · exact isPreconnected_rect_diff hlt (hab hlt)
    · have e : Ioo a b ×ℂ Ioo (-4 : ℝ) 3 = ∅ := eq_empty_of_forall_notMem fun z hz =>
        not_lt.2 hge (hz.1.1.trans hz.1.2)
      rw [e, empty_sdiff]
      exact isPreconnected_empty
  refine (hU ▸ isPreconnected_connectedComponentIn : IsPreconnected U).diff_of_pieces hTc (N := N)
    (fun b => ?_) (fun b => ?_) (fun b b' hne => ?_) ?_ (fun b => ?_)
  · cases b <;> simp only [N, cond_true, cond_false] <;> split_ifs
    exacts [hopen hboxR, isOpen_empty, hopen hboxL, isOpen_empty]
  · cases b <;> simp only [N, cond_true, cond_false] <;> split_ifs with e
    exacts [e, empty_subset _, e, empty_subset _]
  · have hd : Disjoint (if NL ⊆ U then NL else ∅) (if NR ⊆ U then NR else ∅) := by
      split_ifs <;> try simp
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      obtain rfl := h.isDisc.injOn (hsub hboxR hw) (hsub hboxL hz) e
      linarith [show w.re < m from hz.1.2, show M < w.re from hw.1.1]
    cases b <;> cases b'
    exacts [absurd rfl hne, hd.symm, hd, absurd rfl hne]
  · rintro x ⟨hxU, z, hz, rfl⟩
    have hzbox := hTbox hz
    have him : z.im ∈ Ioo (-4 : ℝ) 3 := ⟨by linarith [hz.2.1], hzbox.2.2⟩
    have hoff : φ z ∉ circleSet D.lower ∪ circleSet D.upper :=
      connectedComponentIn_subset _ _ (hU ▸ hxU)
    have hC : z.re ∉ C := fun e => hoff (Or.inl ((h.mem_lower z hzbox).2 e))
    have hslab : ∀ {s : Set ℝ}, Convex ℝ s → s ⊆ Ioo (-(11 / 5)) 3 → (∀ c ∈ C, c ∉ s) →
        z.re ∈ s → φ '' (s ×ℂ Ioo (-4 : ℝ) 3) ⊆ U := fun hs hbox hsC hzs => by
      have hR := h.slab_subset hs hbox hsC hzs
      rw [hU] at hxU ⊢
      rw [connectedComponentIn_eq hxU,
        ← connectedComponentIn_eq (hR ⟨z, ⟨hzs, him⟩, rfl⟩)]
      exact hR
    rcases lt_or_ge z.re m with h1 | h1
    · refine mem_iUnion.2 ⟨true, ?_⟩
      simp only [N, cond_true]
      rw [if_pos (hslab (convex_Ioo _ _) hboxL hleft ⟨hzbox.1.1, h1⟩)]
      exact ⟨z, ⟨⟨hzbox.1.1, h1⟩, him⟩, rfl⟩
    rcases lt_or_ge M z.re with h2 | h2
    · refine mem_iUnion.2 ⟨false, ?_⟩
      simp only [N, cond_false]
      rw [if_pos (hslab (convex_Ioo _ _) hboxR hright ⟨h2, hzbox.1.2⟩)]
      exact ⟨z, ⟨⟨h2, hzbox.1.2⟩, him⟩, rfl⟩
    · obtain ⟨hlo, hhi⟩ := hmid z.re h1 h2 hzbox.1.2 hC
      have hcell : φ z ∈ cellRegion D φ z.re := h.slab_subset (convex_singleton z.re)
        (singleton_subset_iff.2 hzbox.1) (fun c hc e => hC (mem_singleton_iff.1 e ▸ hc)) rfl
        ⟨z, ⟨rfl, him⟩, rfl⟩
      have hUeq : cellRegion D φ z.re = U :=
        (connectedComponentIn_eq hcell).trans (hU.trans (connectedComponentIn_eq (hU ▸ hxU))).symm
      exact absurd ⟨m₀, rfl⟩ (disjoint_left.1 (h.square z.re hC hlo hhi).1 (hUeq ▸ hm₀))
  · cases b <;> simp only [N, cond_true, cond_false] <;> split_ifs
    exacts [hpiece hboxR fun _ => Or.inr (by norm_num),
      by rw [empty_sdiff]; exact isPreconnected_empty,
      hpiece hboxL fun _ => Or.inl (by norm_num),
      by rw [empty_sdiff]; exact isPreconnected_empty]

/-- **The leftmost part of a sided finger** is in the region of its basepoint in the diagram of
the finger. -/
theorem IsSidedFinger.start_stabilised (h : IsSidedFinger D R φ C j) :
    φ (-(9 / 5)) ∈ connectedComponentIn
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∪
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper)ᶜ (D.w j) := by
  set T : Set ℂ := coreBox
  have hTbox : T ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hW := h.isPreconnected_diff_coreBox (U := cellRegion D φ 0) rfl h.start
  have hL := h.slab_subset (convex_Ioo (-(11 / 5) : ℝ) (9 / 10))
    (Ioo_subset_Ioo_right (by norm_num)) (fun c hc hc' => (h.lt c hc).not_gt hc'.2)
    (x := 0) ⟨by norm_num, by norm_num⟩
  have hin : ∀ c : ℂ, c = -(1 / 2) ∨ c = 1 / 2 → sphere c 1 ⊆ T := by
    intro c hc w hw
    rw [mem_sphere_iff_norm] at hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq hw)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans_eq hw)
    rcases hc with rfl | rfl <;> simp at h1 h2 <;>
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  refine hW.subset_connectedComponentIn ⟨h.start, fun hm' => ?_⟩ ?_ ⟨?_, ?_⟩
  · exact disjoint_left.1 h.avoids (image_mono hTbox hm') (Or.inl ⟨j, rfl⟩)
  · rintro x ⟨hxU, hxT⟩
    have hoff : x ∉ circleSet D.lower ∪ circleSet D.upper := connectedComponentIn_subset _ _ hxU
    set P := h.isStraightFinger.isFingerDisc.pairData
    rw [mem_compl_iff, P.circleSet_lower, P.circleSet_upper]
    rintro ((e | e) | (e | e))
    · rw [show range P.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _] at e
      exact hxT (image_mono (hin _ (Or.inl rfl)) e)
    · exact hoff (Or.inl e)
    · rw [show range P.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _] at e
      exact hxT (image_mono (hin _ (Or.inr rfl)) e)
    · exact hoff (Or.inr e)
  · refine hL ⟨_, ⟨?_, ?_⟩, rfl⟩
    · simp only [mem_preimage, Complex.neg_re, mem_Ioo]
      norm_num
    · simp only [mem_preimage, Complex.neg_im, mem_Ioo]
      norm_num
  · rintro ⟨w, hw, e⟩
    have hb : (-(9 / 5) : ℂ) ∈ sidedBox :=
      ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
    obtain rfl := h.isDisc.injOn (hTbox hw) hb e
    have := hw.1.1
    norm_num at this

end FloerAnalysis.BP
