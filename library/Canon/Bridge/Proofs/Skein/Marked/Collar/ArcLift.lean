/-
Lifts of returning arcs to the strip and the discs they bound.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.ChordDisc
import Canon.Bridge.Proofs.Skein.Marked.Collar.Lift
import Canon.Bridge.Proofs.Skein.Marked.Collar.Returning

/-!
# The half disc of an arc in the collar

An arc without double points in the closed collar lifts to an arc of the strip with ends on the
real line, less than one period apart.  The disc under the lift maps injectively into the collar.

## Main definitions

* `Skein.MarkedBridge.IsArcLift π T i L`: a lift of an arc, read from left to right.
* `Skein.MarkedBridge.endsUnder π T L`: the ends under a lift.

## Main results

* `Skein.MarkedBridge.exists_isArcLift`: lifts exist.
* `Skein.MarkedBridge.IsArcLift.injOn_collarStrip`: the disc under a lift maps injectively.
* `Skein.MarkedBridge.IsArcLift.mem_of_mem_disc`: a curve that avoids the arc and has a point in
  the image of the disc stays there.
-/

noncomputable section

open Set Metric Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier} {T : Tangle S.punctured}
  {i : Fin T.numArcs} {L : ℝ → ℂ} {F : ℂ → ℂ}

variable (π T) in
/-- A lift of an arc to the closed strip, with the end on the left first. -/
structure IsArcLift (i : Fin T.numArcs) (L : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn L (Icc 0 1)
  mem_strip : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im ∈ Icc (0 : ℝ) 1
  image : (fun t => collarStrip π (L t)) '' Icc 0 1 = T.arcShadow i '' Icc 0 1
  injOn : InjOn (fun t => collarStrip π (L t)) (Icc 0 1)
  im_zero : (L 0).im = 0
  im_one : (L 1).im = 0
  im_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L t).im
  lt : (L 0).re < (L 1).re

variable (π T) in
/-- The ends of a tangle that lie under a lift of an arc. -/
def endsUnder (L : ℝ → ℂ) : Set T.End :=
  {p | ((T.endPoint p).proj.1 : S.carrier) ∈
    collarStrip π '' (Complex.ofReal '' Ioo (L 0).re (L 1).re)}

/-- A continuous lift of an arc with distinct ends, reversed if need be, is a lift from left to
right. -/
theorem exists_isArcLift_of_lift (hπ : IsBoundaryStrip S π) (hd : T.IsEmbeddedDiagram)
    (hL : ContinuousOn L (Icc 0 1))
    (hLA : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im ∈ Icc (0 : ℝ) 1 ∧ collarStrip π (L t) = T.arcShadow i t) :
    ∃ L', IsArcLift π T i L' ∧ (L' = L ∨ L' = fun t => L (1 - t)) := by
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im ∈ Ico (0 : ℝ) 2 := fun t ht =>
    ⟨(hLA t ht).1.1, (hLA t ht).1.2.trans_lt one_lt_two⟩
  have hinj : InjOn (fun t => collarStrip π (L t)) (Icc 0 1) := fun s hs t ht e =>
    (hd.2.2.2.2 i i s hs t ht (Subtype.ext
      ((hLA s hs).2.symm.trans (Eq.trans e (hLA t ht).2)))).2
  have hbd : ∀ b, (L (endTime b)).im = 0 := fun b =>
    (hπ.collarStrip_mem_boundary_iff (hst _ (endTime_mem b))).1
      ((hLA _ (endTime_mem b)).2 ▸ arcShadow_endTime_mem_boundary i b)
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L t).im := fun t ht =>
    (hLA t (Ioo_subset_Icc_self ht)).1.1.lt_of_ne fun e => arcShadow_notMem_boundary i ht
      ((hLA t (Ioo_subset_Icc_self ht)).2 ▸
        (hπ.collarStrip_mem_boundary_iff (hst t (Ioo_subset_Icc_self ht))).2 e.symm)
  have himg : (fun t => collarStrip π (L t)) '' Icc 0 1 = T.arcShadow i '' Icc 0 1 :=
    image_congr fun t ht => (hLA t ht).2
  have hflip : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases lt_trichotomy (L 0).re (L 1).re with h | h | h
  · exact ⟨L, ⟨hL, fun t ht => (hLA t ht).1, himg, hinj, hbd false, hbd true, hpos, h⟩, .inl rfl⟩
  · refine absurd (hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ?_) zero_ne_one
    exact congrArg (collarStrip π) (Complex.ext h ((hbd false).trans (hbd true).symm))
  · refine ⟨fun t => L (1 - t), ⟨hL.comp (by fun_prop) hflip, fun t ht => (hLA _ (hflip ht)).1, ?_,
      fun s hs t ht e => by
        have := hinj (hflip hs) (hflip ht) e
        linarith,
      by simpa [endTime] using hbd true, by simpa [endTime] using hbd false,
      fun t ht => hpos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h⟩, .inr rfl⟩
    rw [← himg, ← image_image (fun t => collarStrip π (L t)) (fun t : ℝ => 1 - t)]
    simp

/-- An arc in the closed collar has a lift from left to right. -/
theorem exists_isArcLift (hπ : IsBoundaryStrip S π) (hd : T.IsEmbeddedDiagram)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, T.arcShadow i t ∈ closedCollar π) :
    ∃ L, IsArcLift π T i L := by
  obtain ⟨L, hL, hLA⟩ := hπ.exists_lift (T.continuousOn_arcShadow i) hi
  obtain ⟨L', hL', -⟩ := exists_isArcLift_of_lift hπ hd hL hLA
  exact ⟨L', hL'⟩

namespace IsArcLift

/-- The lift lies in the strip. -/
lemma im_mem (h : IsArcLift π T i L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (L t).im ∈ Ico (0 : ℝ) 2 :=
  ⟨(h.mem_strip t ht).1, (h.mem_strip t ht).2.trans_lt one_lt_two⟩

/-- The lift is injective. -/
lemma injOn_lift (h : IsArcLift π T i L) : InjOn L (Icc 0 1) := fun _ hs _ ht e =>
  h.injOn hs ht (congrArg (collarStrip π) e)

/-- Translates of a lift by a non-zero whole number are disjoint from it. -/
lemma add_int_ne (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π) {n : ℤ} (hn : n ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : L s + n ≠ L t := fun e => by
  have := h.injOn hs ht ((hπ.collarStrip_add_int (h.im_mem hs) n).symm.trans (congrArg _ e))
  subst this
  exact hn (by simpa using e)

/-- The lift bounds a disc with the segment between its ends. -/
lemma exists_disc (h : IsArcLift π T i L) : ∃ F, IsChordDisc L F :=
  exists_isChordDisc h.continuousOn h.injOn_lift h.im_zero h.im_one h.im_pos h.lt

/-- The ends of a lift are less than one period apart. -/
theorem span_lt_one (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π) :
    (L 1).re - (L 0).re < 1 := by
  by_contra hge
  rcases (not_lt.1 hge).eq_or_lt with he | hlt
  · refine h.add_int_ne hπ one_ne_zero (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (Complex.ext ?_ (by simp [h.im_zero, h.im_one]))
    simp
    linarith
  obtain ⟨F, hF⟩ := h.exists_disc
  obtain ⟨t, ht, s, hs, e⟩ := hF.not_interlaced h.continuousOn
    (fun t ht => (h.mem_strip t ht).1) h.im_pos (v := fun t => L t + ((1 : ℤ) : ℂ))
    (h.continuousOn.add continuousOn_const)
    ⟨(L 0).re + 1, ⟨by linarith, by linarith⟩, Complex.ext (by simp) (by simp [h.im_zero])⟩
    (by simp [h.im_one])
    (by
      rintro ⟨x, hx, e⟩
      have := congrArg Complex.re e
      simp at this
      linarith [hx.2])
    fun t ht => by simpa using h.im_pos t ht
  exact h.add_int_ne hπ one_ne_zero ht hs e.symm

/-- The closed disc under a lift lies in the closed strip. -/
lemma im_mem_disc (h : IsArcLift π T i L) (hF : IsChordDisc L F) {z : ℂ}
    (hz : z ∈ F '' closedBall 0 1) : z.im ∈ Icc (0 : ℝ) 1 := by
  rcases hF.mem_image_closedBall_iff.1 hz with hz | ⟨t, ht, rfl⟩ | ⟨x, -, rfl⟩
  · exact ⟨(hF.im_pos (fun t ht => (h.mem_strip t ht).1) hz).le,
      (hF.im_lt zero_le_one (fun t ht => (h.mem_strip t ht).2) hz).le⟩
  · exact h.mem_strip t ht
  · simp

/-- The closed disc under a lift lies in the strip. -/
lemma im_mem_disc' (h : IsArcLift π T i L) (hF : IsChordDisc L F) {z : ℂ}
    (hz : z ∈ F '' closedBall 0 1) : z.im ∈ Ico (0 : ℝ) 2 :=
  ⟨(h.im_mem_disc hF hz).1, (h.im_mem_disc hF hz).2.trans_lt one_lt_two⟩

/-- **The disc under a lift maps injectively into the collar.** -/
theorem injOn_collarStrip (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hF : IsChordDisc L F) :
    InjOn (collarStrip π) (F '' closedBall 0 1) := fun z hz w hw e => by
  obtain ⟨n, rfl⟩ := (hπ.collarStrip_eq_iff (h.im_mem_disc' hF hz) (h.im_mem_disc' hF hw)).1 e
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine absurd hw (hF.disjoint_translate h.im_zero h.lt.le h.continuousOn
    (Int.cast_ne_zero.2 hn) ?_ z hz)
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im = 0 → t = 0 ∨ t = 1 := fun t ht ht0 => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h' | h' | h'
    exacts [.inl h', .inr h', absurd ht0 (h.im_pos t h').ne']
  have hspan := h.span_lt_one hπ
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hfar : ∀ x y : ℝ, x ∈ Icc (L 0).re (L 1).re → y ∈ Icc (L 0).re (L 1).re →
      x + n ≠ y := fun x y hx hy exy => by
    have : |(n : ℝ)| ≤ (L 1).re - (L 0).re := by
      rw [show (n : ℝ) = y - x by linarith, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im = 0 → (L t).re ∈ Icc (L 0).re (L 1).re :=
    fun t ht ht0 => by
      rcases hend t ht ht0 with rfl | rfl
      exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  rintro _ (⟨s, hs, rfl⟩ | ⟨x, hx, rfl⟩) (⟨t, ht, et⟩ | ⟨y, hy, ey⟩)
  · exact h.add_int_ne hπ hn hs ht et.symm
  · exact hfar _ _ (hre s hs (by simpa using (congrArg Complex.im ey).symm)) hy
      (by simpa using (congrArg Complex.re ey).symm)
  · exact hfar _ _ hx (hre t ht (by simpa using congrArg Complex.im et))
      (by simpa using (congrArg Complex.re et).symm)
  · exact hfar _ _ hx hy (by simpa using (congrArg Complex.re ey).symm)

/-- The image of the disc under a lift is compact. -/
lemma isCompact_image_disc (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hF : IsChordDisc L F) : IsCompact (collarStrip π '' (F '' closedBall 0 1)) :=
  ((isCompact_closedBall _ _).image_of_continuousOn hF.continuousOn).image_of_continuousOn
    (hπ.continuousOn_collarStrip.mono fun _ hz => h.im_mem_disc' hF hz)

/-- The disc without the arc maps onto an open set of the surface. -/
lemma isOpen_image_open (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hF : IsChordDisc L F) :
    IsOpen (collarStrip π ''
      (F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re)) := by
  obtain ⟨U, hU, hUeq⟩ := hF.exists_isOpen_inter_eq h.continuousOn
    (fun t ht => (h.mem_strip t ht).1) h.im_pos
  convert hπ.isOpen_collarStrip_image hU using 2
  refine Subset.antisymm (fun z hz => ?_) fun z hz => hUeq.subset ⟨hz.1, hz.2.1⟩
  refine ⟨(hUeq.superset hz).1, h.im_mem_disc' hF (hF.mem_image_closedBall_iff.2 ?_)⟩
  exact hz.imp_right fun hz => .inr (image_mono Ioo_subset_Icc_self hz)

/-- A point of the disc off the arc is inside or on the open segment. -/
lemma mem_open_of_notMem (h : IsArcLift π T i L) (hF : IsChordDisc L F) {z : ℂ}
    (hz : z ∈ F '' closedBall 0 1) (hne : z ∉ L '' Icc 0 1) :
    z ∈ F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re := by
  rcases hF.mem_image_closedBall_iff.1 hz with hz | hz | ⟨x, hx, rfl⟩
  · exact .inl hz
  · exact absurd hz hne
  · refine .inr ⟨x, ⟨hx.1.lt_of_ne fun e => hne ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩,
      hx.2.lt_of_ne fun e => hne ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩⟩, rfl⟩
    exacts [Complex.ext (by simp [e]) (by simp [h.im_zero]),
      Complex.ext (by simp [e]) (by simp [h.im_one])]

/-- A curve that avoids the arc and has a point in the image of the disc stays in the image of the
disc without the arc. -/
theorem mem_of_mem_disc (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hF : IsChordDisc L F) {g : ℝ → S.carrier} {J : Set ℝ} (hJ : IsPreconnected J)
    (hg : ContinuousOn g J) (hav : ∀ t ∈ J, g t ∉ T.arcShadow i '' Icc 0 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (h₀ : g t₀ ∈ collarStrip π '' (F '' closedBall 0 1)) :
    ∀ t ∈ J, g t ∈ collarStrip π ''
      (F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re) := by
  have key : ∀ t ∈ J, g t ∈ collarStrip π '' (F '' closedBall 0 1) → g t ∈ collarStrip π ''
      (F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re) := by
    rintro t ht ⟨z, hz, e⟩
    refine ⟨z, h.mem_open_of_notMem hF hz ?_, e⟩
    rintro ⟨s, hs, rfl⟩
    exact hav t ht (h.image.subset ⟨s, hs, e⟩)
  have hsub : collarStrip π '' (F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re) ⊆
      collarStrip π '' (F '' closedBall 0 1) := image_mono fun z hz =>
    hF.mem_image_closedBall_iff.2
      (hz.imp_right fun hz => .inr (image_mono Ioo_subset_Icc_self hz))
  intro t ht
  refine (hJ.image g hg).subset_left_of_subset_union (h.isOpen_image_open hπ hF)
    (h.isCompact_image_disc hπ hF).isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 hsub) ?_
    ⟨g t₀, mem_image_of_mem _ ht₀, key t₀ ht₀ h₀⟩ (mem_image_of_mem _ ht)
  rintro _ ⟨s, hs, rfl⟩
  by_cases hc : g s ∈ collarStrip π '' (F '' closedBall 0 1)
  exacts [.inl (key s hs hc), .inr hc]

end IsArcLift

end Skein.MarkedBridge
