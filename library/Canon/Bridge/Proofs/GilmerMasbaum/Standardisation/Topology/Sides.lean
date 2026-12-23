/-
The sides of the loops of a planar spine that fills the plane less its points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Tree

/-!
# The sides of the loops

The side of a loop is the component, off its outer curve, of the middle of the square of its
vertex.  In a spine that fills the plane less its points the rest of the graph is on the other
side, so the sides of different loops are disjoint; a bounded side holds exactly one point, inside
the inner curve, and an unbounded one holds none.  Hence the spine is unnested once the point of
each loop is on its side.

## Main results

* `Standardisation.PlanarSpine.stem_notMem_sideRegion`: the outer curve separates the middle of
  the square from the window of the stick.
* `Standardisation.PlanarSpine.Fills.disjoint_sideRegion`.
* `Standardisation.PlanarSpine.Fills.isUnnested`.
-/

noncomputable section

open Set Filter Complex ContinuousLog
open scoped Topology Real

namespace Standardisation

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The component, off the outer curve of a loop, of the middle of the square of its vertex. -/
def sideRegion (i : Fin g) : Set ℂ :=
  connectedComponentIn (S.outerCurve i)ᶜ (S.chart (S.leaf i) 0)

/-- The outer curve of a loop is compact. -/
theorem isCompact_outerCurve (i : Fin g) : IsCompact (S.outerCurve i) := by
  obtain ⟨c, hc, hr⟩ := S.exists_isLoop_outerCurve i
  exact hr ▸ hc.periodic.compact_of_continuous one_ne_zero hc.contDiff.continuous

/-- The inner curve of a loop is compact. -/
theorem isCompact_innerCurve (i : Fin g) : IsCompact (S.innerCurve i) := by
  obtain ⟨c, hc, hr⟩ := S.exists_isLoop_innerCurve i
  exact hr ▸ hc.periodic.compact_of_continuous one_ne_zero hc.contDiff.continuous

/-- The band and the square of a loop make a compact set. -/
theorem isCompact_loopPiece (i : Fin g) : IsCompact (S.loopPiece i) :=
  (isCompact_bandRect.image_of_continuousOn (S.continuousOn_band _)).union
    (isCompact_stdSquare.image (S.chart _).continuous)

/-- The squares and bands that do not belong to a loop make a compact set. -/
theorem isCompact_otherPieces (i : Fin g) : IsCompact (S.otherPieces i) :=
  (isCompact_iUnion fun v : {v // v ≠ S.leaf i} =>
      isCompact_stdSquare.image (S.chart v.1).continuous).union
    (isCompact_iUnion fun e : {e // e ≠ S.loop i} =>
      isCompact_bandRect.image_of_continuousOn (S.continuousOn_band e.1))

/-- A curve along a loop is in its band and square. -/
theorem curves_subset_loopPiece (i : Fin g) :
    S.outerCurve i ⊆ S.loopPiece i ∧ S.innerCurve i ⊆ S.loopPiece i := by
  have h : S.petal i ⊆ S.loopPiece i :=
    union_subset_union (image_mono bandMiddle_subset) (image_mono fun _ hz => hz.1)
  exact ⟨(S.curves_subset_petal i).1.trans h, (S.curves_subset_petal i).2.trans h⟩

/-- The window of the stick at the vertex of a loop is in the square. -/
theorem stem_mem_stdSquare : (⟨0, -1⟩ : ℂ) ∈ stdSquare := by
  rw [stdSquare, mem_reProdIm]
  norm_num

/-- The middle of the square of a loop is off the outer curve. -/
theorem centre_notMem_outerCurve (i : Fin g) : S.chart (S.leaf i) 0 ∉ S.outerCurve i := by
  rw [S.chart_mem_outerCurve i (by rw [stdSquare, mem_reProdIm]; norm_num)]
  simp [outerGauge, uGauge_zero]

/-- The side is connected and contains the middle of the square. -/
theorem centre_mem_sideRegion (i : Fin g) : S.chart (S.leaf i) 0 ∈ S.sideRegion i :=
  mem_connectedComponentIn (S.centre_notMem_outerCurve i)

/-- Near the middle of the bottom of the outer level the gauge only sees the height. -/
theorem outerGauge_nearBottom {z : ℂ} (hx : |z.re| ≤ 1 / 100) (hy : z.im ≤ -(79 / 100)) :
    outerGauge z = -z.im / (4 / 5) :=
  outerGauge_stick (by linarith) (by linarith)

/-- **The outer curve separates the middle of the square from the window of the stick.** -/
theorem stem_notMem_sideRegion (i : Fin g) : S.chart (S.leaf i) ⟨0, -1⟩ ∉ S.sideRegion i := by
  intro hstem
  obtain ⟨c, hc, hr⟩ := S.exists_isLoop_outerCurve i
  set J := S.outerCurve i
  set χ := S.chart (S.leaf i)
  obtain ⟨B, hB⟩ : ∃ B : Set ℂ, B = Ioo (-(1 / 100) : ℝ) (1 / 100) ×ℂ
      Ioo (-(81 / 100) : ℝ) (-(79 / 100)) := ⟨_, rfl⟩
  have hBo : IsOpen B := hB ▸ isOpen_Ioo.reProdIm isOpen_Ioo
  have hq : (⟨0, -(4 / 5)⟩ : ℂ) ∈ B := by
    rw [hB, mem_reProdIm]
    norm_num
  have hBsq : B ⊆ stdSquare := by
    intro z hz
    rw [hB, mem_reProdIm] at hz
    rw [stdSquare, mem_reProdIm]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  -- the two halves of the small box are on the side
  have hlow : IsPreconnected (Ioo (-(1 / 100) : ℝ) (1 / 100) ×ℂ Ico (-1 : ℝ) (-(4 / 5))) :=
    (((convex_Ioo _ _).linear_preimage reLm).inter
      ((convex_Ico _ _).linear_preimage imLm)).isPreconnected
  have hlowJ : χ '' (Ioo (-(1 / 100) : ℝ) (1 / 100) ×ℂ Ico (-1 : ℝ) (-(4 / 5))) ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [mem_reProdIm] at hz
    have hsq : z ∈ stdSquare := by
      rw [stdSquare, mem_reProdIm]
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.1, by linarith [hz.2.2]⟩
    rw [S.chart_mem_outerCurve i hsq, outerGauge_nearBottom
      (abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩) (by linarith [hz.2.2]),
      div_eq_one_iff_eq (by norm_num)] at hmem
    linarith [hz.2.2]
  have hhighJ : χ '' {z : ℂ | z.im ≤ 1 ∧ outerGauge z < 1} ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [S.chart_mem_outerCurve i (mem_stdSquare_of_outerGauge hz.2.le hz.1)] at hmem
    exact hz.2.ne hmem
  have hhalf : ∀ z ∈ B, χ z ∉ J → χ z ∈ S.sideRegion i := by
    intro z hz hzJ
    rw [S.chart_mem_outerCurve i (hBsq hz)] at hzJ
    rw [hB, mem_reProdIm] at hz
    have hg := outerGauge_nearBottom (abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩) hz.2.2.le
    rcases lt_trichotomy z.im (-(4 / 5)) with h | h | h
    · rw [sideRegion, connectedComponentIn_eq hstem]
      refine (hlow.image _ χ.continuous.continuousOn).subset_connectedComponentIn
        ⟨_, ?_, rfl⟩ hlowJ ⟨z, mem_reProdIm.2 ⟨hz.1, by linarith [hz.2.1], h⟩, rfl⟩
      rw [mem_reProdIm]
      norm_num
    · rw [hg, h] at hzJ
      norm_num at hzJ
    · refine (isPreconnected_outerRegion.image _ χ.continuous.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨by simp, by simp [outerGauge, uGauge_zero]⟩, rfl⟩ hhighJ
        ⟨z, ⟨by linarith [hz.2.2], ?_⟩, rfl⟩
      rw [hg, div_lt_one (by norm_num)]
      linarith
  -- both sides of the loop come near the middle of the bottom
  have hU : χ '' B ∈ 𝓝 (χ ⟨0, -(4 / 5)⟩) :=
    (χ.toHomeomorph.isOpenMap _ hBo).mem_nhds ⟨_, hq, rfl⟩
  have hqJ : χ ⟨0, -(4 / 5)⟩ ∈ range c := by
    rw [hr, S.chart_mem_outerCurve i (hBsq hq), outerGauge_nearBottom (by norm_num) (by norm_num)]
    norm_num
  have hin : χ ⟨0, -(4 / 5)⟩ ∈ closure (Jordan.inside (range c)) := by
    rw [closure_inside_range hc]
    exact Or.inr hqJ
  obtain ⟨_, ⟨z, hz, rfl⟩, hzi⟩ := mem_closure_iff_nhds.1 hin _ hU
  obtain ⟨_, ⟨z', hz', rfl⟩, hzo⟩ :=
    mem_closure_iff_nhds.1 (range_subset_closure_outside hc hqJ) _ hU
  rw [hr] at hzi hzo
  have h1 := hhalf z hz hzi.1
  have h2 := hhalf z' hz' hzo.1
  rw [sideRegion, connectedComponentIn_eq h1] at h2
  exact disjoint_left.1 (Jordan.disjoint_inside_outside J)
    (Jordan.connectedComponentIn_subset_inside hzi h2) hzo

/-- The side with the middle inside is the inside. -/
theorem sideRegion_eq_inside {i : Fin g}
    (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    S.sideRegion i = Jordan.inside (S.outerCurve i) := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  refine Subset.antisymm (Jordan.connectedComponentIn_subset_inside hc)
    ((hr ▸ isConnected_inside hl).isPreconnected.subset_connectedComponentIn hc fun z hz => hz.1)

/-- Where the band of a loop and a piece of another part meet is the window of a stick. -/
theorem exists_stick_of_mem {i : Fin g} {x : ℂ} (hx : x ∈ S.loopPiece i)
    (hx' : x ∈ S.otherPieces i) :
    ∃ e b, e ≠ S.loop i ∧ S.ends e b = S.leaf i ∧ x ∈ S.band e '' endSegment b 2 := by
  rcases hx' with hx' | hx'
  · obtain ⟨⟨v, hv⟩, hxv⟩ := mem_iUnion.1 hx'
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · obtain ⟨b, hb, -⟩ := S.exists_end_of_mem_square hz hxv
      exact absurd (hb.symm.trans (by cases b <;> simp [leaf, S.ends_loop i])) hv
    · exact absurd hx (disjoint_left.1 (S.disjoint_square v _ hv) hxv)
  · obtain ⟨⟨e, he⟩, z, hz, rfl⟩ := mem_iUnion.1 hx'
    rcases hx with hx | hx
    · exact absurd hx (disjoint_left.1 (S.disjoint_band e _ he) ⟨z, hz, rfl⟩)
    · obtain ⟨b, hb, hzb⟩ := S.exists_end_of_mem_square hz hx
      exact ⟨e, b, he, hb, z, hzb, rfl⟩

/-- The other pieces are off the outer curve. -/
theorem otherPieces_subset (i : Fin g) : S.otherPieces i ⊆ (S.outerCurve i)ᶜ := by
  intro x hx hmem
  obtain ⟨e, b, he, hb, z, hz, rfl⟩ :=
    S.exists_stick_of_mem ((S.curves_subset_loopPiece i).1 hmem) hx
  have hsq := arm_endSegment_mem (S.slot e b) b hz
  rw [S.band_end e b hz, hb, S.chart_mem_outerCurve i hsq] at hmem
  have h1 := (outerGauge_le_one_bounds hmem.le).2
  rw [S.slot_eq_zero_of_ends_leaf hb he] at h1
  have hre : z.re = endRe b := hz.1
  cases b <;> simp [arm, endRe, slotSign, hre] at h1 <;> norm_num at h1

/-- A function without zeros has a logarithm on the band and square of a loop when it has one on
a curve along the loop. -/
theorem hasLogOn_loopPiece (i : Fin g) {f : ℂ → ℂ} (hf : ContinuousOn f (S.loopPiece i))
    (h0 : ∀ z ∈ S.loopPiece i, f z ≠ 0) {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) {L : Set ℂ}
    (hL : IsPreconnected L) (hLs : L ⊆ stdSquare)
    (hmeet : ∀ w : ℂ, w.im = 1 → |w.re| = 1 / 2 + S.side i * s / 15 → w ∈ L)
    (hlog : HasLogOn f (S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ {s}) ∪ S.chart (S.leaf i) '' L)) :
    HasLogOn f (S.loopPiece i) := by
  have hline : Icc (0 : ℝ) 1 ×ℂ {s} ⊆ bandRect := fun z hz =>
    mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, by
      rw [show z.im = s from (mem_reProdIm.1 hz).2]; exact hs⟩
  have hp : ∀ b, (⟨endRe b, s⟩ : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ {s} := fun b =>
    mem_reProdIm.2 ⟨endRe_mem b, rfl⟩
  have hx : ∀ b, S.band (S.loop i) ⟨endRe b, s⟩ ∈
      S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ {s}) ∩ S.chart (S.leaf i) '' L ∩
        S.band (S.loop i) '' endSegment b 2 := fun b => by
    obtain ⟨w, -, he, h1, h2⟩ := S.loop_window i (hline (hp b)) (b := b) rfl
    exact ⟨⟨⟨_, hp b, rfl⟩, w, hmeet w h1 h2, he.symm⟩, _, ⟨rfl, hs⟩, rfl⟩
  have hE : ∀ b, IsPreconnected (S.band (S.loop i) '' endSegment b 2) := fun b =>
    (isPreconnected_endSegment b 2).image _
      ((S.continuousOn_band _).mono (endSegment_subset b le_rfl))
  have hI := S.loop_inter_square i
  exact hasLogOn_union_of_link
    (isCompact_bandRect.image_of_continuousOn (S.continuousOn_band _)).isClosed
    (isCompact_stdSquare.image (S.chart _).continuous).isClosed
    (hasLogOn_image_convex isCompact_bandRect convex_bandRect (S.continuousOn_band _)
      (S.injOn_band _) (hf.mono subset_union_left) fun z hz => h0 z (Or.inl hz))
    (hasLogOn_image_convex isCompact_stdSquare convex_stdSquare
      (S.chart _).continuous.continuousOn (S.chart _).injective.injOn
      (hf.mono subset_union_right) fun z hz => h0 z (Or.inr hz))
    (((((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_singleton s).linear_preimage imLm)).isPreconnected).image _
        ((S.continuousOn_band _).mono hline))
    (hL.image _ (S.chart _).continuous.continuousOn) (image_mono hline) (image_mono hLs) hlog
    (hE false) (hE true) (hI ▸ subset_union_left) (hI ▸ subset_union_right) hI.subset
    (hx false) (hx true)

/-- A logarithm on the outer curve gives one on the band and square of the loop. -/
theorem hasLogOn_loopPiece_of_outerCurve (i : Fin g) {f : ℂ → ℂ}
    (hf : ContinuousOn f (S.loopPiece i)) (h0 : ∀ z ∈ S.loopPiece i, f z ≠ 0)
    (hlog : HasLogOn f (S.outerCurve i)) : HasLogOn f (S.loopPiece i) := by
  refine S.hasLogOn_loopPiece i hf h0 (s := S.side i)
    (by rcases S.side_cases i with h | h <;> rw [h] <;> norm_num) ?_ ?_ ?_ hlog
  · simpa [outerArc, outerGauge] using
      isPreconnected_level (w := 13 / 20) (r := 4 / 5) (y₀ := 0) (by norm_num) (by norm_num)
        (by norm_num)
  · exact fun w hw => mem_stdSquare_of_outerGauge hw.2.le hw.1
  · intro w h1 h2
    refine ⟨h1.le, ?_⟩
    rw [(S.gauge_window i h1 h2).1]
    rcases S.side_cases i with h | h <;> rw [h] <;> norm_num

/-- A logarithm on the inner curve gives one on the band and square of the loop. -/
theorem hasLogOn_loopPiece_of_innerCurve (i : Fin g) {f : ℂ → ℂ}
    (hf : ContinuousOn f (S.loopPiece i)) (h0 : ∀ z ∈ S.loopPiece i, f z ≠ 0)
    (hlog : HasLogOn f (S.innerCurve i)) : HasLogOn f (S.loopPiece i) := by
  refine S.hasLogOn_loopPiece i hf h0 (s := -S.side i)
    (by rcases S.side_cases i with h | h <;> rw [h] <;> norm_num) ?_ ?_ ?_ hlog
  · exact isPreconnected_level (w := 7 / 20) (r := 1 / 4) (y₀ := 4 / 5) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fun w hw => mem_stdSquare_of_outerGauge
      (outerGauge_lt_one_of_innerGauge_le_one hw.2.le).le hw.1
  · intro w h1 h2
    refine ⟨h1.le, ?_⟩
    rw [(S.gauge_window i h1 h2).2]
    rcases S.side_cases i with h | h <;> rw [h] <;> norm_num

namespace Fills

variable {S} (h : S.Fills)
include h

/-- The band and square of a loop avoid the points. -/
theorem loopPiece_subset (i : Fin g) : S.loopPiece i ⊆ (range S.puncture)ᶜ :=
  union_subset (h.band_subset _) (h.square_subset _)

/-- The other pieces are in the component of the window of the stick. -/
theorem otherPieces_subset_stem (i : Fin g) : S.otherPieces i ⊆
    connectedComponentIn (S.outerCurve i)ᶜ (S.chart (S.leaf i) ⟨0, -1⟩) := by
  set K := connectedComponentIn (S.outerCurve i)ᶜ (S.chart (S.leaf i) ⟨0, -1⟩)
  have hstem : S.chart (S.leaf i) ⟨0, -1⟩ ∈ K := by
    refine mem_connectedComponentIn fun hmem => ?_
    rw [S.chart_mem_outerCurve i stem_mem_stdSquare] at hmem
    have := (outerGauge_le_one_bounds hmem.le).2
    norm_num at this
  have hgrow : ∀ T : Set ℂ, IsPreconnected T → T ⊆ S.otherPieces i → ∀ x ∈ T, x ∈ K → T ⊆ K :=
    fun T hT hTo x hxT hxK => by
      rw [show K = _ from connectedComponentIn_eq hxK]
      exact hT.subset_connectedComponentIn hxT (hTo.trans (S.otherPieces_subset i))
  have hband : ∀ e b, e ≠ S.loop i →
      (S.ends e b = S.leaf i ∨ S.chart (S.ends e b) '' stdSquare ⊆ K) →
      S.band e '' bandRect ⊆ K := by
    intro e b he hv
    have hp : (⟨endRe b, 0⟩ : ℂ) ∈ endSegment b 2 := ⟨rfl, by norm_num⟩
    refine hgrow _ (convex_bandRect.isPreconnected.image _ (S.continuousOn_band e))
      (fun x hx => Or.inr (mem_iUnion.2 ⟨⟨e, he⟩, hx⟩)) _
      ⟨_, endSegment_subset b le_rfl hp, rfl⟩ ?_
    rw [S.band_end e b hp]
    rcases hv with hv | hv
    · rw [hv, S.slot_eq_zero_of_ends_leaf hv he]
      have he0 : arm 0 b ⟨endRe b, 0⟩ = ⟨0, -1⟩ := by
        apply Complex.ext <;> cases b <;> simp [arm, slotX, slotSign, endRe]
      rwa [he0]
    · exact hv ⟨_, arm_endSegment_mem _ _ hp, rfl⟩
  have hsq : ∀ v, v ≠ S.leaf i → S.chart v '' stdSquare ⊆ K := by
    suffices key : ∀ v, v = S.leaf i ∨ S.chart v '' stdSquare ⊆ K from
      fun v hv => (key v).resolve_left hv
    intro v
    induction h.connected (S.leaf i) v with
    | refl => exact Or.inl rfl
    | @tail a c _ hstep ih =>
      obtain ⟨e, he, hab⟩ := hstep
      have he' : e ≠ S.loop i := fun hh => he ⟨i, hh.symm⟩
      obtain ⟨b, rfl, rfl⟩ : ∃ b, S.ends e b = a ∧ S.ends e (!b) = c := by
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨false, h1, h2⟩, ⟨true, h2, h1⟩]
      refine or_iff_not_imp_left.2 fun hc => ?_
      have hp : (⟨endRe (!b), 0⟩ : ℂ) ∈ endSegment (!b) 2 := ⟨rfl, by norm_num⟩
      refine hgrow _ ((convex_stdSquare.isPreconnected).image _
        (S.chart _).continuous.continuousOn)
        (fun x hx => Or.inl (mem_iUnion.2 ⟨⟨_, hc⟩, hx⟩)) _
        ⟨_, arm_endSegment_mem _ _ hp, (S.band_end e (!b) hp).symm⟩
        (hband e b he' ih ⟨_, endSegment_subset _ le_rfl hp, rfl⟩)
  rintro x (hx | hx)
  · obtain ⟨⟨v, hv⟩, hxv⟩ := mem_iUnion.1 hx
    exact hsq v hv hxv
  · obtain ⟨⟨e, he⟩, hxe⟩ := mem_iUnion.1 hx
    refine hband e false he ?_ hxe
    exact or_iff_not_imp_left.2 fun hv => hsq _ hv

/-- The other pieces are off the side of a loop. -/
theorem disjoint_otherPieces (i : Fin g) : Disjoint (S.otherPieces i) (S.sideRegion i) := by
  refine disjoint_left.2 fun x hx hxs => S.stem_notMem_sideRegion i ?_
  rw [sideRegion, connectedComponentIn_eq hxs,
    ← connectedComponentIn_eq (h.otherPieces_subset_stem i hx)]
  refine mem_connectedComponentIn fun hmem => ?_
  rw [S.chart_mem_outerCurve i stem_mem_stdSquare] at hmem
  have := (outerGauge_le_one_bounds hmem.le).2
  norm_num at this

/-- **The sides of different loops are disjoint.** -/
theorem disjoint_sideRegion {i j : Fin g} (hij : i ≠ j) :
    Disjoint (S.sideRegion i) (S.sideRegion j) := by
  have hsub : ∀ a b : Fin g, a ≠ b → S.loopPiece b ⊆ S.otherPieces a := fun a b hab => by
    rintro x (hx | hx)
    · exact Or.inr (mem_iUnion.2 ⟨⟨_, fun hh => hab (S.loop_injective hh).symm⟩, hx⟩)
    · exact Or.inl (mem_iUnion.2 ⟨⟨_, fun hh => hab (S.leaf_injective hh).symm⟩, hx⟩)
  refine disjoint_left.2 fun x hxi hxj => ?_
  have hoff : S.sideRegion i ⊆ (S.outerCurve j)ᶜ := fun y hy hy' =>
    disjoint_left.1 (h.disjoint_otherPieces i)
      (hsub i j hij ((S.curves_subset_loopPiece j).1 hy')) hy
  have hinto : S.sideRegion i ⊆ S.sideRegion j := by
    rw [show S.sideRegion j = _ from connectedComponentIn_eq hxj]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxi hoff
  refine disjoint_left.1 (h.disjoint_otherPieces j)
    (hsub j i hij.symm (Or.inr ⟨0, ?_, rfl⟩)) (hinto (S.centre_mem_sideRegion i))
  rw [stdSquare, mem_reProdIm]
  norm_num

/-- **Logarithms on the pieces give logarithms off the points.** -/
theorem hasLogOn_of_pieces (i : Fin g) {f : ℂ → ℂ} (hf : ContinuousOn f (range S.puncture)ᶜ)
    (h0 : ∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) (h1 : HasLogOn f (S.loopPiece i))
    (h2 : HasLogOn f (S.otherPieces i)) : HasLogOn f (range S.puncture)ᶜ := by
  refine h.log f hf h0 ((HasLogOn.union (S.isCompact_loopPiece i).isClosed
    (S.isCompact_otherPieces i).isClosed ?_ h1 h2).mono ?_)
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    obtain ⟨e, b, he, hb, hxe⟩ := S.exists_stick_of_mem hx.1 hx.2
    obtain ⟨e', b', he', hb', hye⟩ := S.exists_stick_of_mem hy.1 hy.2
    obtain ⟨rfl, rfl⟩ := S.stick_unique he he' hb hb'
    refine ⟨S.band e '' endSegment b 2, ?_, hxe, hye, (isPreconnected_endSegment b 2).image _
      ((S.continuousOn_band _).mono (endSegment_subset b le_rfl))⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Or.inr ?_, Or.inr (mem_iUnion.2 ⟨⟨e, he⟩, z, endSegment_subset b le_rfl hz, rfl⟩)⟩
    rw [S.band_end e b hz, hb]
    exact ⟨_, arm_endSegment_mem _ _ hz, rfl⟩
  · refine S.core_subset.trans ?_
    rintro x (hx | hx) <;> obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    · rcases eq_or_ne a (S.leaf i) with rfl | hne
      exacts [Or.inl (Or.inr ha), Or.inr (Or.inl (mem_iUnion.2 ⟨⟨a, hne⟩, ha⟩))]
    · rcases eq_or_ne a (S.loop i) with rfl | hne
      exacts [Or.inl (Or.inl ha), Or.inr (Or.inr (mem_iUnion.2 ⟨⟨a, hne⟩, ha⟩))]

/-- A loop is not shrunk: some function without zeros turns once along it. -/
theorem exists_no_log (i : Fin g) :
    ∃ f : ℂ → ℂ, ContinuousOn f (range S.puncture)ᶜ ∧ (∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) ∧
      ¬ HasLogOn f (S.loopPiece i) := by
  obtain ⟨f, φ, hfc, hf0, hφc, hφ0, hφ1, hf1, hfb⟩ := h.squash (S.loop i)
  refine ⟨f, hfc, hf0, ?_⟩
  rintro ⟨Ψ, hΨc, hΨ⟩
  have hφ : ∀ b, φ (endRe b) = endRe b := fun b => by
    cases b
    exacts [hφ0, hφ1]
  have hends : ∀ b, S.ends (S.loop i) b = S.leaf i := fun b => by
    cases b <;> simp [leaf, S.ends_loop i]
  have hVP : S.vertexCore (S.leaf i) ⊆ S.loopPiece i :=
    (S.vertexCore_subset _).trans subset_union_right
  have hone : ∀ w ∈ S.vertexCore (S.leaf i), f w = 1 := fun w hw => by
    by_cases hm : w ∈ S.band (S.loop i) '' bandCore
    · obtain ⟨z, hz, rfl⟩ := hm
      obtain ⟨b, -, hb⟩ := S.exists_end_of_mem_vertexCore hz hw
      rw [hfb z hz, show z.re = endRe b from hb.1, hφ b]
      cases b <;> simp [endRe, exp_two_pi_mul_I]
    · exact hf1 w (S.vertexCore_subset_core _ hw) hm
  have hmaps : MapsTo (S.band (S.loop i)) bandCore (S.loopPiece i) := fun z hz =>
    Or.inl ⟨z, bandCore_subset hz, rfl⟩
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (ψ := fun _ => 0) (S.isPreconnected_vertexCore (S.leaf i))
    (hΨc.mono hVP) continuousOn_const (fun w hw => by simp [← hΨ w (hVP hw), hone w hw])
    (show S.chart (S.leaf i) 0 ∈ S.vertexCore (S.leaf i) from
      ⟨0, Or.inl (by rw [stateRect, mem_reProdIm]; norm_num), rfl⟩)
  have hend : ∀ b, (⟨endRe b, 0⟩ : ℂ) ∈ bandCore := fun b => ⟨endRe_mem b, by norm_num⟩
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq
    (((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage imLm)).isPreconnected
    (hΨc.comp ((S.continuousOn_band _).mono bandCore_subset) hmaps)
    (ψ := fun z => 2 * π * φ z.re * I) (Continuous.continuousOn (by fun_prop))
    (fun z hz => by rw [Function.comp_apply, ← hΨ _ (hmaps hz), hfb z hz]) (hend false)
  have key : ∀ b, ((m : ℤ) : ℂ) * (2 * π * I) = ((endRe b : ℂ) + k) * (2 * π * I) := fun b => by
    have h1 := hk _ (hend b)
    rw [Function.comp_apply, hm _ (hends b ▸ S.band_mem_vertexCore (S.loop i) b
      ⟨rfl, by norm_num⟩)] at h1
    simp only [hφ b, zero_add] at h1
    rw [h1]
    ring
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have := (key false).symm.trans (key true)
  have h2 := mul_right_cancel₀ h2pi this
  simp [endRe] at h2

/-- **A bounded side holds a point.** -/
theorem exists_mem_sideRegion {i : Fin g} (hb : Bornology.IsBounded (S.sideRegion i)) :
    ∃ a, S.puncture a ∈ S.sideRegion i := by
  by_contra hno
  rw [not_exists] at hno
  have hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i) :=
    ⟨S.centre_notMem_outerCurve i, hb⟩
  rw [S.sideRegion_eq_inside hc] at hno
  obtain ⟨f, hfc, hf0, hno'⟩ := h.exists_no_log i
  obtain ⟨n, hn⟩ := h.exists_zpow_hasLogOn hfc hf0
  have hsub := h.loopPiece_subset i
  have hJ := (S.curves_subset_loopPiece i).1
  have hprod : HasLogOn (fun z => ∏ a, (z - S.puncture a) ^ n a) (S.outerCurve i) := by
    refine hasLogOn_prod _ fun a _ => (hasLogOn_sub_of_not_isBounded (S.isCompact_outerCurve i)
      ?_).zpow _
    exact ((Jordan.mem_inside_or_mem_outside
      fun hm => hsub (hJ hm) ⟨a, rfl⟩).resolve_left (hno a)).2
  refine hno' (S.hasLogOn_loopPiece_of_outerCurve i (hfc.mono hsub) (fun z hz => hf0 z (hsub hz))
    (((hn.mono (hJ.trans hsub)).div hprod).congr fun z hz => ?_))
  rw [mul_div_assoc, div_self (prod_zpow_ne_zero n (hsub (hJ hz))), mul_one]

omit h in
/-- The component, off the other pieces, of a point of a side contains the side. -/
theorem sideRegion_subset_component (h : S.Fills) {i : Fin g} {x : ℂ} (hx : x ∈ S.sideRegion i) :
    S.sideRegion i ⊆ connectedComponentIn (S.otherPieces i)ᶜ x :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn hx fun _ hy hy' =>
    disjoint_left.1 (h.disjoint_otherPieces i) hy' hy

/-- A product of powers with a logarithm on the outer curve and on the other pieces is trivial. -/
theorem exponent_eq_zero (i : Fin g) {n : Fin g → ℤ}
    (h1 : HasLogOn (fun z => ∏ a, (z - S.puncture a) ^ n a) (S.outerCurve i))
    (h2 : HasLogOn (fun z => ∏ a, (z - S.puncture a) ^ n a) (S.otherPieces i)) : n = 0 :=
  eq_zero_of_hasLogOn_prod h.injective (h.hasLogOn_of_pieces i (continuousOn_prod_zpow _ n)
    (fun _ hz => prod_zpow_ne_zero n hz)
    (S.hasLogOn_loopPiece_of_outerCurve i
      ((continuousOn_prod_zpow _ n).mono (h.loopPiece_subset i))
      (fun _ hz => prod_zpow_ne_zero n (h.loopPiece_subset i hz)) h1) h2)

/-- **An unbounded side holds no point.** -/
theorem isBounded_of_mem_sideRegion {i a : Fin g} (ha : S.puncture a ∈ S.sideRegion i) :
    Bornology.IsBounded (S.sideRegion i) := by
  classical
  by_contra hb
  set n : Fin g → ℤ := Pi.single a 1
  have heq : ∀ z, ∏ c, (z - S.puncture c) ^ n c = z - S.puncture a := fun z => by
    rw [Finset.prod_eq_single a (fun c _ hc => by simp [n, hc]) (by simp)]
    simp [n]
  have h1 : ¬ Bornology.IsBounded (connectedComponentIn (S.outerCurve i)ᶜ (S.puncture a)) := by
    rwa [← connectedComponentIn_eq ha]
  have h2 : ¬ Bornology.IsBounded (connectedComponentIn (S.otherPieces i)ᶜ (S.puncture a)) :=
    fun hb' => hb (hb'.subset (sideRegion_subset_component h ha))
  have := congrFun (h.exponent_eq_zero i (n := n)
    ((hasLogOn_sub_of_not_isBounded (S.isCompact_outerCurve i) h1).congr fun z _ => heq z)
    ((hasLogOn_sub_of_not_isBounded (S.isCompact_otherPieces i) h2).congr fun z _ => heq z)) a
  simp [n] at this

/-- **A side holds one point at most.** -/
theorem eq_of_mem_sideRegion {i a b : Fin g} (ha : S.puncture a ∈ S.sideRegion i)
    (hb : S.puncture b ∈ S.sideRegion i) : a = b := by
  classical
  by_contra hab
  set n : Fin g → ℤ := Pi.single a 1 + Pi.single b (-1)
  have heq : ∀ z, ∏ c, (z - S.puncture c) ^ n c = (z - S.puncture a) / (z - S.puncture b) := by
    intro z
    rw [Finset.prod_eq_mul a b hab (fun c _ hc => by simp [n, hc.1, hc.2]) (by simp) (by simp)]
    simp [n, hab, Ne.symm hab, div_eq_mul_inv]
  have h1 : S.puncture b ∈ connectedComponentIn (S.outerCurve i)ᶜ (S.puncture a) := by
    rwa [← connectedComponentIn_eq ha]
  have := congrFun (h.exponent_eq_zero i (n := n)
    ((Jordan.hasLogOn_div_of_mem_connectedComponentIn (S.isCompact_outerCurve i).isClosed h1).congr
      fun z _ => heq z)
    ((Jordan.hasLogOn_div_of_mem_connectedComponentIn (S.isCompact_otherPieces i).isClosed
      (sideRegion_subset_component h ha hb)).congr fun z _ => heq z)) a
  simp [n, hab] at this

/-- **The point of a side is inside the inner curve.** -/
theorem puncture_mem_inner {i a : Fin g} (ha : S.puncture a ∈ S.sideRegion i) :
    S.puncture a ∈ Jordan.inside (S.innerCurve i) := by
  have hsub := h.loopPiece_subset i
  have hJ := S.curves_subset_loopPiece i
  refine (Jordan.mem_inside_or_mem_outside fun hm => hsub (hJ.2 hm) ⟨a, rfl⟩).resolve_right
    fun ho => ?_
  have hlog : HasLogOn (fun z => z - S.puncture a) (S.outerCurve i) :=
    (S.hasLogOn_loopPiece_of_innerCurve i (continuousOn_id.sub continuousOn_const)
      (fun z hz h0 => hsub hz ⟨a, (sub_eq_zero.1 h0).symm⟩)
      (hasLogOn_sub_of_not_isBounded (S.isCompact_innerCurve i) ho.2)).mono hJ.1
  have := Jordan.eq_zero_of_hasLogOn_zpow_mul (S.isCompact_outerCurve i)
    (fun hm => hsub (hJ.1 hm) ⟨a, rfl⟩)
    (by rw [← connectedComponentIn_eq ha]; exact h.isBounded_of_mem_sideRegion ha)
    (h := fun _ => 1) continuousOn_const (fun _ _ => one_ne_zero) (d := 1)
    (hlog.congr fun z _ => by simp)
  exact one_ne_zero this

/-- **A spine with the point of each loop on its side is unnested.** -/
theorem isUnnested (hmem : ∀ i, S.puncture i ∈ S.sideRegion i) : S.IsUnnested := by
  have hc : ∀ i, S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i) := fun i =>
    ⟨S.centre_notMem_outerCurve i, h.isBounded_of_mem_sideRegion (hmem i)⟩
  refine ⟨hc, fun i => h.puncture_mem_inner (hmem i), fun i v hv => ?_, fun i e he => ?_,
    fun i j hj hji => ?_⟩
  · rw [← S.sideRegion_eq_inside (hc i)]
    exact (h.disjoint_otherPieces i).mono_left fun x hx =>
      Or.inl (mem_iUnion.2 ⟨⟨v, hv⟩, hx⟩)
  · rw [← S.sideRegion_eq_inside (hc i)]
    exact (h.disjoint_otherPieces i).mono_left fun x hx =>
      Or.inr (mem_iUnion.2 ⟨⟨e, he⟩, hx⟩)
  · rw [← S.sideRegion_eq_inside (hc i)] at hji
    exact disjoint_left.1 (h.disjoint_sideRegion hj.symm) hji (hmem j)

end Fills

end PlanarSpine

end Standardisation
