/-
The families of the nice model of a handleslide on a base.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPlane
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# The nice model on a base

In the pants of a base the circle after the slide is pushed out to the curve that leaves out the
outer caps of both holes and the translate of the kept circle to the curve inside it; in the
other bands the graphs of a sine stay.  The new family is isotopic to the slid one off the
avoided set and crosses the cores, and near the pants and in the bands both families have the
traces of the nice picture.

## Main results

* `FloerAnalysis.HS.SlideBase.niceFamily`: the family.
* `FloerAnalysis.HS.SlideBase.isSmoothCircleIsotopy_niceFamily`: the isotopy.
* `FloerAnalysis.HS.SlideBase.crosses_core_niceFamily`: the crossings.
* `FloerAnalysis.HS.SlideBase.chart_mem_niceFamily`, `band_mem_niceFamily`: the traces.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The margin of the picture on the pants. -/
def margin : ℝ := (8 * B.δ) ^ 2

/-- The margin is positive. -/
theorem margin_pos : 0 < B.margin := pow_pos (by linarith [B.δ_pos]) 2

/-- The thickened pants lie in the window. -/
theorem thickened_margin_subset_window : B.shape.thickened B.margin ⊆ B.window := by
  refine Subset.trans ?_ B.enlarge_subset
  obtain ⟨ht, h1, h2, h3, h4, h5⟩ := B.small
  rintro z ⟨z1, z2, z3⟩
  simp only [margin] at z1 z2 z3
  have e1 := PantsShape.roundForm_sub_add B.shape.outLeft B.shape.outRight (8 * B.δ) z
  have e2 := PantsShape.roundForm_sub_add (B.shape.oldLeft + 8 * B.δ)
    (B.shape.oldRight - 8 * B.δ) (8 * B.δ) z
  have e3 := PantsShape.roundForm_sub_add (B.shape.keptLeft + 8 * B.δ)
    (B.shape.keptRight - 8 * B.δ) (8 * B.δ) z
  rw [add_sub_cancel_right, sub_add_cancel] at e2 e3
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PantsShape.enlarge] <;>
    nlinarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
      B.shape.keptRight_lt]

/-- All small depths serve. -/
theorem eventually_isPictureSmall :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), B.shape.IsPictureSmall e B.margin :=
  B.shape.eventually_isPictureSmall B.margin_pos

variable {e : ℝ}

/-- A depth small for the margin is less than the unit. -/
theorem depth_lt_δ (he : B.shape.IsPictureSmall e B.margin) : e < B.δ := by
  obtain ⟨-, -, h2, -, h4, -⟩ := B.small
  have hm := he.margin
  simp only [margin] at hm
  have := B.δ_pos
  by_contra hlt
  push Not at hlt
  nlinarith [mul_le_mul hlt (show 16 * B.δ ≤ B.shape.keptRight - B.shape.oldLeft by
    linarith [B.shape.oldRight_lt, B.shape.kept_lt]) (by linarith) he.pos.le]

/-- The left end of the moving circle at the time `τ`. -/
def niceLeft (e τ : ℝ) (l : Fin D.d) : ℝ :=
  if l = B.kept then (1 - Real.smoothTransition τ) * (B.shape.keptLeft + B.δ / 8) +
    Real.smoothTransition τ * (B.shape.oldRight - e)
  else (1 - Real.smoothTransition τ) * (B.shape.oldLeft + B.δ / 8) +
    Real.smoothTransition τ * (B.shape.oldLeft + e)

/-- The right end of the moving circle at the time `τ`. -/
def niceRight (e τ : ℝ) (l : Fin D.d) : ℝ :=
  if l = B.kept then (1 - Real.smoothTransition τ) * (B.shape.keptRight + B.δ / 8) +
    Real.smoothTransition τ * (B.shape.keptRight - 2 * e)
  else (1 - Real.smoothTransition τ) * (B.shape.outRight - B.δ / 8) +
    Real.smoothTransition τ * (B.shape.keptRight - e)

/-- The family at the time `τ` between the slid one and that of the nice model. -/
def niceMoving (e τ : ℝ) (l : Fin D.d) : Circle → D.Surface :=
  if l = B.kept ∨ l = B.slid then B.chart ∘ roundCurve (B.niceLeft e τ l) (B.niceRight e τ l)
  else bandCurve B.band (1 / 8, 0) l

/-- The second family of the nice model on the base. -/
def niceFamily (e : ℝ) : Fin D.d → Circle → D.Surface :=
  B.niceMoving e 1

/-- The circle at the kept place is the inner curve. -/
theorem niceFamily_kept (e : ℝ) :
    B.niceFamily e B.kept = B.chart ∘ B.shape.niceInnerCurve e := by
  simp [niceFamily, niceMoving, niceLeft, niceRight, PantsShape.niceInnerCurve]

/-- The circle at the slid place is the outer curve. -/
theorem niceFamily_slid (e : ℝ) :
    B.niceFamily e B.slid = B.chart ∘ B.shape.niceOuterCurve e := by
  simp [niceFamily, niceMoving, niceLeft, niceRight, PantsShape.niceOuterCurve, B.kept_ne.symm]

/-- The other circles are graphs of a sine. -/
theorem niceFamily_of_ne (e : ℝ) {l : Fin D.d} (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) :
    B.niceFamily e l = bandCurve B.band (1 / 8, 0) l := by
  simp [niceFamily, niceMoving, h1, h2]

/-- The ends of a moving circle are in order and within `8 δ` of the pants. -/
theorem niceLeft_spec (he : B.shape.IsPictureSmall e B.margin) (τ : ℝ) (l : Fin D.d) :
    B.niceLeft e τ l < B.niceRight e τ l ∧ B.niceLeft e τ l ∈ B.shape.axis (8 * B.δ) ∧
      B.niceRight e τ l ∈ B.shape.axis (8 * B.δ) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have := he.pos; have := B.depth_lt_δ he
  have hs0 := Real.smoothTransition.nonneg τ
  have hs1 := Real.smoothTransition.le_one τ
  simp only [niceLeft, niceRight, PantsShape.axis]
  split_ifs
  · exact ⟨by nlinarith, Or.inl (Or.inr ⟨by nlinarith, by nlinarith⟩),
      Or.inr ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨by nlinarith, Or.inl (Or.inl ⟨by nlinarith, by nlinarith⟩),
      Or.inr ⟨by nlinarith, by nlinarith⟩⟩

/-- The moving circles on the pants lie in the window. -/
theorem range_nice_subset (he : B.shape.IsPictureSmall e B.margin) (τ : ℝ) (l : Fin D.d) :
    range (roundCurve (B.niceLeft e τ l) (B.niceRight e τ l)) ⊆ B.window :=
  B.range_roundCurve_subset_window (B.niceLeft_spec he τ l).1 (B.niceLeft_spec he τ l).2.1
    (B.niceLeft_spec he τ l).2.2

/-- The moving family consists of disjoint circles off the avoided set. -/
theorem niceMoving_spec (he : B.shape.IsPictureSmall e B.margin) (τ : ℝ) :
    (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.niceMoving e τ l) ∧
      Disjoint (range (B.niceMoving e τ l)) K) ∧
    Pairwise fun l m => Disjoint (range (B.niceMoving e τ l)) (range (B.niceMoving e τ m)) := by
  have hv : |((1 : ℝ) / 8, (0 : ℝ)).1| + |((1 : ℝ) / 8, (0 : ℝ)).2| < 1 := by norm_num
  have hsys := B.isBandFamily.isCircleSystem_waveGraph hv
  have hpin : ∀ l, (l = B.kept ∨ l = B.slid) →
      range (B.niceMoving e τ l) ⊆ B.chart '' B.window := fun l hl => by
    rw [niceMoving, if_pos hl, range_comp]
    exact image_mono (B.range_nice_subset he τ l)
  refine ⟨fun l => ?_, fun l m hlm => ?_⟩
  · by_cases hl : l = B.kept ∨ l = B.slid
    · refine ⟨?_, B.disjoint_avoid.mono_left (hpin l hl)⟩
      rw [niceMoving, if_pos hl]
      exact isSmoothEmbedding_comp_roundCurve B.isDisc (B.niceLeft_spec he τ l).1
        ((B.range_nice_subset he τ l).trans B.window_subset)
    · rw [niceMoving, if_neg hl]
      refine ⟨hsys.isSmoothEmbedding_circleDescent l, ?_⟩
      rw [B.isBandFamily.range_bandCurve, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hsys.notMem l θ
  · show Disjoint (range (B.niceMoving e τ l)) (range (B.niceMoving e τ m))
    have hmix : ∀ l m, (l = B.kept ∨ l = B.slid) → ¬(m = B.kept ∨ m = B.slid) →
        Disjoint (range (B.niceMoving e τ l)) (range (B.niceMoving e τ m)) := fun l m hl hm => by
      refine Disjoint.mono_left (hpin l hl) ?_
      rw [niceMoving, if_neg hm]
      exact (B.disjoint_bandCurve_window hv (not_or.1 hm).1 (not_or.1 hm).2).symm
    by_cases hl : l = B.kept ∨ l = B.slid <;> by_cases hm : m = B.kept ∨ m = B.slid
    · have hnest : Disjoint (range (B.niceMoving e τ B.kept))
          (range (B.niceMoving e τ B.slid)) := by
        rw [niceMoving, niceMoving, if_pos (Or.inl rfl), if_pos (Or.inr rfl), range_comp,
          range_comp]
        refine disjoint_image_image fun z hz w hw h => ?_
        have hzw := B.isDisc.injOn (B.window_subset (B.range_nice_subset he τ _ hz))
          (B.window_subset (B.range_nice_subset he τ _ hw)) h
        obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
        have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
        have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
        have := he.pos; have := B.depth_lt_δ he
        have hs0 := Real.smoothTransition.nonneg τ
        have hs1 := Real.smoothTransition.le_one τ
        refine disjoint_left.1 (disjoint_roundCurve ?_ ?_ ?_) hz (hzw ▸ hw) <;>
          simp only [niceLeft, niceRight, if_neg B.kept_ne.symm, ↓reduceIte] <;> nlinarith
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      exacts [absurd rfl hlm, hnest, hnest.symm, absurd rfl hlm]
    · exact hmix l m hl hm
    · exact (hmix m l hm hl).symm
    · rw [niceMoving, niceMoving, if_neg hl, if_neg hm, B.isBandFamily.range_bandCurve,
        B.isBandFamily.range_bandCurve]
      exact hsys.disjoint hlm

/-- **The slid family is isotopic to the family of the nice model**, off the avoided set. -/
theorem isSmoothCircleIsotopy_niceFamily (he : B.shape.IsPictureSmall e B.margin) :
    IsSmoothCircleIsotopy K B.slidFamily (B.niceFamily e) := by
  refine ⟨fun l p => B.niceMoving e p.1 l p.2, fun l => ?_, ?_, rfl,
    fun τ _ => B.niceMoving_spec he τ⟩
  · by_cases hl : l = B.kept ∨ l = B.slid
    · simp only [niceMoving, if_pos hl, comp_apply]
      have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      refine contMDiff_comp_roundCurve_family B.isDisc ?_ ?_
        fun τ => (B.range_nice_subset he τ l).trans B.window_subset <;>
      · simp only [niceLeft, niceRight]
        split_ifs <;> fun_prop
    · simp only [niceMoving, if_neg hl]
      exact ((B.isBandFamily.isCircleSystem_waveGraph
        (show |((1 : ℝ) / 8, (0 : ℝ)).1| + |((1 : ℝ) / 8, (0 : ℝ)).2| < 1 by norm_num))
        |>.isSmoothEmbedding_circleDescent l).contMDiff.comp contMDiff_snd
  · refine congrArg range (funext fun l => ?_)
    have h0 := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
    have h1 := Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))
    show range (B.niceMoving e 0 l) = range (B.slidFamily l)
    rw [slidFamily, niceMoving, movingFamily]
    by_cases hl : l = B.kept ∨ l = B.slid
    · rw [if_pos hl, if_pos hl]
      simp only [niceLeft, niceRight, movingLeft, movingRight, h0, h1]
      split_ifs <;> simp
    · rw [if_neg hl, if_neg hl, h1, one_mul]

/-- The family of the nice model can serve in a diagram when the slid family can. -/
theorem isDiagramFamily_niceFamily (he : B.shape.IsPictureSmall e B.margin)
    (hw : range D.w ⊆ K) (h : IsDiagramFamily D B.slidFamily) :
    IsDiagramFamily D (B.niceFamily e) :=
  h.move (finite_range D.w).isClosed Subset.rfl
    (isSmoothCircleIsotopy_mono (B.isSmoothCircleIsotopy_niceFamily he) hw)
    (fun l => ((B.niceMoving_spec he 1).1 l).1) (B.niceMoving_spec he 1).2

/-- **The family of the nice model crosses the cores.** -/
theorem crosses_core_niceFamily (he : B.shape.IsPictureSmall e B.margin) :
    CurveFamily.Crosses B.coreCurve (B.niceFamily e) := by
  refine crosses_swap ?_
  intro i j s t hst
  by_cases hi : i = B.kept ∨ i = B.slid
  swap
  · rw [B.niceFamily_of_ne e (not_or.1 hi).1 (not_or.1 hi).2] at hst ⊢
    exact B.crosses_bandCurve (by norm_num) (by simp)
      (fun h => by simpa using congrArg Prod.fst h) i j s t hst
  have hi' : B.niceFamily e i =
      B.chart ∘ roundCurve (B.niceLeft e 1 i) (B.niceRight e 1 i) := by
    rw [niceFamily, niceMoving, if_pos hi]
  have hwin : range (B.niceFamily e i) ⊆ B.chart '' B.window := by
    rw [hi', range_comp]
    exact image_mono (B.range_nice_subset he 1 i)
  by_cases hj : j = B.kept ∨ j = B.slid
  swap
  · exact (disjoint_left.1 (B.disjoint_bandCurve_window
      (show |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 by simp) (not_or.1 hj).1 (not_or.1 hj).2)
      (mem_range_self t) (by
        have hm := hwin (mem_range_self s)
        rw [hst] at hm
        exact hm)).elim
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have := he.pos; have := B.depth_lt_δ he
  obtain ⟨a, b, hab, hr, ha, hb, hne⟩ : ∃ a b, a < b ∧
      range (B.coreCurve j) = B.chart '' roundCircle a b ∧
      a ∈ B.shape.axis (8 * B.δ) ∧ b ∈ B.shape.axis (8 * B.δ) ∧
      B.niceLeft e 1 i ≠ a ∧ B.niceLeft e 1 i ≠ b ∧ B.niceRight e 1 i ≠ a ∧
        B.niceRight e 1 i ≠ b := by
    rcases hj with rfl | rfl
    · refine ⟨_, _, B.shape.kept_lt, ?_, Or.inl (Or.inr ⟨by linarith, by linarith⟩),
        Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      · rw [coreCurve, B.isBandFamily.range_bandCurve_zero, B.band_kept,
          range_roundBand_core _ B.shape.kept_lt B.δ_pos]
      rcases hi with rfl | rfl <;>
        simp only [niceLeft, niceRight, Real.smoothTransition.one, ↓reduceIte,
          if_neg B.kept_ne.symm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
    · refine ⟨_, _, B.shape.old_lt, ?_, Or.inl (Or.inl ⟨by linarith, by linarith⟩),
        Or.inl (Or.inr ⟨by linarith, by linarith⟩), ?_⟩
      · rw [coreCurve, B.isBandFamily.range_bandCurve_zero, B.range_band_core, B.shell_slid,
          range_roundBand_core _ B.shape.old_lt B.δ_pos]
      rcases hi with rfl | rfl <;>
        simp only [niceLeft, niceRight, Real.smoothTransition.one, ↓reduceIte,
          if_neg B.kept_ne.symm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  have hsub := (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  have hsub' := (B.range_nice_subset he 1 i).trans B.window_subset
  rw [hi'] at hst ⊢
  refine transverse_of_range_eq
    (isSmoothEmbedding_comp_roundCurve B.isDisc (B.niceLeft_spec he 1 i).1 hsub')
    (isSmoothEmbedding_comp_roundCurve B.isDisc hab hsub)
    (B.isSmoothEmbedding_translateCurve (η := 0) (by simp) j) ?_ (fun u v huv =>
      transverse_comp_roundCurve B.isDisc (B.niceLeft_spec he 1 i).1 hab hsub' hsub hne.1 hne.2.1
        hne.2.2.1 hne.2.2.2 huv) hst
  rw [← B.coreCurve_eq_translateCurve, hr, range_comp, range_roundCurve hab]

/-- A band off the pants meets a wave only along its graph. -/
theorem band_mem_bandCurve {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) {l m : Fin D.d} {q : ℝ × ℝ}
    (hq : |q.2| < 1) :
    B.band l q ∈ range (bandCurve B.band v m) ↔ m = l ∧ q.2 = wave v q.1 := by
  rw [B.isBandFamily.range_bandCurve]
  constructor
  · rintro ⟨t, ht⟩
    have ht' : |wave v t| < 1 := (abs_wave_le _ t).trans_lt hv
    obtain rfl := B.isBandFamily.eq_of_apply_eq m l (t, wave v t) q ht' hq ht
    obtain ⟨h0, k, hk⟩ := (B.isBandFamily.isBand m).injective (t, wave v t) q ht' hq ht
    refine ⟨rfl, h0.symm.trans ?_⟩
    rw [show t = q.1 + k * (2 * π) by simp only at hk; linarith]
    exact (periodic_wave v).int_mul k q.1
  · rintro ⟨rfl, hw⟩
    exact ⟨q.1, congrArg (B.band m) (Prod.ext rfl hw.symm)⟩

/-- In a band off the pants the cores are the middle. -/
theorem band_mem_coreCurve {l : Fin D.d} {q : ℝ × ℝ} (hq : |q.2| < 1) :
    B.band l q ∈ curveUnion (range ∘ B.coreCurve) ↔ q.2 = 0 := by
  simp only [curveUnion, mem_iUnion, comp_apply, coreCurve,
    B.band_mem_bandCurve (show |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 by simp) hq]
  simp [wave]

/-- In a band off the pants the nice family is the graph of a sine. -/
theorem band_mem_niceFamily (he : B.shape.IsPictureSmall e B.margin) {l : Fin D.d}
    (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    B.band l q ∈ curveUnion (range ∘ B.niceFamily e) ↔ q.2 = 1 / 8 * Real.sin q.1 := by
  have hv : |((1 : ℝ) / 8, (0 : ℝ)).1| + |((1 : ℝ) / 8, (0 : ℝ)).2| < 1 := by norm_num
  simp only [curveUnion, mem_iUnion, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hmp : m = B.kept ∨ m = B.slid
    · rw [niceFamily, niceMoving, if_pos hmp, range_comp] at hm
      exact absurd (image_mono (B.range_nice_subset he 1 m) hm) (B.band_window l h1 h2 q hq)
    · rw [B.niceFamily_of_ne e (not_or.1 hmp).1 (not_or.1 hmp).2,
        B.band_mem_bandCurve hv hq] at hm
      simpa [wave] using hm.2
  · intro h
    refine ⟨l, ?_⟩
    rw [B.niceFamily_of_ne e h1 h2, B.band_mem_bandCurve hv hq]
    exact ⟨rfl, by simpa [wave] using h⟩

/-- A point of the window is on the image of a circle in the window exactly when it is on the
circle. -/
theorem chart_mem_image_roundCircle {a b : ℝ} (hsub : roundCircle a b ⊆ B.window) {z : ℂ}
    (hz : z ∈ B.window) : B.chart z ∈ B.chart '' roundCircle a b ↔ roundForm a b z = 0 :=
  (B.isDisc.injOn.mem_image_iff (hsub.trans B.window_subset) (B.window_subset hz))

/-- Near the pants the cores are the kept and the old circle. -/
theorem chart_mem_coreCurve {z : ℂ} (hz : z ∈ B.window) :
    B.chart z ∈ curveUnion (range ∘ B.coreCurve) ↔
      B.shape.keptForm z = 0 ∨ B.shape.oldForm z = 0 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hsub : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.window := fun hab ha hb => by
    rw [← range_roundCurve hab]; exact B.range_roundCurve_subset_window hab ha hb
  have hk := B.chart_mem_image_roundCircle (hsub B.shape.kept_lt
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)) hz
  have ho := B.chart_mem_image_roundCircle (hsub B.shape.old_lt
    (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))) hz
  have hrk : range (B.coreCurve B.kept) =
      B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
    rw [coreCurve, B.isBandFamily.range_bandCurve_zero, B.band_kept,
      range_roundBand_core _ B.shape.kept_lt B.δ_pos]
  have hrs : range (B.coreCurve B.slid) =
      B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight := by
    rw [coreCurve, B.isBandFamily.range_bandCurve_zero, B.range_band_core, B.shell_slid,
      range_roundBand_core _ B.shape.old_lt B.δ_pos]
  simp only [curveUnion, mem_iUnion, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hmp : m = B.kept ∨ m = B.slid
    · rcases hmp with rfl | rfl
      · exact Or.inl (hk.1 (hrk ▸ hm))
      · exact Or.inr (ho.1 (hrs ▸ hm))
    · exact absurd ⟨z, hz, rfl⟩ (disjoint_left.1 (B.disjoint_bandCurve_window
        (show |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 by simp) (not_or.1 hmp).1
        (not_or.1 hmp).2) hm)
  · rintro (h | h)
    · exact ⟨_, hrk.symm ▸ hk.2 h⟩
    · exact ⟨_, hrs.symm ▸ ho.2 h⟩

/-- Near the pants the nice family is the outer and the inner curve. -/
theorem chart_mem_niceFamily (he : B.shape.IsPictureSmall e B.margin) {z : ℂ}
    (hz : z ∈ B.window) :
    B.chart z ∈ curveUnion (range ∘ B.niceFamily e) ↔
      B.shape.outerForm e z = 0 ∨ B.shape.innerForm e z = 0 := by
  have h1 := Real.smoothTransition.one
  have hmem : ∀ l, (l = B.kept ∨ l = B.slid) → (B.chart z ∈ range (B.niceFamily e l) ↔
      roundForm (B.niceLeft e 1 l) (B.niceRight e 1 l) z = 0) := fun l hl => by
    rw [niceFamily, niceMoving, if_pos hl, range_comp,
      range_roundCurve (B.niceLeft_spec he 1 l).1]
    exact B.chart_mem_image_roundCircle
      (range_roundCurve (B.niceLeft_spec he 1 l).1 ▸ B.range_nice_subset he 1 l) hz
  simp only [curveUnion, mem_iUnion, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hmp : m = B.kept ∨ m = B.slid
    · have := (hmem m hmp).1 hm
      rcases hmp with rfl | rfl
      · exact Or.inr (by simpa [niceLeft, niceRight, h1, PantsShape.innerForm] using this)
      · exact Or.inl (by
          simpa [niceLeft, niceRight, h1, PantsShape.outerForm, B.kept_ne.symm] using this)
    · rw [B.niceFamily_of_ne e (not_or.1 hmp).1 (not_or.1 hmp).2] at hm
      exact absurd ⟨z, hz, rfl⟩ (disjoint_left.1 (B.disjoint_bandCurve_window
        (show |((1 : ℝ) / 8, (0 : ℝ)).1| + |((1 : ℝ) / 8, (0 : ℝ)).2| < 1 by norm_num)
        (not_or.1 hmp).1 (not_or.1 hmp).2) hm)
  · rintro (h | h)
    · exact ⟨_, (hmem _ (Or.inr rfl)).2 (by
        simpa [niceLeft, niceRight, h1, PantsShape.outerForm, B.kept_ne.symm] using h)⟩
    · exact ⟨_, (hmem _ (Or.inl rfl)).2 (by
        simpa [niceLeft, niceRight, h1, PantsShape.innerForm] using h)⟩

end SlideBase

end FloerAnalysis.HS
