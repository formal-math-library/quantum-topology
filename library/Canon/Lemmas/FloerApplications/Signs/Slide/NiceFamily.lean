/-
The circles of a thin slide pushed to the position of the nice model.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSpan
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPlane
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans

/-!
# The circles of the nice model on a frame

On a frame the thin family is pulled back to the circles after the slide and pushed on: the circle
at the slid place to the curve that leaves out the outer caps of both holes, the kept one to the
curve inside it, the others to sines.  This family is isotopic to the thin one off the avoided set,
crosses the circles before the slide and has, near the pants and in the bands, the traces of the
nice model.  Nothing here asks for a diagram.

## Main results

* `FarFloer.Signs.niceAt`: the moving family; at time one that of the nice model.
* `FarFloer.Signs.isSmoothCircleIsotopy_thin_nice`: the isotopy from the thin family.
* `FarFloer.Signs.crosses_core_nice`: the crossings.
* `FarFloer.Signs.chart_mem_iff_forms`, `shell_mem_iff_wave`: the traces of such families.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The margin left about the pants by the window. -/
def frameMargin : ℝ := (8 * B.δ) ^ 2

omit [CompactSpace S] in
/-- The pants thickened by the margin lie in the window. -/
theorem thickened_subset_window : B.shape.thickened (frameMargin B) ⊆ B.window := by
  refine Subset.trans ?_ B.enlarge_subset
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  rintro z ⟨z1, z2, z3⟩
  simp only [frameMargin] at z1 z2 z3
  rw [roundForm_eq] at z1 z2 z3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PantsShape.enlarge, roundForm_eq] <;> nlinarith

omit [CompactSpace S] in
/-- All small depths serve, and they are within the unit. -/
theorem eventually_isPictureSmall :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), B.shape.IsPictureSmall e (frameMargin B) ∧ e < B.δ :=
  (B.shape.eventually_isPictureSmall (pow_pos (by linarith [B.δ_pos]) 2)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds B.δ_pos))

/-- The moving family: at time zero the circles after the slide, at time one those of the nice
model of depth `e`. -/
def niceAt (e s : ℝ) (l : Fin d) : Circle → S :=
  if l = B.slid then B.chart ∘ roundCurve ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + e))
    ((1 - s) * B.shape.outRight + s * (B.shape.keptRight - e))
  else if l = B.kept then
    B.chart ∘ roundCurve ((1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e))
      ((1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e))
  else bandCurve B.shell (s * (1 / 8), 0) l

variable {B} {e : ℝ} (he : 0 < e) (heδ : e < B.δ)

include he heδ in
/-- The ends of the two moving circles on the pants. -/
theorem niceAt_ends {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + e) <
        (1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e) ∧
      (1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e) <
        (1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e) ∧
      (1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e) <
        (1 - s) * B.shape.outRight + s * (B.shape.keptRight - e)) ∧
    range (roundCurve ((1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + e))
      ((1 - s) * B.shape.outRight + s * (B.shape.keptRight - e))) ⊆ B.window ∧
    range (roundCurve ((1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e))
      ((1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e))) ⊆ B.window := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  obtain ⟨hs0, hs1⟩ := hs
  have hse : 0 ≤ s * e ∧ s * e ≤ e := ⟨mul_nonneg hs0 he.le, mul_le_of_le_one_left he.le hs1⟩
  have o1 : (1 - s) * B.shape.outLeft + s * (B.shape.oldLeft + e) <
      (1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e) := by nlinarith
  have o2 : (1 - s) * B.shape.keptLeft + s * (B.shape.oldRight - e) <
      (1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e) := by nlinarith
  have o3 : (1 - s) * B.shape.keptRight + s * (B.shape.keptRight - 2 * e) <
      (1 - s) * B.shape.outRight + s * (B.shape.keptRight - e) := by nlinarith
  refine ⟨⟨o1, o2, o3⟩, B.range_roundCurve_subset_window (o1.trans (o2.trans o3))
      (Or.inl (Or.inl ⟨by nlinarith, by nlinarith⟩)) (Or.inr ⟨by nlinarith, by nlinarith⟩),
    B.range_roundCurve_subset_window o2 (Or.inl (Or.inr ⟨by nlinarith, by nlinarith⟩))
      (Or.inr ⟨by nlinarith, by nlinarith⟩)⟩

include he heδ in
/-- The circles on the pants are in the window. -/
theorem range_niceAt_subset {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {l : Fin d}
    (hl : l = B.kept ∨ l = B.slid) : range (niceAt B e s l) ⊆ B.chart '' B.window := by
  obtain ⟨-, hout, hin⟩ := niceAt_ends he heδ hs
  rcases hl with rfl | rfl
  · rw [niceAt, if_neg B.kept_ne, if_pos rfl, range_comp]
    exact image_mono hin
  · rw [niceAt, if_pos rfl, range_comp]
    exact image_mono hout

omit [CompactSpace S] in
/-- The wave of the other circles is small. -/
theorem abs_niceWave {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |(s * (1 / 8), (0 : ℝ)).1| + |(s * (1 / 8), (0 : ℝ)).2| < 1 := by
  rw [abs_zero, add_zero, abs_of_nonneg (mul_nonneg hs.1 (by norm_num))]
  linarith [hs.2]

include he heδ in
/-- **The moving family consists of disjoint circles off the avoided set.** -/
theorem niceAt_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (niceAt B e s l) ∧
      Disjoint (range (niceAt B e s l)) K) ∧
    Pairwise fun l m => Disjoint (range (niceAt B e s l)) (range (niceAt B e s m)) := by
  obtain ⟨⟨o1, o2, o3⟩, hout, hin⟩ := niceAt_ends he heδ hs
  have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph (abs_niceWave hs)
  have hband : ∀ {l}, ¬(l = B.kept ∨ l = B.slid) →
      niceAt B e s l = bandCurve B.shell (s * (1 / 8), 0) l := fun {l} hl => by
    rw [niceAt, if_neg (not_or.1 hl).2, if_neg (not_or.1 hl).1]
  refine ⟨fun l => ?_, fun l m hlm => ?_⟩
  · by_cases hl : l = B.kept ∨ l = B.slid
    · refine ⟨?_, B.disjoint_avoid.mono_left (range_niceAt_subset he heδ hs hl)⟩
      rcases hl with rfl | rfl
      · rw [niceAt, if_neg B.kept_ne, if_pos rfl]
        exact isSmoothEmbedding_comp_roundCurve B.isDisc o2 (hin.trans B.window_subset)
      · rw [niceAt, if_pos rfl]
        exact isSmoothEmbedding_comp_roundCurve B.isDisc (o1.trans (o2.trans o3))
          (hout.trans B.window_subset)
    · rw [hband hl]
      refine ⟨hsys.isSmoothEmbedding_circleDescent l, ?_⟩
      rw [B.isBandFamily_shell.range_bandCurve, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hsys.notMem l θ
  · have hmix : ∀ l m, (l = B.kept ∨ l = B.slid) → ¬(m = B.kept ∨ m = B.slid) →
        Disjoint (range (niceAt B e s l)) (range (niceAt B e s m)) := fun l m hl hm => by
      refine Disjoint.mono_left (range_niceAt_subset he heδ hs hl) ?_
      rw [hband hm]
      exact (B.disjoint_bandCurve_window (abs_niceWave hs) (not_or.1 hm).1 (not_or.1 hm).2).symm
    have hnest : Disjoint (range (niceAt B e s B.kept)) (range (niceAt B e s B.slid)) := by
      rw [niceAt, niceAt, if_neg B.kept_ne, if_pos rfl, if_pos rfl, range_comp, range_comp]
      refine disjoint_image_image fun z hz w hw h => ?_
      exact disjoint_left.1 (disjoint_roundCurve o1 o2 o3) hz
        (B.isDisc.injOn (B.window_subset (hin hz)) (B.window_subset (hout hw)) h ▸ hw)
    show Disjoint (range (niceAt B e s l)) (range (niceAt B e s m))
    by_cases hl : l = B.kept ∨ l = B.slid <;> by_cases hm : m = B.kept ∨ m = B.slid
    · rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      exacts [absurd rfl hlm, hnest, hnest.symm, absurd rfl hlm]
    · exact hmix l m hl hm
    · exact (hmix m l hm hl).symm
    · rw [hband hl, hband hm, B.isBandFamily_shell.range_bandCurve,
        B.isBandFamily_shell.range_bandCurve]
      exact hsys.disjoint hlm

include he heδ in
/-- **The thin family is isotopic to the family of the nice model**, off the avoided set. -/
theorem isSmoothCircleIsotopy_thin_nice {ν η : ℝ} (P : IsThinParam B ν η) :
    IsSmoothCircleIsotopy K (thinFamily B ν η) (niceAt B e 1) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hmem : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  refine MOV.isSmoothCircleIsotopy_trans
    (MOV.isSmoothCircleIsotopy_symm (isSmoothCircleIsotopy_thinFamily P
      (upper := niceAt B e 0) ?_ fun l hl => ?_))
    ⟨fun l p => niceAt B e (Real.smoothTransition p.1) l p.2, fun l => ?_, ?_, ?_,
      fun τ _ => niceAt_spec he heδ (hmem τ)⟩
  · rw [niceAt, if_pos rfl, range_comp]
    simp [range_roundCurve (show B.shape.outLeft < B.shape.outRight by linarith)]
  · rw [niceAt, if_neg hl]
    by_cases hk : l = B.kept
    · subst hk
      rw [if_pos rfl, range_comp, B.shell_kept, range_roundBand_core _ B.shape.kept_lt hδ]
      simp [range_roundCurve B.shape.kept_lt]
    · rw [if_neg hk, B.isBandFamily_shell.range_bandCurve]
      simp [wave]
  · by_cases hs : l = B.slid
    · simp only [niceAt, if_pos hs, comp_apply]
      refine contMDiff_comp_roundCurve_family B.isDisc ?_ ?_
        fun τ => (niceAt_ends he heδ (hmem τ)).2.1.trans B.window_subset <;> fun_prop
    by_cases hk : l = B.kept
    · simp only [niceAt, if_neg hs, if_pos hk, comp_apply]
      refine contMDiff_comp_roundCurve_family B.isDisc ?_ ?_
        fun τ => (niceAt_ends he heδ (hmem τ)).2.2.trans B.window_subset <;> fun_prop
    · simp only [niceAt, if_neg hs, if_neg hk]
      refine contMDiff_circleDescent_family
        (c := fun q : ℝ × ℝ => B.shell l (q.2, wave (Real.smoothTransition q.1 * (1 / 8), 0) q.2))
        ((B.isBandFamily_shell.isBand l).contMDiff.comp (contDiff_snd.prodMk ?_).contMDiff)
        fun τ θ => by simp only [periodic_wave _ θ, (B.isBandFamily_shell.isBand l).periodic]
      simp only [wave]
      exact (((hT.comp contDiff_fst).mul contDiff_const).mul
        (Real.contDiff_sin.comp contDiff_snd)).add (contDiff_const.mul
          (Real.contDiff_cos.comp contDiff_snd))
  · simp [Function.comp_def, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
  · simp [Function.comp_def, Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))]

omit [CompactSpace S] in
/-- Near the pants a family whose circles off the pants are waves is the two circles on them. -/
theorem chart_mem_iff_forms {c : Fin d → Circle → S} {l r l' r' : ℝ} {v : ℝ × ℝ}
    (hs : range (c B.slid) = B.chart '' roundCircle l r) (hsub : roundCircle l r ⊆ B.window)
    (hk : range (c B.kept) = B.chart '' roundCircle l' r') (hsub' : roundCircle l' r' ⊆ B.window)
    (hv : |v.1| + |v.2| < 1)
    (hrest : ∀ m, m ≠ B.kept → m ≠ B.slid → range (c m) = range (bandCurve B.shell v m))
    {z : ℂ} (hz : z ∈ B.window) :
    B.chart z ∈ curveUnion (range ∘ c) ↔ roundForm l' r' z = 0 ∨ roundForm l r z = 0 := by
  have hmem : ∀ {a b : ℝ}, roundCircle a b ⊆ B.window →
      (B.chart z ∈ B.chart '' roundCircle a b ↔ roundForm a b z = 0) := fun h =>
    B.isDisc.injOn.mem_image_iff (h.trans B.window_subset) (B.window_subset hz)
  simp only [curveUnion, mem_iUnion, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases h : m = B.kept ∨ m = B.slid
    · rcases h with rfl | rfl
      exacts [Or.inl ((hmem hsub').1 (hk ▸ hm)), Or.inr ((hmem hsub).1 (hs ▸ hm))]
    · exact absurd ⟨z, hz, rfl⟩ (disjoint_left.1 (B.disjoint_bandCurve_window hv (not_or.1 h).1
        (not_or.1 h).2) (hrest m (not_or.1 h).1 (not_or.1 h).2 ▸ hm))
  · rintro (h | h)
    exacts [⟨_, hk.symm ▸ (hmem hsub').2 h⟩, ⟨_, hs.symm ▸ (hmem hsub).2 h⟩]

omit [CompactSpace S] in
/-- In a band off the pants such a family is the wave. -/
theorem shell_mem_iff_wave {c : Fin d → Circle → S} {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hin : ∀ m, m = B.kept ∨ m = B.slid → range (c m) ⊆ B.chart '' B.window)
    (hrest : ∀ m, m ≠ B.kept → m ≠ B.slid → range (c m) = range (bandCurve B.shell v m))
    {l : Fin d} (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    B.shell l q ∈ curveUnion (range ∘ c) ↔ q.2 = wave v q.1 := by
  simp only [curveUnion, mem_iUnion, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases h : m = B.kept ∨ m = B.slid
    · exact absurd (hin m h hm) (B.shell_window l h1 h2 q hq)
    · rw [hrest m (not_or.1 h).1 (not_or.1 h).2, B.isBandFamily_shell.range_bandCurve] at hm
      obtain ⟨t, ht⟩ := hm
      have ht' : |wave v t| < 1 := (abs_wave_le _ t).trans_lt hv
      obtain rfl := B.isBandFamily_shell.eq_of_apply_eq m l (t, wave v t) q ht' hq ht
      obtain ⟨h0, k, hk⟩ :=
        (B.isBandFamily_shell.isBand m).injective (t, wave v t) q ht' hq ht
      refine h0.symm.trans ?_
      rw [show t = q.1 + k * (2 * Real.pi) by simp only at hk; linarith]
      exact (periodic_wave v).int_mul k q.1
  · intro h
    refine ⟨l, ?_⟩
    rw [hrest l h1 h2, B.isBandFamily_shell.range_bandCurve]
    exact ⟨q.1, congrArg _ (Prod.ext rfl h.symm)⟩

omit [CompactSpace S] in
/-- The two circles before the slide on the pants are in the window. -/
theorem roundCircle_core_subset_window :
    roundCircle B.shape.oldLeft B.shape.oldRight ⊆ B.window ∧
      roundCircle B.shape.keptLeft B.shape.keptRight ⊆ B.window := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have := B.δ_pos
  rw [← range_roundCurve B.shape.old_lt, ← range_roundCurve B.shape.kept_lt]
  exact ⟨B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)),
    B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)⟩

include he heδ in
/-- **The circles before a slide cross the family of the nice model.** -/
theorem crosses_core_nice : CurveFamily.Crosses B.coreCurve (niceAt B e 1) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨o1, o2, o3⟩, hout, hin⟩ := niceAt_ends he heδ h1
  obtain ⟨hspec, -⟩ := niceAt_spec he heδ h1
  have hv := abs_niceWave h1
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  refine crosses_swap ?_
  intro i j s t hst
  by_cases hj : j = B.kept ∨ j = B.slid
  swap
  · obtain ⟨j1, j2⟩ := not_or.1 hj
    have hi : ¬(i = B.kept ∨ i = B.slid) := fun hi =>
      disjoint_left.1 (B.disjoint_bandCurve_window h0 j1 j2)
        (range_coreCurve_band (B := B) j ▸ mem_range_self t)
        (hst ▸ range_niceAt_subset he heδ h1 hi (mem_range_self s))
    have hb : niceAt B e 1 i = bandCurve B.shell ((1 : ℝ) * (1 / 8), 0) i := by
      rw [niceAt, if_neg (not_or.1 hi).2, if_neg (not_or.1 hi).1]
    rw [hb] at hst ⊢
    refine transverse_of_range_eq (hb ▸ (hspec i).1)
      ((B.isBandFamily_shell.isCircleSystem_waveGraph h0).isSmoothEmbedding_circleDescent j)
      (B.isSmoothEmbedding_coreCurve j) (range_coreCurve_band j) (fun u w huw => ?_) hst
    exact (B.isBandFamily_shell.isTransverse_waveGraph hv h0
      fun h => by simpa using congrArg Prod.fst h).velocity_circleDescent
      (B.isBandFamily_shell.isCircleSystem_waveGraph hv)
      (B.isBandFamily_shell.isCircleSystem_waveGraph h0) i j u w huw
  obtain ⟨a, b, hab, hr, hsub, ha, hb⟩ : ∃ a b, a < b ∧
      range (B.coreCurve j) = B.chart '' roundCircle a b ∧ roundCircle a b ⊆ B.window ∧
      (a = B.shape.oldLeft ∨ a = B.shape.keptLeft) ∧
      (b = B.shape.oldRight ∨ b = B.shape.keptRight) := by
    rcases hj with rfl | rfl
    exacts [⟨_, _, B.shape.kept_lt, range_coreCurve_round.2, roundCircle_core_subset_window.2,
        Or.inr rfl, Or.inr rfl⟩,
      ⟨_, _, B.shape.old_lt, range_coreCurve_round.1, roundCircle_core_subset_window.1,
        Or.inl rfl, Or.inl rfl⟩]
  by_cases hi : i = B.kept ∨ i = B.slid
  swap
  · have hw : B.chart '' roundCircle a b ⊆ B.chart '' B.window := image_mono hsub
    have hm : B.coreCurve j t ∈ range (niceAt B e 1 i) := hst ▸ mem_range_self s
    rw [niceAt, if_neg (not_or.1 hi).2, if_neg (not_or.1 hi).1] at hm
    exact absurd (hw (hr.subset (mem_range_self t))) (disjoint_left.1
      (B.disjoint_bandCurve_window hv (not_or.1 hi).1 (not_or.1 hi).2) hm)
  obtain ⟨c, c', hcc, hcw, hc, hne⟩ : ∃ c c', c < c' ∧ range (roundCurve c c') ⊆ B.window ∧
      niceAt B e 1 i = B.chart ∘ roundCurve c c' ∧ c ≠ a ∧ c ≠ b ∧ c' ≠ a ∧ c' ≠ b := by
    rcases hi with rfl | rfl
    · exact ⟨_, _, o2, hin, by rw [niceAt, if_neg B.kept_ne, if_pos rfl], by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith⟩
    · exact ⟨_, _, o1.trans (o2.trans o3), hout, by rw [niceAt, if_pos rfl], by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith⟩
  rw [hc] at hst ⊢
  have hab' : range (roundCurve a b) ⊆ B.domain :=
    (range_roundCurve hab ▸ hsub).trans B.window_subset
  exact transverse_of_range_eq
    (isSmoothEmbedding_comp_roundCurve B.isDisc hcc (hcw.trans B.window_subset))
    (isSmoothEmbedding_comp_roundCurve B.isDisc hab hab') (B.isSmoothEmbedding_coreCurve j)
    (by rw [hr, range_comp, range_roundCurve hab])
    (fun u w huw => transverse_comp_roundCurve B.isDisc hcc hab (hcw.trans B.window_subset) hab'
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2 huw) hst

end FarFloer.Signs

end
