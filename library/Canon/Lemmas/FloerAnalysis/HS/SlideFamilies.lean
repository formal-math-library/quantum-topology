/-
The three families of circles of the quadruple of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.HS.SlideBands
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The families of the quadruple

From a base of the model: the cores, isotopic to the circles before the slide; the slid family,
made of the kept circle moved to the right, the new circle shrunk until it cuts off a thin cap
of the old hole and the graphs of a sine; and the translates, the graphs of a small cosine in
all the bands.  The slid family is isotopic to the new circles and the translates to the cores,
all off the avoided set.

## Main results

* `FloerAnalysis.HS.SlideBase.coreCurve`, `slidFamily`, `translateCurve`: the families.
* `FloerAnalysis.HS.SlideBase.isSmoothCircleIsotopy_slidFamily`: the slid family is isotopic to
  the circles after the slide.
* `FloerAnalysis.HS.SlideBase.range_translateCurve_kept`: the translates on the pants are round.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

section Circle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ψ : ℂ → S} {O : Set ℂ}

/-- Round circles of a disc with smoothly moving ends form a smooth family of circles. -/
theorem contMDiff_comp_roundCurve_family (h : BP.IsDisc ψ O) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hin : ∀ τ, range (roundCurve (a τ) (b τ)) ⊆ O) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => ψ (roundCurve (a p.1) (b p.1) p.2) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => (((a q.1 + b q.1) / 2 : ℝ) : ℂ) +
      (((b q.1 - a q.1) / 2 : ℝ) : ℂ) * q.2 :=
    (Complex.ofRealCLM.contDiff.comp (((ha.comp contDiff_fst).add (hb.comp contDiff_fst)).div_const
      2)).add ((Complex.ofRealCLM.contDiff.comp (((hb.comp contDiff_fst).sub
        (ha.comp contDiff_fst)).div_const 2)).mul contDiff_snd)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => roundCurve (a p.1) (b p.1) p.2 :=
    hg.contMDiff.comp (contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      contMDiff_snd))
  exact contMDiffOn_univ.1 (h.contMDiffOn.comp hc.contMDiffOn fun p _ => hin p.1 ⟨p.2, rfl⟩)

end Circle

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The circles before the slide. -/
def coreCurve : Fin D.d → Circle → D.Surface :=
  bandCurve B.band 0

/-- The translates: graphs of a small cosine in all the bands. -/
def translateCurve (η : ℝ) : Fin D.d → Circle → D.Surface :=
  bandCurve B.band (0, η)

/-- The left end of the moving circle on the pants at the time `τ`. -/
def movingLeft (τ : ℝ) (l : Fin D.d) : ℝ :=
  if l = B.kept then B.shape.keptLeft + Real.smoothTransition τ * (B.δ / 8)
  else (1 - Real.smoothTransition τ) * B.shape.outLeft +
    Real.smoothTransition τ * (B.shape.oldLeft + B.δ / 8)

/-- The right end of the moving circle on the pants at the time `τ`. -/
def movingRight (τ : ℝ) (l : Fin D.d) : ℝ :=
  if l = B.kept then B.shape.keptRight + Real.smoothTransition τ * (B.δ / 8)
  else B.shape.outRight - Real.smoothTransition τ * (B.δ / 8)

/-- The family of the slide at the time `τ`. -/
def movingFamily (τ : ℝ) (l : Fin D.d) : Circle → D.Surface :=
  if l = B.kept ∨ l = B.slid then B.chart ∘ roundCurve (B.movingLeft τ l) (B.movingRight τ l)
  else bandCurve B.band (Real.smoothTransition τ * (1 / 8), 0) l

/-- The slid family. -/
def slidFamily : Fin D.d → Circle → D.Surface :=
  B.movingFamily 1

/-- The ends of a moving circle are in order and within `8 δ` of the pants. -/
theorem movingLeft_spec (τ : ℝ) (l : Fin D.d) :
    B.movingLeft τ l < B.movingRight τ l ∧ B.movingLeft τ l ∈ B.shape.axis (8 * B.δ) ∧
      B.movingRight τ l ∈ B.shape.axis (8 * B.δ) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hs0 := Real.smoothTransition.nonneg τ
  have hs1 := Real.smoothTransition.le_one τ
  have hprod : 0 ≤ Real.smoothTransition τ * (B.δ / 8) ∧
      Real.smoothTransition τ * (B.δ / 8) ≤ B.δ / 8 :=
    ⟨by positivity, mul_le_of_le_one_left (by positivity) hs1⟩
  simp only [movingLeft, movingRight, PantsShape.axis]
  split_ifs
  · refine ⟨by linarith, Or.inl (Or.inr ⟨by linarith, by linarith⟩),
      Or.inr ⟨by linarith, by linarith⟩⟩
  · refine ⟨by nlinarith, Or.inl (Or.inl ⟨by nlinarith, by nlinarith⟩),
      Or.inr ⟨by linarith, by linarith⟩⟩

/-- The moving circles on the pants lie in the window. -/
theorem range_moving_subset (τ : ℝ) (l : Fin D.d) :
    range (roundCurve (B.movingLeft τ l) (B.movingRight τ l)) ⊆ B.window :=
  B.range_roundCurve_subset_window (B.movingLeft_spec τ l).1 (B.movingLeft_spec τ l).2.1
    (B.movingLeft_spec τ l).2.2

/-- The waves of the slide are small. -/
theorem abs_moving_wave (τ : ℝ) :
    |(Real.smoothTransition τ * (1 / 8), (0 : ℝ)).1| +
      |(Real.smoothTransition τ * (1 / 8), (0 : ℝ)).2| < 1 := by
  rw [abs_zero, add_zero, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg τ) (by norm_num))]
  linarith [Real.smoothTransition.le_one τ]

/-- The graph of a small wave in a band off the pants misses the window. -/
theorem disjoint_bandCurve_window {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) {l : Fin D.d}
    (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) :
    Disjoint (range (bandCurve B.band v l)) (B.chart '' B.window) := by
  rw [B.isBandFamily.range_bandCurve, disjoint_left]
  rintro _ ⟨θ, rfl⟩
  exact B.band_window l h1 h2 _ ((abs_wave_le v θ).trans_lt hv)

/-- The moving family consists of disjoint circles off the avoided set. -/
theorem movingFamily_spec (τ : ℝ) :
    (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.movingFamily τ l) ∧
      Disjoint (range (B.movingFamily τ l)) K) ∧
    Pairwise fun l m => Disjoint (range (B.movingFamily τ l)) (range (B.movingFamily τ m)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hsys := B.isBandFamily.isCircleSystem_waveGraph (abs_moving_wave τ)
  have hpin : ∀ l, (l = B.kept ∨ l = B.slid) →
      range (B.movingFamily τ l) ⊆ B.chart '' B.window := fun l hl => by
    rw [movingFamily, if_pos hl, range_comp]
    exact image_mono (B.range_moving_subset τ l)
  refine ⟨fun l => ?_, fun l m hlm => ?_⟩
  · by_cases hl : l = B.kept ∨ l = B.slid
    · refine ⟨?_, B.disjoint_avoid.mono_left (hpin l hl)⟩
      rw [movingFamily, if_pos hl]
      exact isSmoothEmbedding_comp_roundCurve B.isDisc (B.movingLeft_spec τ l).1
        ((B.range_moving_subset τ l).trans B.window_subset)
    · rw [movingFamily, if_neg hl]
      refine ⟨hsys.isSmoothEmbedding_circleDescent l, ?_⟩
      rw [B.isBandFamily.range_bandCurve, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hsys.notMem l θ
  · show Disjoint (range (B.movingFamily τ l)) (range (B.movingFamily τ m))
    have hmix : ∀ l m, (l = B.kept ∨ l = B.slid) → ¬(m = B.kept ∨ m = B.slid) →
        Disjoint (range (B.movingFamily τ l)) (range (B.movingFamily τ m)) := fun l m hl hm => by
      refine Disjoint.mono_left (hpin l hl) ?_
      rw [movingFamily, if_neg hm]
      exact (B.disjoint_bandCurve_window (abs_moving_wave τ) (not_or.1 hm).1 (not_or.1 hm).2).symm
    by_cases hl : l = B.kept ∨ l = B.slid <;> by_cases hm : m = B.kept ∨ m = B.slid
    · have hnest : Disjoint (range (B.movingFamily τ B.kept))
          (range (B.movingFamily τ B.slid)) := by
        rw [movingFamily, movingFamily, if_pos (Or.inl rfl), if_pos (Or.inr rfl), range_comp,
          range_comp]
        refine (disjoint_image_image fun z hz w hw he => ?_)
        have hzw := B.isDisc.injOn (B.window_subset (B.range_moving_subset τ _ hz))
          (B.window_subset (B.range_moving_subset τ _ hw)) he
        obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
        have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
        have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
        have hs0 := Real.smoothTransition.nonneg τ
        have hs1 := Real.smoothTransition.le_one τ
        refine disjoint_left.1 (disjoint_roundCurve ?_ ?_ ?_) hz (hzw ▸ hw) <;>
          simp only [movingLeft, movingRight, if_neg B.kept_ne.symm, ↓reduceIte] <;> nlinarith
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
      exacts [absurd rfl hlm, hnest, hnest.symm, absurd rfl hlm]
    · exact hmix l m hl hm
    · exact (hmix m l hm hl).symm
    · rw [movingFamily, movingFamily, if_neg hl, if_neg hm, B.isBandFamily.range_bandCurve,
        B.isBandFamily.range_bandCurve]
      exact hsys.disjoint hlm

/-- **The slid family is isotopic to the new circles**, off the avoided set. -/
theorem isSmoothCircleIsotopy_slidFamily :
    IsSmoothCircleIsotopy K D.upper B.slidFamily := by
  refine ⟨fun l p => B.movingFamily p.1 l p.2, fun l => ?_, ?_, rfl,
    fun τ _ => B.movingFamily_spec τ⟩
  · by_cases hl : l = B.kept ∨ l = B.slid
    · simp only [movingFamily, if_pos hl, comp_apply]
      have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      refine contMDiff_comp_roundCurve_family B.isDisc ?_ ?_
        fun τ => (B.range_moving_subset τ l).trans B.window_subset <;>
      · simp only [movingLeft, movingRight]
        split_ifs <;> fun_prop
    · simp only [movingFamily, if_neg hl]
      refine contMDiff_circleDescent_family
        (c := fun q : ℝ × ℝ => B.band l (q.2, wave (Real.smoothTransition q.1 * (1 / 8), 0) q.2))
        ((B.isBandFamily.isBand l).contMDiff.comp (contDiff_snd.prodMk ?_).contMDiff)
        fun τ θ => by simp only [periodic_wave _ θ, (B.isBandFamily.isBand l).periodic]
      simp only [wave]
      exact (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
        (Real.contDiff_sin.comp contDiff_snd)).add (contDiff_const.mul
          (Real.contDiff_cos.comp contDiff_snd))
  · refine congrArg range (funext fun l => ?_)
    show range (B.movingFamily 0 l) = range (D.upper l)
    have h0 := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
    by_cases hk : l = B.kept
    · subst hk
      rw [B.upper_eq _ B.kept_ne, B.band_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos,
        movingFamily, if_pos (Or.inl rfl), range_comp, range_roundCurve (B.movingLeft_spec _ _).1]
      simp [movingLeft, movingRight, h0]
    by_cases hs : l = B.slid
    · subst hs
      rw [B.upper_slid, movingFamily, if_pos (Or.inr rfl), range_comp,
        range_roundCurve (B.movingLeft_spec _ _).1]
      simp [movingLeft, movingRight, h0, hk]
    · rw [movingFamily, if_neg (not_or.2 ⟨hk, hs⟩), B.upper_eq _ hs,
        B.isBandFamily.range_bandCurve]
      simp [h0, wave]

/-- **The translates are isotopic to the cores**, off the avoided set. -/
theorem isSmoothCircleIsotopy_translateCurve {η : ℝ} (hη : |η| < 1) :
    IsSmoothCircleIsotopy K B.coreCurve (B.translateCurve η) :=
  B.isBandFamily.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hη)

/-- The translate of the kept circle. -/
theorem range_translateCurve_kept {η : ℝ} (hη : |η| ≤ 1) :
    range (B.translateCurve η B.kept) = B.chart '' roundCircle
      ((B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ -
        Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2))
      ((B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ +
        Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2)) := by
  rw [translateCurve, B.isBandFamily.range_bandCurve, B.band_kept,
    ← range_roundPoint_cos (k := (B.shape.keptLeft + B.shape.keptRight) / 2)
      (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith [B.shape.kept_lt]) B.δ_pos,
    ← range_comp]
  congr 1
  funext θ
  have hw : |η * Real.cos θ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg η) (Real.abs_cos_le_one θ)).trans hη
  simp [roundBand, wave, heightClamp_of_abs_le hw, B.δ_pos.ne']

/-- The translate of the old circle: it crosses it a sixteenth of a unit inside the left end. -/
theorem range_translateCurve_slid {η : ℝ} (hη : |η| ≤ 1) :
    range (B.translateCurve η B.slid) = B.chart '' roundCircle
      ((B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ -
        Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
          2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2))
      ((B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ +
        Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
          2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2)) := by
  rw [translateCurve, B.isBandFamily.range_bandCurve, B.band_slid,
    ← range_offsetBand_cos B.chart B.abs_offset_lt B.δ_pos hη]
  simp [wave]

end SlideBase

end FloerAnalysis.HS
