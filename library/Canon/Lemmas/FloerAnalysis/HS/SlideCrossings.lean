/-
The cores, the slid family and the translates of a base cross transversally.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideFamilies
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.ISO.Segment
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings.Core
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift

/-!
# Crossings of the families of a base

Transversality depends on the circles as sets.  Waves in the bands cross transversally, and so
do round circles whose diameters have no end in common; so the slid family crosses the cores and
all small translates, and no point is on all three families.

## Main results

* `FloerAnalysis.HS.SlideBase.crosses_core_translate`, `crosses_slid_translate`: the crossings.
* `FloerAnalysis.HS.SlideBase.notMem_slid_of_mem_core_translate`: no triple points.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- A small translate is smoothly embedded. -/
theorem isSmoothEmbedding_translateCurve {η : ℝ} (hη : |η| < 1) (l : Fin D.d) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.translateCurve η l) :=
  (B.isBandFamily.isCircleSystem_waveGraph
    (show |((0 : ℝ), η).1| + |((0 : ℝ), η).2| < 1 by simpa using hη))
    |>.isSmoothEmbedding_circleDescent l

/-- The cores are the translates by nothing. -/
theorem coreCurve_eq_translateCurve : B.coreCurve = B.translateCurve 0 :=
  rfl

/-- Waves in the bands cross transversally. -/
theorem crosses_bandCurve {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') : CurveFamily.Crosses (bandCurve B.band v) (bandCurve B.band v') :=
  fun i j s t hst =>
    (B.isBandFamily.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
      (B.isBandFamily.isCircleSystem_waveGraph hv) (B.isBandFamily.isCircleSystem_waveGraph hv')
      i j s t hst

/-- **The cores cross the translates.** -/
theorem crosses_core_translate {η : ℝ} (hη : |η| < 1) (h0 : η ≠ 0) :
    CurveFamily.Crosses B.coreCurve (B.translateCurve η) :=
  B.crosses_bandCurve (by simp) (by simpa using hη) fun h => h0 (congrArg Prod.snd h).symm

/-- **The slid family crosses the cores and the small translates.** -/
theorem crosses_slid_translate {η : ℝ} (hη : η ∈ Ico 0 (1 / 16)) :
    CurveFamily.Crosses B.slidFamily (B.translateCurve η) := by
  have hη' : |η| < 1 := by rw [abs_of_nonneg hη.1]; linarith [hη.2]
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  intro i j s t hst
  by_cases hi : i = B.kept ∨ i = B.slid
  swap
  · have hi' : B.slidFamily i = bandCurve B.band (1 / 8, 0) i := by
      rw [slidFamily, movingFamily, if_neg hi, h1T, one_mul]
    rw [hi'] at hst ⊢
    refine B.crosses_bandCurve (by norm_num) (by simpa using hη') (fun h => ?_) i j s t hst
    simpa using congrArg Prod.fst h
  have hi' : B.slidFamily i =
      B.chart ∘ roundCurve (B.movingLeft 1 i) (B.movingRight 1 i) := by
    rw [slidFamily, movingFamily, if_pos hi]
  have hwin : range (B.slidFamily i) ⊆ B.chart '' B.window := by
    rw [hi', range_comp]
    exact image_mono (B.range_moving_subset 1 i)
  by_cases hj : j = B.kept ∨ j = B.slid
  swap
  · exact (disjoint_left.1 (B.disjoint_bandCurve_window
      (show |((0 : ℝ), η).1| + |((0 : ℝ), η).2| < 1 by simpa using hη') (not_or.1 hj).1
      (not_or.1 hj).2) (mem_range_self t) (by
        have hm := hwin (mem_range_self s)
        rw [hst] at hm
        exact hm)).elim
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hx0 : 0 ≤ η * B.δ := mul_nonneg hη.1 hδ.le
  have hx1 : η * B.δ < B.δ / 16 := by nlinarith [hη.2]
  obtain ⟨a, b, hab, hr, ha, hb, hne⟩ : ∃ a b, a < b ∧
      range (B.translateCurve η j) = B.chart '' roundCircle a b ∧
      a ∈ B.shape.axis (8 * B.δ) ∧ b ∈ B.shape.axis (8 * B.δ) ∧
      B.movingLeft 1 i ≠ a ∧ B.movingLeft 1 i ≠ b ∧ B.movingRight 1 i ≠ a ∧
        B.movingRight 1 i ≠ b := by
    have hends : ∀ l r u : ℝ, l < r → 0 ≤ u → u < (r - l) / 2 →
        l ≤ (l + r) / 2 + η * B.δ -
          Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) ∧
        (l + r) / 2 + η * B.δ -
          Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) ≤ l + η * B.δ ∧
        r + η * B.δ ≤ (l + r) / 2 + η * B.δ +
          Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) ∧
        (l + r) / 2 + η * B.δ +
          Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) ≤
            r + 2 * (η * B.δ) := by
      intro l r u hlr hu hu'
      have e1 : (r - l) / 2 ≤
          Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      have e2 : Real.sqrt (((r - l) / 2) ^ 2 + 2 * u * (η * B.δ) + (η * B.δ) ^ 2) ≤
          (r - l) / 2 + η * B.δ := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hu'.le hx0]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    rcases hj with rfl | rfl
    · obtain ⟨k1, k2, k3, k4⟩ := hends _ _ 0 B.shape.kept_lt le_rfl (by linarith)
      simp only [mul_zero, zero_mul, add_zero] at k1 k2 k3 k4
      refine ⟨_, _, ?_, B.range_translateCurve_kept hη'.le,
        Or.inl (Or.inr ⟨by linarith, by linarith⟩), Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      · linarith
      rcases hi with rfl | rfl <;>
        simp only [movingLeft, movingRight, h1T, ↓reduceIte, if_neg B.kept_ne.symm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> linarith
    · obtain ⟨k1, k2, k3, k4⟩ := hends _ _ B.offset B.shape.old_lt
        (by rw [offset]; linarith) ((le_abs_self _).trans_lt B.abs_offset_lt)
      refine ⟨_, _, ?_, B.range_translateCurve_slid hη'.le,
        Or.inl (Or.inl ⟨by linarith, by linarith⟩), Or.inl (Or.inr ⟨by linarith, by linarith⟩), ?_⟩
      · linarith
      rcases hi with rfl | rfl <;>
        simp only [movingLeft, movingRight, h1T, ↓reduceIte, if_neg B.kept_ne.symm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> linarith
  have hsub := (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  have hsub' := (B.range_moving_subset 1 i).trans B.window_subset
  rw [hi'] at hst ⊢
  refine transverse_of_range_eq
    (isSmoothEmbedding_comp_roundCurve B.isDisc (B.movingLeft_spec 1 i).1 hsub')
    (isSmoothEmbedding_comp_roundCurve B.isDisc hab hsub)
    (B.isSmoothEmbedding_translateCurve hη' j) ?_ (fun u v huv =>
      transverse_comp_roundCurve B.isDisc (B.movingLeft_spec 1 i).1 hab hsub' hsub hne.1 hne.2.1
        hne.2.2.1 hne.2.2.2 huv) hst
  rw [hr, range_comp, range_roundCurve hab]

/-- The points of the cores where a translate crosses are off the slid family. -/
theorem band_zero_notMem_slid {θ : ℝ} (hθ : Real.cos θ = 0) (l m : Fin D.d) :
    B.band l (θ, 0) ∉ range (B.slidFamily m) := by
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  intro hmem
  by_cases hm : m = B.kept ∨ m = B.slid
  swap
  · rw [slidFamily, movingFamily, if_neg hm, B.isBandFamily.range_bandCurve, h1T, one_mul] at hmem
    obtain ⟨t, ht⟩ := hmem
    have ht' : |wave (1 / 8, 0) t| < 1 := (abs_wave_le _ t).trans_lt (by norm_num)
    obtain rfl := B.isBandFamily.eq_of_apply_eq m l (t, wave (1 / 8, 0) t) (θ, 0) ht' (by simp) ht
    obtain ⟨h0, k, hk⟩ :=
      (B.isBandFamily.isBand m).injective (t, wave (1 / 8, 0) t) (θ, 0) ht' (by simp) ht
    simp only [wave] at h0 hk
    have hsin : Real.sin t = 0 := by linarith
    have hc : Real.cos t = 0 := by
      rw [show t = θ + k * (2 * π) by linarith, Real.cos_add_int_mul_two_pi, hθ]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [slidFamily, movingFamily, if_pos hm, range_comp,
    range_roundCurve (B.movingLeft_spec 1 m).1] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  have hzW : z ∈ B.window := B.range_moving_subset 1 m (by
    rwa [range_roundCurve (B.movingLeft_spec 1 m).1])
  by_cases hl : l = B.kept ∨ l = B.slid
  swap
  · exact B.band_window l (not_or.1 hl).1 (not_or.1 hl).2 (θ, 0) (by simp) ⟨z, hzW, he⟩
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  -- the point over `x` on the circle of centre `(p + q) / 2`
  have key : ∀ p q x R : ℝ, p < q → 0 < R → R ^ 2 + ((p + q) / 2 - x) ^ 2 = ((q - p) / 2) ^ 2 →
      p ∈ B.shape.axis (8 * B.δ) → q ∈ B.shape.axis (8 * B.δ) →
      B.band l (θ, 0) = B.chart (roundPoint x R B.δ (θ, 0)) →
      (x - B.movingLeft 1 m) * (x - B.movingRight 1 m) + R ^ 2 = 0 := by
    intro p q x R hpq hR hsq hp hq hband
    have hρ : roundRadius R B.δ 0 = R := by simp [roundRadius, Real.sqrt_sq hR.le]
    have hon : roundPoint x R B.δ (θ, 0) ∈ roundCircle p q := by
      simp only [roundCircle, mem_ofPred_eq, roundForm_roundPoint, hρ, hθ]
      linear_combination hsq
    have hin : roundPoint x R B.δ (θ, 0) ∈ B.window :=
      B.range_roundCurve_subset_window hpq hp hq (by rwa [range_roundCurve hpq])
    rw [hband] at he
    have hze := B.isDisc.injOn (B.window_subset hzW) (B.window_subset hin) he
    rw [hze] at hz
    simp only [roundCircle, mem_ofPred_eq, roundForm_roundPoint, hρ, hθ] at hz
    linear_combination hz
  rcases hl with rfl | rfl
  · have hk := key _ _ ((B.shape.keptLeft + B.shape.keptRight) / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) B.shape.kept_lt (by linarith) (by ring)
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
      (by rw [B.band_kept, roundBand, heightClamp_of_abs_le (by simp)])
    rcases hm with rfl | rfl <;>
      simp only [movingLeft, movingRight, h1T, ↓reduceIte, if_neg B.kept_ne.symm] at hk <;>
      nlinarith [mul_pos hδ hδ]
  · have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 -
      B.offset ^ 2 by nlinarith [abs_nonneg B.offset, sq_abs B.offset, B.abs_offset_lt])
    have hR := sqrt_sq_sub_sq_pos B.abs_offset_lt
    set R := Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 - B.offset ^ 2) with hRd
    have hk := key _ _ ((B.shape.oldLeft + B.shape.oldRight) / 2 - B.offset) R B.shape.old_lt hR
      (by rw [sub_sub_cancel]; linarith) (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (by rw [B.band_slid, offsetBand, heightClamp_of_abs_le (by simp), ← hRd, hθ]; simp)
    have hx : (B.shape.oldLeft + B.shape.oldRight) / 2 - B.offset =
        B.shape.oldLeft + B.δ / 16 := by rw [offset]; ring
    rw [hx] at hk
    rcases hm with rfl | rfl <;>
      simp only [movingLeft, movingRight, h1T, ↓reduceIte, if_neg B.kept_ne.symm] at hk <;>
      nlinarith [mul_pos hR hR]

/-- **No point is on a core, a slid circle and a translate.** -/
theorem notMem_slid_of_mem_core_translate {η : ℝ} (hη : |η| < 1) (h0 : η ≠ 0) {x : D.Surface}
    {l l' : Fin D.d} (h : x ∈ range (B.coreCurve l)) (h' : x ∈ range (B.translateCurve η l'))
    (m : Fin D.d) : x ∉ range (B.slidFamily m) := by
  rw [translateCurve, B.isBandFamily.range_bandCurve] at h'
  rw [coreCurve, B.isBandFamily.range_bandCurve] at h
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, ht⟩ := h'
  obtain ⟨-, -, hw⟩ := B.isBandFamily.exists_eq_of_mem (by simpa using hη) (by simp)
    (show waveGraph B.band (0, η) l' t = waveGraph B.band 0 l s from ht)
  simp only [sub_zero, wave, zero_mul, zero_add, mul_eq_zero, h0, false_or] at hw
  simpa [wave] using B.band_zero_notMem_slid hw l m

end SlideBase

end FloerAnalysis.HS
