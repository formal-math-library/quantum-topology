/-
The angle and the scale of the chart about the rest of the core.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Strip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The chart about the rest of the core

The angle runs from the last sixteenth of the column once round the core to the first sixteenth,
four times as slowly as in the column at both ends; the scale is the secant of the column's angle
at both ends, so that there the chart is the column retracted into a quarter of the heights.

## Main definitions

* `DGGPR.Spanning.slideAngle`, `DGGPR.Spanning.slideScale`.

## Main results

* `DGGPR.Spanning.BandSurgery.coreSet_slide_G`, `DGGPR.Spanning.BandSurgery.coreSet_slide_a`:
  the angles of the two colours agree.
* `DGGPR.Spanning.cos_slideAngle_mul_lt_two`.
-/

open scoped Topology Real ContDiff
open Set Function Filter

noncomputable section

universe u

namespace DGGPR.Spanning

/-- The blend: zero up to `3 / 8`, one from `5 / 8`. -/
def slideBlend (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 3 / 2)

/-- The angle along the core of the chart about the rest of it. -/
def slideAngle (t : ℝ) : ℝ :=
  (1 - slideBlend t) * columnAngle (15 / 16 + t / 4) +
    slideBlend t * (columnAngle ((t - 3 / 4) / 4) + 2 * π)

/-- The scale of the chart about the rest of the core. -/
def slideScale (t : ℝ) : ℝ :=
  (1 - slideBlend t) / Real.cos (columnAngle (15 / 16 + t / 4)) +
    slideBlend t / Real.cos (columnAngle ((t - 3 / 4) / 4))

/-- The heights on which the chart about the rest of the core is defined. -/
def slideDomain : Set ℝ :=
  Ioo (-21 / 20) (41 / 20)

theorem slideBlend_eq_zero {t : ℝ} (ht : t ≤ 3 / 8) : slideBlend t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem slideBlend_eq_one {t : ℝ} (ht : 5 / 8 ≤ t) : slideBlend t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem slideBlend_mem (t : ℝ) : slideBlend t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem monotone_slideBlend : Monotone slideBlend := fun s t h =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_slideBlend : ContDiff ℝ ∞ slideBlend :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The two heights of the column stay where it is defined. -/
theorem slide_mem {t : ℝ} (ht : t ∈ slideDomain) :
    (15 / 16 + t / 4 : ℝ) ∈ Ioo (-2 : ℝ) 3 ∧ ((t - 3 / 4) / 4 : ℝ) ∈ Ioo (-2 : ℝ) 3 := by
  obtain ⟨h1, h2⟩ := ht
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem contDiff_slideAngle : ContDiff ℝ ∞ slideAngle := by
  have := contDiff_slideBlend
  unfold slideAngle columnAngle
  fun_prop

theorem contDiffOn_slideScale : ContDiffOn ℝ ∞ slideScale slideDomain := fun t ht => by
  have hb := contDiff_slideBlend.contDiffAt (x := t)
  have h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (fun s => Real.cos (columnAngle (f s))) t := fun f hf => by
    unfold columnAngle
    fun_prop
  exact (((contDiffAt_const.sub hb).div (h (fun s => 15 / 16 + s / 4) (by fun_prop))
    (cos_columnAngle_pos (slide_mem ht).1).ne').add
      (hb.div (h (fun s => (s - 3 / 4) / 4) (by fun_prop))
        (cos_columnAngle_pos (slide_mem ht).2).ne')).contDiffWithinAt

theorem slideScale_pos {t : ℝ} (ht : t ∈ slideDomain) : 0 < slideScale t := by
  have h1 := cos_columnAngle_pos (slide_mem ht).1
  have h2 := cos_columnAngle_pos (slide_mem ht).2
  obtain ⟨h0, h0'⟩ := slideBlend_mem t
  rcases h0.eq_or_lt with h | h
  · simp only [slideScale, ← h, sub_zero, zero_div, add_zero]
    positivity
  · have : 0 ≤ (1 - slideBlend t) / Real.cos (columnAngle (15 / 16 + t / 4)) :=
      div_nonneg (by linarith) h1.le
    have := div_pos h h2
    simp only [slideScale]
    linarith

/-- The angle increases with speed at least `π / 64`. -/
theorem slideAngle_eq (t : ℝ) :
    slideAngle t = columnAngle (15 / 16 + t / 4) +
      slideBlend t * (2 * π - 9 * π / 128) := by
  simp only [slideAngle, columnAngle]
  ring

theorem hasDerivAt_slideAngle (t : ℝ) : ∃ d > (0 : ℝ), HasDerivAt slideAngle d t := by
  have hb := (contDiff_slideBlend.differentiable (by simp) t).hasDerivAt
  have h0 : 0 ≤ deriv slideBlend t := monotone_slideBlend.deriv_nonneg
  have h := ((hasDerivAt_columnAngle _).comp t
    (((hasDerivAt_id t).div_const 4).const_add (15 / 16))).add
      (hb.mul_const (2 * π - 9 * π / 128))
  refine ⟨_, ?_, h.congr_of_eventuallyEq (Eventually.of_forall slideAngle_eq)⟩
  have : 0 < π / 16 * (1 / 4) := by positivity
  have := mul_nonneg h0 (show 0 ≤ 2 * π - 9 * π / 128 by linarith [Real.pi_pos])
  linarith

theorem strictMono_slideAngle : StrictMono slideAngle :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_slideAngle t
    rwa [h.deriv]

theorem slideAngle_low {t : ℝ} (ht : t ≤ 3 / 8) :
    slideAngle t = columnAngle (15 / 16 + t / 4) := by
  simp [slideAngle, slideBlend_eq_zero ht]

theorem slideAngle_high {t : ℝ} (ht : 5 / 8 ≤ t) :
    slideAngle t = columnAngle ((t - 3 / 4) / 4) + 2 * π := by
  simp [slideAngle, slideBlend_eq_one ht]

theorem slideAngle_sub_lt {s t : ℝ} (hs : s ∈ slideDomain) (ht : t ∈ slideDomain) :
    slideAngle s - slideAngle t < 2 * π := by
  have h1 := strictMono_slideAngle.monotone hs.2.le
  have h2 := strictMono_slideAngle.monotone ht.1.le
  rw [slideAngle_high (t := 41 / 20) (by norm_num)] at h1
  rw [slideAngle_low (t := -21 / 20) (by norm_num)] at h2
  simp only [columnAngle] at h1 h2
  linarith [Real.pi_pos]

/-- The verticals over the band are out of reach. -/
theorem cos_slideAngle_mul_lt_two {t : ℝ} (ht : t ∈ slideDomain) :
    Real.cos (slideAngle t) * slideScale t < 2 := by
  have h1 := cos_columnAngle_pos (slide_mem ht).1
  have h2 := cos_columnAngle_pos (slide_mem ht).2
  rcases le_or_gt t (3 / 8) with h | h
  · simp [slideAngle_low h, slideScale, slideBlend_eq_zero h, h1.ne']
  rcases le_or_gt (5 / 8) t with h' | h'
  · simp [slideAngle_high h', slideScale, slideBlend_eq_one h', h2.ne', Real.cos_add_two_pi]
  have hbound : ∀ z : ℝ, z ∈ Ioo (-2 : ℝ) (3 / 2) → 1 / Real.cos (columnAngle z) < 2 := by
    intro z hz
    have hlt : columnAngle z < π / 3 := by
      simp only [columnAngle]
      nlinarith [Real.pi_pos, hz.2]
    have hc : 1 / 2 < Real.cos (columnAngle z) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
        (columnAngle_mem ⟨hz.1, by linarith [hz.2]⟩).1.le (by linarith [Real.pi_pos]) hlt
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hρ : slideScale t < 2 := by
    have e1 := hbound (15 / 16 + t / 4) ⟨by linarith, by linarith⟩
    have e2 := hbound ((t - 3 / 4) / 4) ⟨by linarith, by linarith⟩
    obtain ⟨h0, h0'⟩ := slideBlend_mem t
    simp only [slideScale, div_eq_mul_inv, one_mul] at e1 e2 ⊢
    have := mul_le_mul_of_nonneg_left e1.le (sub_nonneg.2 h0')
    have := mul_le_mul_of_nonneg_left e2.le h0
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left e2 h3]
  calc Real.cos (slideAngle t) * slideScale t ≤ 1 * slideScale t :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) (slideScale_pos ht).le
    _ < 2 := by linarith

theorem continuous_slideAngle : Continuous slideAngle :=
  contDiff_slideAngle.continuous

/-- The middle half of the chart runs from the top of the column round to its bottom. -/
theorem image_slideAngle_middle :
    slideAngle '' Icc (1 / 4) (3 / 4) = Icc (columnAngle 1) (columnAngle 0 + 2 * π) := by
  rw [continuous_slideAngle.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (strictMono_slideAngle.monotone.monotoneOn _), slideAngle_low (by norm_num),
    slideAngle_high (by norm_num)]
  norm_num

/-- The lower end of the chart in the column. -/
theorem image_slideAngle_low :
    slideAngle '' Ioc (-1) 0 = columnAngle '' Ioc (11 / 16) (15 / 16) := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨15 / 16 + t / 4, ⟨by linarith, by linarith⟩, (slideAngle_low (by linarith)).symm⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨4 * (z - 15 / 16), ⟨by linarith, by linarith⟩, ?_⟩
    rw [slideAngle_low (by linarith)]
    ring_nf

/-- The upper end of the chart in the column, a full turn later. -/
theorem image_slideAngle_high :
    slideAngle '' Ico 1 2 = (fun θ => θ + 2 * π) '' (columnAngle '' Ico (1 / 16) (5 / 16)) := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, ⟨(t - 3 / 4) / 4, ⟨by linarith, by linarith⟩, rfl⟩,
      (slideAngle_high (by linarith)).symm⟩
  · rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨4 * z + 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩
    rw [slideAngle_high (by linarith)]
    ring_nf

theorem continuous_columnAngle : Continuous columnAngle := by
  unfold columnAngle
  fun_prop

theorem image_columnAngle_Icc (a b : ℝ) (h : a ≤ b) :
    columnAngle '' Icc a b = Icc (columnAngle a) (columnAngle b) :=
  continuous_columnAngle.continuousOn.image_Icc_of_monotoneOn h
    (strictMono_columnAngle.monotone.monotoneOn _)

theorem image_columnAngle_Ioo (a b : ℝ) :
    columnAngle '' Ioo a b = Ioo (columnAngle a) (columnAngle b) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨strictMono_columnAngle hz.1, strictMono_columnAngle hz.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(x - π / 4) * (16 / π) + 1 / 2, ⟨?_, ?_⟩, ?_⟩
    · exact strictMono_columnAngle.lt_iff_lt.1
        (h1.trans_eq (by simp [columnAngle]; field_simp; ring))
    · exact strictMono_columnAngle.lt_iff_lt.1 ((by simp [columnAngle]; field_simp; ring :
        columnAngle ((x - π / 4) * (16 / π) + 1 / 2) = x).trans_lt h2)
    · simp [columnAngle]; field_simp; ring

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The colour outside the two coupons covers the same angles in both charts. -/
theorem coreSet_slide_G :
    (B.coreSet univ \ B.coreSet (columnAngle '' Ioo (-1) 2)) ∪
        B.coreSet (columnAngle '' Ioc (-1) 0 ∪ columnAngle '' Ico 1 2) =
      B.coreSet (slideAngle '' Icc (1 / 4) (3 / 4)) := by
  have hpi := Real.pi_pos
  have e : Ioc (-1 : ℝ) 0 ∪ Ico 1 2 = Ioo (-1) 2 \ Ioo 0 1 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ico, Set.mem_sdiff, mem_Ioo, not_and, not_lt]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨⟨h1, by linarith⟩, fun h => absurd h (not_lt.2 h2)⟩,
        ⟨⟨by linarith, h2⟩, fun _ => h1⟩]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_or_gt x 0 with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h3 h, h2⟩]
  have hinj : InjOn (fun θ => B.coreMap (θ, 0, 0)) (columnAngle '' Ioo (-1) 2) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (B.coreMap_axis_eq_iff.1 h)
    simp only [columnAngle] at hn ⊢
    have h1 : (n : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : (-1 : ℝ) < n := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    norm_cast at h1 h2
    rw [show n = 0 by omega, Int.cast_zero, mul_zero] at hn
    linarith
  rw [← image_union, e, image_sdiff strictMono_columnAngle.injective, coreSet.eq_def (B := B)
    (T := _ \ _), hinj.image_sdiff_subset (image_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))),
    image_slideAngle_middle, ← B.coreSet_compl_Ioo
      (strictMono_columnAngle.monotone zero_le_one) (by simp only [columnAngle]; linarith),
    ← image_columnAngle_Ioo]
  exact sdiff_union_sdiff_cancel (image_mono (subset_univ _))
    (image_mono (image_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))))

/-- The colour between the two coupons covers the same angles in both charts. -/
theorem coreSet_slide_a :
    B.coreSet (columnAngle '' Icc (1 / 16) (15 / 16)) =
      B.coreSet (columnAngle '' Icc (5 / 16) (11 / 16)) ∪
        B.coreSet (slideAngle '' Ioc (-1) 0 ∪ slideAngle '' Ico 1 2) := by
  rw [B.coreSet_union, image_slideAngle_low, image_slideAngle_high, B.coreSet_add_two_pi,
    ← B.coreSet_union, ← B.coreSet_union, ← image_union, ← image_union]
  congr 2
  ext x
  simp only [mem_union, mem_Icc, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge x (5 / 16) with h | h
    · exact Or.inr (Or.inr ⟨h1, h⟩)
    rcases le_or_gt x (11 / 16) with h' | h'
    exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inl ⟨h', h2⟩)]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- The rest of the core and the chart about it cover the core. -/
theorem coreSet_slide_univ :
    B.coreSet (columnAngle '' Icc (5 / 16) (11 / 16)) ∪ B.coreSet (slideAngle '' Ioo (-1) 2) =
      B.coreSet univ := by
  have hpi := Real.pi_pos
  have hI : Ioo (slideAngle (-1)) (slideAngle 2) ⊆ slideAngle '' Ioo (-1) 2 :=
    intermediate_value_Ioo (by norm_num) continuous_slideAngle.continuousOn
  rw [slideAngle_low (by norm_num), slideAngle_high (by norm_num)] at hI
  refine Subset.antisymm (union_subset (image_mono (subset_univ _)) (image_mono (subset_univ _))) ?_
  rw [← B.coreSet_Ico (columnAngle (5 / 16)), image_columnAngle_Icc _ _ (by norm_num)]
  rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
  rcases le_or_gt θ (columnAngle (11 / 16)) with h | h
  · exact Or.inl (mem_image_of_mem _ ⟨h1, h⟩)
  · refine Or.inr (mem_image_of_mem _ (hI ⟨?_, ?_⟩)) <;> norm_num at h h2 ⊢ <;> linarith

end BandSurgery

end DGGPR.Spanning

end
