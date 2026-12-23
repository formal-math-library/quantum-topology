/-
The fold of a cap column onto half of a band times an interval, the axis onto a half circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFold.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The fold of a column

The column over a cap is read by the height `ζ` on the cap and the level `u ∈ [-1, 1]`; half of the
band of the loop times the interval by the distance `a ≥ 0` from the loop and the height `U`.  The
fold sends the two ends `u = ±1` over the cap, `0 ≤ ζ < 1`, to the vertical axis `a = 0`, is the
identity from `a = 1 / 4` on, and near the pole it is polar: `ζ` gives the radius and `u` the
angle `π u / 2`, so that the axis of the column becomes a half circle round the loop.

## Main definitions

* `DefectTQFT.FRS.CircleFold.fold r`: the fold.

## Main results

* `DefectTQFT.FRS.CircleFold.injOn_fold`, `DefectTQFT.FRS.CircleFold.exists_fold_eq`: a bijection
  off the pole onto the half band without the loop.
* `DefectTQFT.FRS.CircleFold.fold_eq_self`, `DefectTQFT.FRS.CircleFold.fold_eq_polar`: the two
  exact forms.
* `DefectTQFT.FRS.CircleFold.bijective_fderiv_fold`: regularity off the ends.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.CircleFold

/-- The relative height: `sin (π u / 2)`, moved towards `u` by the weight `η`. -/
def level (η u : ℝ) : ℝ :=
  sin (π * u / 2) + η * (u - sin (π * u / 2))

/-- The distance from the loop at the height `ζ` and the relative height `V`: at the ends `V = ±1`
the positive part of the band coordinate, at `V = 0` the profile `gap`. -/
def spread (r ζ V : ℝ) : ℝ :=
  gap r ζ * √(1 - V ^ 2) + ledge (band r ζ) (1 - V ^ 2) * (1 - √(1 - V ^ 2))

/-- The fold of a column: height and level to distance and height. -/
def fold (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (spread r p.1 (level (straight r p.1) p.2),
    rise p.1 * level (straight r p.1) p.2)

/-- The heights and levels of a column off the axis. -/
def column (r : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-r) 1 ×ˢ Icc (-1) 1

variable {r η u V : ℝ}

theorem level_zero (η : ℝ) : level η 0 = 0 := by simp [level]

theorem level_neg (η u : ℝ) : level η (-u) = -level η u := by
  simp only [level, mul_neg, neg_div, sin_neg]
  ring

theorem level_one (η : ℝ) : level η 1 = 1 := by simp [level]

theorem level_neg_one (η : ℝ) : level η (-1) = -1 := by rw [level_neg, level_one]

theorem level_one_weight (u : ℝ) : level 1 u = u := by simp [level]

theorem level_zero_weight (u : ℝ) : level 0 u = sin (π * u / 2) := by simp [level]

theorem strictMonoOn_level (hη : η ∈ Icc (0 : ℝ) 1) : StrictMonoOn (level η) (Icc (-1) 1) := by
  intro u hu u' hu' h
  have hsin : sin (π * u / 2) < sin (π * u' / 2) := by
    refine strictMonoOn_sin ?_ ?_ (by nlinarith [pi_pos])
    all_goals constructor <;> nlinarith [pi_pos, hu.1, hu.2, hu'.1, hu'.2]
  show sin (π * u / 2) + η * (u - sin (π * u / 2)) <
    sin (π * u' / 2) + η * (u' - sin (π * u' / 2))
  rcases hη.2.eq_or_lt with rfl | h1
  · linarith
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hsin), mul_nonneg hη.1 (sub_nonneg.2 h.le)]

theorem level_mem (hη : η ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1) :
    level η u ∈ Icc (-1 : ℝ) 1 :=
  ⟨level_neg_one η ▸ (strictMonoOn_level hη).monotoneOn (by norm_num) hu hu.1,
    level_one η ▸ (strictMonoOn_level hη).monotoneOn hu (by norm_num) hu.2⟩

theorem level_mem_Ioo (hη : η ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    level η u ∈ Ioo (-1 : ℝ) 1 :=
  ⟨level_neg_one η ▸ strictMonoOn_level hη (by norm_num) (Ioo_subset_Icc_self hu) hu.1,
    level_one η ▸ strictMonoOn_level hη (Ioo_subset_Icc_self hu) (by norm_num) hu.2⟩

theorem continuous_level : Continuous fun p : ℝ × ℝ => level p.1 p.2 := by
  unfold level
  fun_prop

theorem exists_level_eq (η : ℝ) (hV : V ∈ Icc (-1 : ℝ) 1) :
    ∃ u ∈ Icc (-1 : ℝ) 1, level η u = V :=
  intermediate_value_Icc (by norm_num)
    (continuous_level.comp (Continuous.prodMk_right η)).continuousOn
    (by simpa only [Function.comp_apply, level_one, level_neg_one] using hV)

theorem sqrt_one_sub_sq_le_one (V : ℝ) : √(1 - V ^ 2) ≤ 1 :=
  sqrt_le_one.2 (by linarith [sq_nonneg V])

theorem spread_nonneg {ζ : ℝ} (h : -1 ≤ ζ) (V : ℝ) : 0 ≤ spread r ζ V :=
  add_nonneg (mul_nonneg (gap_nonneg h) (sqrt_nonneg _))
    (mul_nonneg (ledge_nonneg _ _) (sub_nonneg.2 (sqrt_one_sub_sq_le_one V)))

theorem spread_zero (r ζ : ℝ) : spread r ζ 0 = gap r ζ := by simp [spread]

theorem spread_of_sq_eq_one {ζ : ℝ} (hV : V ^ 2 = 1) : spread r ζ V = max (band r ζ) 0 := by
  simp [spread, hV, ledge_zero_right]

theorem spread_of_nonneg {ζ : ℝ} (hr : 0 < r) (h : 0 ≤ ζ) (V : ℝ) :
    spread r ζ V = poleRadius ζ * √(1 - V ^ 2) := by
  rw [spread, ledge_of_nonpos (band_nonpos hr h), zero_mul, add_zero, gap_eq_poleRadius hr h]

theorem spread_eq_band {ζ : ℝ} (h : 1 / 4 ≤ band r ζ) (V : ℝ) : spread r ζ V = band r ζ := by
  rw [spread, gap_eq_band h, ledge_eq_self h (by linarith [sq_nonneg V])]
  ring

theorem continuous_spread (r : ℝ) : Continuous fun q : ℝ × ℝ => spread r q.1 q.2 := by
  have := continuous_gap r
  have hl : Continuous fun q : ℝ × ℝ => ledge (band r q.1) (1 - q.2 ^ 2) :=
    continuous_ledge.comp (((contDiff_band r).continuous.comp continuous_fst).prodMk (by fun_prop))
  unfold spread
  fun_prop

variable {p : ℝ × ℝ}

theorem fold_eq_self (hp : 1 / 4 ≤ band r p.1) (hr : 0 < r) : fold r p = (band r p.1, p.2) := by
  have h0 : p.1 ≤ 0 := le_of_not_gt fun h => by linarith [band_nonpos hr h.le]
  rw [fold, straight_eq_one hp, rise_eq_one h0, level_one_weight, spread_eq_band hp, one_mul]

theorem fold_eq_polar (hr : 0 < r) (hζ : 1 / 2 ≤ p.1) (hu : p.2 ∈ Icc (-1 : ℝ) 1) :
    fold r p = (poleRadius p.1 * cos (π * p.2 / 2), poleRadius p.1 * sin (π * p.2 / 2)) := by
  have hc : 0 ≤ cos (π * p.2 / 2) :=
    cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hu.1], by nlinarith [pi_pos, hu.2]⟩
  rw [fold, straight_eq_zero hr (by linarith), spread_of_nonneg hr (by linarith),
    rise_eq_poleRadius hζ, level_zero_weight, cos_eq_sqrt_one_sub_sin_sq
      (x := π * p.2 / 2) (by nlinarith [pi_pos, hu.1]) (by nlinarith [pi_pos, hu.2])]

theorem fold_snd_of_snd_eq_zero (h : p.2 = 0) : (fold r p).2 = 0 := by
  simp [fold, h, level_zero]

theorem abs_fold_snd_le (hp : p ∈ column r) :
    |(fold r p).2| ≤ rise p.1 := by
  have hV := abs_le.2 (level_mem (straight_mem r p.1) hp.2)
  show |rise p.1 * _| ≤ _
  rw [abs_mul, abs_of_pos (rise_pos hp.1.2)]
  exact mul_le_of_le_one_right (rise_pos hp.1.2).le hV

/-- The fold meets the top and the bottom exactly on those of the half band. -/
theorem abs_fold_snd_eq_one_iff (hr' : r ≤ 1) (hp : p ∈ column r) :
    |(fold r p).2| = 1 ↔ p.1 ≤ 0 ∧ |p.2| = 1 := by
  have hV := level_mem (straight_mem r p.1) hp.2
  refine ⟨fun h => ⟨le_of_not_gt fun h0 => ?_, le_antisymm (abs_le.2 hp.2)
    (le_of_not_gt fun h1 => ?_)⟩, fun ⟨h0, h1⟩ => ?_⟩
  · have := rise_strictAntiOn (left_mem_Icc.2 zero_le_one) ⟨h0.le, hp.1.2.le⟩ h0
    rw [rise_eq_one le_rfl] at this
    linarith [abs_fold_snd_le hp]
  · have h2 : |level (straight r p.1) p.2| < 1 :=
      abs_lt.2 (level_mem_Ioo (straight_mem r p.1) (abs_lt.1 h1))
    have h3 := rise_le_one (show -1 ≤ p.1 by linarith [hp.1.1])
    have : |(fold r p).2| < 1 := by
      show |rise p.1 * _| < 1
      rw [abs_mul, abs_of_pos (rise_pos hp.1.2)]
      nlinarith [rise_pos hp.1.2, abs_nonneg (level (straight r p.1) p.2)]
    linarith
  · show |rise p.1 * _| = 1
    rcases (abs_eq (zero_le_one (α := ℝ))).1 h1 with e | e <;>
      simp [e, rise_eq_one h0, level_one, level_neg_one]

theorem fold_fst_nonneg (hr' : r ≤ 1) (hp : p ∈ column r) : 0 ≤ (fold r p).1 :=
  spread_nonneg (by linarith [hp.1.1]) _

/-- The distance is zero exactly at the ends over the cap. -/
theorem fold_fst_eq_zero_iff (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ column r) :
    (fold r p).1 = 0 ↔ 0 ≤ p.1 ∧ |p.2| = 1 := by
  have hlev : |p.2| = 1 → (level (straight r p.1) p.2) ^ 2 = 1 := fun h => by
    rcases (abs_eq (zero_le_one (α := ℝ))).1 h with e | e <;> simp [e, level_one, level_neg_one]
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · have hg := gap_pos (r := r) (show -1 ≤ p.1 by linarith [hp.1.1]) hp.1.2
    have h1 : |p.2| = 1 := le_antisymm (abs_le.2 hp.2) (le_of_not_gt fun h1 => by
      have hV := level_mem_Ioo (straight_mem r p.1) (abs_lt.1 h1)
      have := mul_pos hg (sqrt_pos.2 (show 0 < 1 - level (straight r p.1) p.2 ^ 2 by
        nlinarith [hV.1, hV.2]))
      have := mul_nonneg (ledge_nonneg (band r p.1) (1 - level (straight r p.1) p.2 ^ 2))
        (sub_nonneg.2 (sqrt_one_sub_sq_le_one (level (straight r p.1) p.2)))
      simp only [fold, spread] at h
      linarith)
    refine ⟨le_of_not_gt fun h0 => ?_, h1⟩
    have : max (band r p.1) 0 = 0 := (spread_of_sq_eq_one (hlev h1)).symm.trans h
    linarith [band_pos hr h0, le_max_left (band r p.1) 0]
  · show spread r p.1 _ = 0
    rw [spread_of_sq_eq_one (hlev h1), max_eq_right (band_nonpos hr h0)]

/-- At the top and the bottom the fold is the band coordinate. -/
theorem fold_of_abs_snd_eq_one (hr : 0 < r) (h0 : p.1 ≤ 0) (h1 : |p.2| = 1) :
    fold r p = (band r p.1, p.2) := by
  have hlev : level (straight r p.1) p.2 = p.2 := by
    rcases (abs_eq (zero_le_one (α := ℝ))).1 h1 with e | e <;> simp [e, level_one, level_neg_one]
  have hx : 0 ≤ band r p.1 := div_nonneg (by linarith) hr.le
  rw [fold, hlev, rise_eq_one h0, one_mul,
    spread_of_sq_eq_one ((sq_abs p.2).symm.trans (by rw [h1, one_pow])), max_eq_left hx]

theorem fold_ne_zero (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ column r) : fold r p ≠ 0 := by
  intro h
  obtain ⟨-, h1⟩ := (fold_fst_eq_zero_iff hr hr' hp).1 (congrArg Prod.fst h)
  have h2 := (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left (rise_pos hp.1.2).ne'
  rcases (abs_eq (zero_le_one (α := ℝ))).1 h1 with e | e <;>
    simp [e, level_one, level_neg_one] at h2

/-- The fold stays in the band. -/
theorem fold_fst_lt_two (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ column r) : (fold r p).1 < 2 := by
  have h1 : -1 ≤ p.1 := by linarith [hp.1.1]
  have h2 : band r p.1 < 2 :=
    (div_lt_iff₀ hr).2 (by linarith [hp.1.1])
  have h3 := poleRadius_lt h1
  have h4 := smoothTransition.nonneg (8 * band r p.1 - 1)
  have h5 := smoothTransition.le_one (8 * band r p.1 - 1)
  have hg : gap r p.1 < 2 := by
    unfold gap
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (show 0 ≤ 2 - poleRadius p.1 by linarith),
      mul_nonneg h4 (sub_nonneg.2 h2.le)]
  have hS : ledge (band r p.1) (1 - level (straight r p.1) p.2 ^ 2) < 2 :=
    (ledge_le _ _).trans_lt (max_lt h2 two_pos)
  have hQ := sqrt_one_sub_sq_le_one (level (straight r p.1) p.2)
  show spread r p.1 _ < 2
  unfold spread
  nlinarith [mul_nonneg (sqrt_nonneg (1 - level (straight r p.1) p.2 ^ 2)) (sub_nonneg.2 hg.le),
    mul_nonneg (sub_nonneg.2 hQ) (sub_nonneg.2 hS.le)]

/-- At one height of the image the distance falls as the cap height grows. -/
theorem spread_lt_spread (hr : 0 < r) {ζ ζ' W W' : ℝ} (h : ζ < ζ') (hζ : -1 ≤ ζ) (hζ' : ζ' ≤ 1)
    (hW : W ^ 2 ≤ W' ^ 2) (hW0 : ζ' ≤ 0 → W ^ 2 = W' ^ 2) (hW' : W' ^ 2 ≤ 1)
    (hpos : 0 < spread r ζ' W') : spread r ζ' W' < spread r ζ W := by
  have hg := gap_strictAntiOn hr ⟨hζ, h.le.trans hζ'⟩ ⟨hζ.trans h.le, hζ'⟩ h
  have h1 : √(1 - W' ^ 2) ≤ √(1 - W ^ 2) := sqrt_le_sqrt (by linarith)
  rcases le_or_gt ζ' 0 with h0 | h0
  · have hS : ledge (band r ζ') (1 - W' ^ 2) ≤ ledge (band r ζ) (1 - W ^ 2) := by
      rw [hW0 h0]
      exact ledge_mono (by linarith) (band_strictAnti hr h).le
    rcases (sqrt_nonneg (1 - W' ^ 2)).eq_or_lt with hq | hq
    · have hw : W' ^ 2 = 1 := by
        have := (sqrt_eq_zero (by linarith)).1 hq.symm
        linarith
      rw [spread_of_sq_eq_one hw] at hpos ⊢
      rw [spread_of_sq_eq_one ((hW0 h0).trans hw)]
      rcases lt_max_iff.1 hpos with hb | hb
      · exact (max_lt ((band_strictAnti hr h)) (hb.trans (band_strictAnti hr h))).trans_le
          (le_max_left _ _)
      · exact absurd hb (lt_irrefl _)
    · unfold spread
      rw [hW0 h0] at hS ⊢
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hg hq)
        (mul_le_mul_of_nonneg_right hS (sub_nonneg.2 (sqrt_one_sub_sq_le_one W')))
  · rw [spread_of_nonneg hr h0.le] at hpos ⊢
    rw [← gap_eq_poleRadius hr h0.le] at hpos ⊢
    calc gap r ζ' * √(1 - W' ^ 2) < gap r ζ * √(1 - W' ^ 2) :=
          mul_lt_mul_of_pos_right hg (pos_of_mul_pos_right hpos (gap_nonneg (hζ.trans h.le)))
      _ ≤ gap r ζ * √(1 - W ^ 2) := mul_le_mul_of_nonneg_left h1 (gap_nonneg hζ)
      _ ≤ spread r ζ W := le_add_of_nonneg_right
          (mul_nonneg (ledge_nonneg _ _) (sub_nonneg.2 (sqrt_one_sub_sq_le_one W)))

/-- **The fold is injective off the pole.** -/
theorem injOn_fold (hr : 0 < r) (hr' : r ≤ 1) : InjOn (fold r) (column r) := by
  intro p hp p' hp' he
  have key : ∀ {p p' : ℝ × ℝ}, p ∈ column r → p' ∈ column r → fold r p = fold r p' →
      p.1 < p'.1 → False := by
    intro p p' hp hp' he h
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    have h1 : -1 ≤ p.1 := by linarith [hp.1.1]
    rcases (fold_fst_nonneg hr' hp').eq_or_lt with h0 | h0
    · obtain ⟨hζ, hu⟩ := (fold_fst_eq_zero_iff hr hr' hp').1 h0.symm
      obtain ⟨hζ0, hu0⟩ := (fold_fst_eq_zero_iff hr hr' hp).1 (he1.trans h0.symm)
      have := rise_strictAntiOn ⟨hζ0, hp.1.2.le⟩ ⟨hζ, hp'.1.2.le⟩ h
      have e : rise p.1 = rise p'.1 := by
        have := congrArg abs he2
        rcases (abs_eq (zero_le_one (α := ℝ))).1 hu with e | e <;>
          rcases (abs_eq (zero_le_one (α := ℝ))).1 hu0 with e' | e' <;>
          simpa [fold, e, e', level_one, level_neg_one, abs_mul, abs_of_pos (rise_pos hp.1.2),
            abs_of_pos (rise_pos hp'.1.2)] using this
      linarith
    · have hm := rise_antitone h1 h.le hp'.1.2.le
      have hm0 := rise_pos hp'.1.2
      set V := level (straight r p.1) p.2
      set V' := level (straight r p'.1) p'.2
      have hV : V ^ 2 ≤ V' ^ 2 := by
        have e : |rise p.1 * V| = |rise p'.1 * V'| := congrArg abs he2
        rw [abs_mul, abs_mul, abs_of_pos hm0, abs_of_pos (rise_pos hp.1.2)] at e
        refine sq_le_sq.2 ?_
        nlinarith [abs_nonneg V, abs_nonneg V']
      have hV0 : p'.1 ≤ 0 → V ^ 2 = V' ^ 2 := fun h0 => by
        have e : rise p.1 * V = rise p'.1 * V' := he2
        rw [rise_eq_one h0, rise_eq_one (h.le.trans h0), one_mul, one_mul] at e
        rw [e]
      have hV1 : V' ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
        (abs_le.2 (level_mem (straight_mem r p'.1) hp'.2))
      exact (spread_lt_spread hr h h1 hp'.1.2.le hV hV0 hV1 h0).ne he1.symm
  rcases lt_trichotomy p.1 p'.1 with h | h | h
  · exact (key hp hp' he h).elim
  · refine Prod.ext h ((strictMonoOn_level (straight_mem r p.1)).injOn hp.2 hp'.2 ?_)
    have := congrArg Prod.snd he
    simp only [fold] at this
    rw [← h] at this
    exact mul_left_cancel₀ (rise_pos hp.1.2).ne' this
  · exact (key hp' hp he.symm h).elim

/-- **The fold is onto the half band without the loop.** -/
theorem exists_fold_eq (hr : 0 < r) (hr' : r ≤ 1) {a U : ℝ} (ha : a ∈ Ico (0 : ℝ) 2)
    (hU : U ∈ Icc (-1 : ℝ) 1) (hne : (a, U) ≠ 0) : ∃ p ∈ column r, fold r p = (a, U) := by
  -- the height at which `U` is an end
  obtain ⟨ζ₁, hζ₁, hrise⟩ : ∃ ζ₁ ∈ Icc (0 : ℝ) 1, rise ζ₁ = |U| :=
    intermediate_value_Icc' zero_le_one continuous_rise.continuousOn
      (by rw [rise_one, rise_eq_one le_rfl]; exact ⟨abs_nonneg U, abs_le.2 hU⟩)
  set ζ₀ := -(r * max a (1 / 4)) / 2 with hζ₀
  have hband : band r ζ₀ = max a (1 / 4) := by rw [band, hζ₀]; field_simp
  have hmax := le_max_right a (1 / 4 : ℝ)
  have hmax2 : max a (1 / 4) < 2 := max_lt ha.2 (by norm_num)
  have hζ₀mem : -r < ζ₀ ∧ ζ₀ < 0 := by
    constructor <;> rw [hζ₀] <;> nlinarith
  -- the distance over the heights at which `U` occurs
  set F : ℝ → ℝ := fun ζ => spread r ζ (U / rise ζ) with hF
  have hF0 : a ≤ F ζ₀ := by
    rw [hF]
    simp only [spread_eq_band (hband.ge.trans' hmax), hband]
    exact le_max_left _ _
  obtain ⟨ζ, hζ, hFζ, hle⟩ : ∃ ζ ∈ Ioo (-r) 1, F ζ = a ∧ |U| ≤ rise ζ := by
    rcases eq_or_ne U 0 with rfl | hU0
    · have hapos : 0 < a := ha.1.lt_of_ne fun h => hne (by rw [← h]; rfl)
      have hF' : ∀ ζ, F ζ = gap r ζ := fun ζ => by simp [hF, spread_zero]
      obtain ⟨ζ, hζ, hg⟩ : ∃ ζ ∈ Icc ζ₀ 1, gap r ζ = a :=
        intermediate_value_Icc' (by linarith) (continuous_gap r).continuousOn
          (by rw [gap_one hr, ← hF']; exact ⟨ha.1, hF0⟩)
      have h1 : ζ < 1 := hζ.2.lt_of_ne fun h => by rw [h, gap_one hr] at hg; linarith
      refine ⟨ζ, ⟨by linarith [hζ.1], h1⟩, (hF' ζ).trans hg, ?_⟩
      simpa using (rise_pos h1).le
    · have hζ₁1 : ζ₁ < 1 := hζ₁.2.lt_of_ne fun h => hU0 (by
        rw [h, rise_one] at hrise; exact abs_eq_zero.1 hrise.symm)
      have hend : F ζ₁ = 0 := by
        have h1 : (U / rise ζ₁) ^ 2 = 1 := by
          rw [hrise, div_pow, sq_abs, div_self (pow_ne_zero _ hU0)]
        simp [hF, spread_of_sq_eq_one h1, band_nonpos hr hζ₁.1]
      have hq : ContinuousOn (fun ζ => U / rise ζ) (Icc ζ₀ ζ₁) :=
        continuousOn_const.div continuous_rise.continuousOn fun ζ hζ =>
          (rise_pos (hζ.2.trans_lt hζ₁1)).ne'
      have hc : ContinuousOn F (Icc ζ₀ ζ₁) :=
        Continuous.comp_continuousOn (g := fun q : ℝ × ℝ => spread r q.1 q.2)
          (f := fun ζ => (ζ, U / rise ζ)) (continuous_spread r) (continuousOn_id.prodMk hq)
      obtain ⟨ζ, hζ, hg⟩ : ∃ ζ ∈ Icc ζ₀ ζ₁, F ζ = a :=
        intermediate_value_Icc' (by linarith [hζ₁.1]) hc (by rw [hend]; exact ⟨ha.1, hF0⟩)
      exact ⟨ζ, ⟨by linarith [hζ.1], hζ.2.trans_lt hζ₁1⟩, hg,
        hrise ▸ rise_antitone (by linarith [hζ.1]) hζ.2 hζ₁.2⟩
  have hm := rise_pos hζ.2
  obtain ⟨u, hu, hlev⟩ := exists_level_eq (straight r ζ) (V := U / rise ζ) (abs_le.1 (by
    rw [abs_div, abs_of_pos hm]; exact (div_le_one hm).2 hle))
  refine ⟨(ζ, u), ⟨hζ, hu⟩, ?_⟩
  simp only [fold, hlev]
  exact Prod.ext hFζ (mul_div_cancel₀ U hm.ne')

theorem continuous_fold (r : ℝ) : Continuous (fold r) := by
  have hV : Continuous fun p : ℝ × ℝ => level (straight r p.1) p.2 :=
    continuous_level.comp (((continuous_straight r).comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_spread r).comp (continuous_fst.prodMk hV)).prodMk
      ((continuous_rise.comp continuous_fst).mul hV)

/-- The two steps of the fold. -/
theorem fold_eq_comp (r : ℝ) : fold r =
    (fun q : ℝ × ℝ => (spread r q.1 q.2, rise q.1 * q.2)) ∘
      fun p => (p.1, level (straight r p.1) p.2) :=
  rfl

theorem contDiffAt_fold (hζ : p.1 < 1) (hu : p.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fold r) p := by
  have hη : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => straight r q.1) p :=
    (contDiff_straight r).contDiffAt.comp p contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sin (π * q.2 / 2)) p := by fun_prop
  have hV : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => level (straight r q.1) q.2) p :=
    hs.add (hη.mul (contDiffAt_snd.sub hs))
  have hlt := level_mem_Ioo (straight_mem r p.1) hu
  have hw : 0 < 1 - level (straight r p.1) p.2 ^ 2 := by nlinarith [hlt.1, hlt.2]
  have hQ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(1 - level (straight r q.1) q.2 ^ 2)) p :=
    (contDiffAt_const.sub (hV.pow 2)).sqrt hw.ne'
  have hL : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => ledge (band r q.1) (1 - level (straight r q.1) q.2 ^ 2)) p :=
    ContDiffAt.comp (g := fun y : ℝ × ℝ => ledge y.1 y.2)
      (f := fun q : ℝ × ℝ => (band r q.1, 1 - level (straight r q.1) q.2 ^ 2)) p
      (contDiffAt_ledge hw)
      (((contDiff_band r).contDiffAt.comp p contDiffAt_fst).prodMk
        (contDiffAt_const.sub (hV.pow 2)))
  exact ((((contDiffAt_gap r hζ).comp p contDiffAt_fst).mul hQ).add
    (hL.mul (contDiffAt_const.sub hQ))).prodMk
      (((contDiffAt_rise hζ).comp p contDiffAt_fst).mul hV)

/-- **Off the ends and the pole the fold is regular.** -/
theorem bijective_fderiv_fold (hr : 0 < r) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    Function.Bijective (fderiv ℝ (fold r) p) := by
  obtain ⟨hζ, hu⟩ := hp
  set η := straight r p.1 with hη
  set V := level η p.2 with hVdef
  have hηm := straight_mem r p.1
  have hVm : V ∈ Ioo (-1 : ℝ) 1 := level_mem_Ioo hηm hu
  set Q := √(1 - V ^ 2) with hQdef
  have hQ : 0 < Q := sqrt_pos.2 (by nlinarith [hVm.1, hVm.2])
  have hQ1 : Q ≤ 1 := sqrt_le_one.2 (by linarith [sq_nonneg V])
  -- the derivatives of the profiles
  have dg := ((contDiffAt_gap r hζ.2).differentiableAt (by simp)).hasDerivAt
  have dm := ((contDiffAt_rise hζ.2).differentiableAt (by simp)).hasDerivAt
  have dη := ((contDiff_straight r).differentiable (by simp) p.1).hasDerivAt
  have hg1 := deriv_gap_neg hr hζ.1 hζ.2
  have hm1 := deriv_rise_nonpos hζ.1 hζ.2
  have hη1 := deriv_straight_nonpos hr p.1
  set g₁ := deriv (gap r) p.1
  set m₁ := deriv rise p.1
  set η₁ := deriv (straight r) p.1
  let F₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let F₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' p.1 →
      HasFDerivAt (fun q : ℝ × ℝ => f q.1) (f' • F₁) p := fun {f f'} hf =>
    (hf.comp_hasFDerivAt p hasFDerivAt_fst).congr_fderiv rfl
  -- the first step
  set c := π / 2 * cos (π * p.2 / 2) with hc
  have hsin : HasDerivAt (fun y => sin (π * y / 2)) c p.2 := by
    have := ((hasDerivAt_id p.2).const_mul π).div_const 2 |>.sin
    simp only [id_eq, mul_one] at this
    rw [hc, mul_comm]
    exact this
  have hsin' : HasFDerivAt (fun q : ℝ × ℝ => sin (π * q.2 / 2)) (c • F₂) p :=
    hsin.comp_hasFDerivAt p hasFDerivAt_snd
  have hlev : HasFDerivAt (fun q : ℝ × ℝ => level (straight r q.1) q.2) _ p :=
    hsin'.add ((h₁ dη).mul (hasFDerivAt_snd.sub hsin'))
  have hfirst : HasFDerivAt (fun q : ℝ × ℝ => (q.1, level (straight r q.1) q.2)) _ p :=
    (hasFDerivAt_fst (p := p)).prodMk hlev
  -- the second step
  have hsq : HasFDerivAt (fun q : ℝ × ℝ => √(1 - q.2 ^ 2)) ((-V / Q) • F₂) (p.1, V) := by
    have h0 : HasDerivAt (fun y => √(1 - y ^ 2)) (-V / Q) V := by
      convert ((hasDerivAt_pow 2 V).const_sub 1).sqrt (by nlinarith [hVm.1, hVm.2]) using 1
      rw [← hQdef]
      push_cast
      field_simp
    exact h0.comp_hasFDerivAt (f := Prod.snd) (p.1, V) hasFDerivAt_snd
  have h₂ : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' p.1 →
      HasFDerivAt (fun q : ℝ × ℝ => f q.1) (f' • F₁) (p.1, V) := fun {f f'} hf =>
    hf.comp_hasFDerivAt (p.1, V) hasFDerivAt_fst
  have hband : HasDerivAt (band r) (-2 / r) p.1 := by
    have h0 := ((hasDerivAt_id p.1).const_mul (-2 : ℝ)).div_const r
    rw [mul_one] at h0
    exact h0
  have hw : 0 < 1 - V ^ 2 := by nlinarith [hVm.1, hVm.2]
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (fun y : ℝ × ℝ => ledge y.1 y.2) L (band r p.1, 1 - V ^ 2) :=
    ⟨_, ((contDiffAt_ledge (q := (band r p.1, 1 - V ^ 2)) hw).differentiableAt
      (by simp)).hasFDerivAt⟩
  have hl₁ : 0 ≤ L (1, 0) := by
    refine (HasDerivAt.nonneg_of_monotone (g := fun x => ledge x (1 - V ^ 2)) (x := band r p.1) ?_
      fun x x' hx => ledge_mono hw.le hx)
    have h : HasDerivAt (fun x : ℝ => (x, 1 - V ^ 2)) (1, 0) (band r p.1) :=
      (hasDerivAt_id (band r p.1)).prodMk (hasDerivAt_const (band r p.1) (1 - V ^ 2))
    exact HasFDerivAt.comp_hasDerivAt (l := fun y : ℝ × ℝ => ledge y.1 y.2)
      (f := fun x : ℝ => (x, 1 - V ^ 2)) (band r p.1) hL h
  have hlin : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := fun a b => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hS : HasFDerivAt (fun q : ℝ × ℝ => ledge (band r q.1) (1 - q.2 ^ 2))
      ((-2 / r * L (1, 0)) • F₁ + (-(2 * V) * L (0, 1)) • F₂) (p.1, V) := by
    have h := HasFDerivAt.comp (f := fun q : ℝ × ℝ => (band r q.1, 1 - q.2 ^ 2)) (p.1, V) hL
      ((h₂ hband).prodMk (((hasDerivAt_pow 2 V).const_sub 1).comp_hasFDerivAt (f := Prod.snd)
        (p.1, V) hasFDerivAt_snd))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    show L (_, _) = _
    rw [hlin]
    simp [F₁, F₂]
    ring
  have hsecond : HasFDerivAt
      (fun q : ℝ × ℝ => (spread r q.1 q.2, rise q.1 * q.2)) _ (p.1, V) :=
    (((h₂ dg).mul hsq).add (hS.mul (hsq.const_sub 1))).prodMk ((h₂ dm).mul hasFDerivAt_snd)
  have hD := HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, level (straight r q.1) q.2)) p hsecond
    hfirst
  rw [← fold_eq_comp r] at hD
  rw [hD.fderiv]
  have hg : 0 < gap r p.1 := gap_pos hζ.1.le hζ.2
  have hm : 0 < rise p.1 := rise_pos hζ.2
  set S := ledge (band r p.1) (1 - V ^ 2) with hSdef
  set A := g₁ * Q + -2 / r * L (1, 0) * (1 - Q) with hA
  set B := gap r p.1 * (-V / Q) + (-(2 * V) * L (0, 1) * (1 - Q) + S * (V / Q)) with hB
  have hA0 : A < 0 := by
    have h1 : -2 / r * L (1, 0) * (1 - Q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_neg_of_neg_of_pos (by norm_num) hr).le hl₁)
      (sub_nonneg.2 hQ1)
    linarith [mul_neg_of_neg_of_pos hg1 hQ]
  -- the height is rigid below the equator, and above it the ledge is flat
  have hBV : 0 ≤ m₁ * V * B := by
    rcases le_or_gt p.1 0 with h0 | h0
    · have : m₁ = 0 := IsLocalMax.deriv_eq_zero (by
        filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with y hy
        rw [rise_eq_one h0]
        exact rise_le_one hy.1.le)
      simp [this]
    · have hb : band r p.1 < 0 := div_neg_of_neg_of_pos (by linarith) hr
      have hL0 : L = 0 := hL.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq (by
        filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const
          (show ((band r p.1, 1 - V ^ 2) : ℝ × ℝ).1 < 0 from hb)] with y hy
        exact ledge_of_nonpos hy.le _))
      have h1 : 0 ≤ gap r p.1 * (V ^ 2 / Q) :=
        mul_nonneg hg.le (div_nonneg (sq_nonneg V) hQ.le)
      have h2 : m₁ * V * B = -m₁ * (gap r p.1 * (V ^ 2 / Q)) := by
        rw [hB, hSdef, ledge_of_nonpos hb.le, hL0, zero_apply]
        ring
      rw [h2]
      exact mul_nonneg (neg_nonneg.2 hm1) h1
  set c₂ := c + η * (1 - c) with hc₂
  have hc₂0 : 0 < c₂ := by
    have : 0 < c := mul_pos (by positivity) (cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hu.1], by nlinarith [pi_pos, hu.2]⟩)
    rcases hηm.2.eq_or_lt with h | h
    · rw [hc₂, show η = 1 from h]; linarith
    · nlinarith [hηm.1, mul_pos (sub_pos.2 h) this]
  suffices h : Function.Injective _ from
    ⟨h, LinearMap.surjective_of_injective (f := (_ : ℝ × ℝ →L[ℝ] ℝ × ℝ).toLinearMap) h⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.add_apply, _root_.smul_apply, _root_.neg_apply,
    _root_.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, F₁, F₂, Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [← hQdef] at h1
  set w := c * x.2 + (η * (x.2 - c * x.2) + (p.2 - sin (π * p.2 / 2)) * (η₁ * x.1)) with hw
  have e1 : A * x.1 + B * w = 0 := by
    rw [hA, hB]
    linear_combination h1
  have e2 : m₁ * V * x.1 + rise p.1 * w = 0 := by linear_combination h2
  have hdet : A * rise p.1 - B * (m₁ * V) < 0 := by nlinarith [mul_neg_of_neg_of_pos hA0 hm]
  have hx1 : x.1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (A * rise p.1 - B * (m₁ * V)) * x.1 = 0)).resolve_left hdet.ne
    linear_combination rise p.1 * e1 - B * e2
  have hw0 : w = 0 := by
    rw [hx1, mul_zero, zero_add] at e2
    exact (mul_eq_zero.1 e2).resolve_left hm.ne'
  refine Prod.ext hx1 ((mul_eq_zero.1 (?_ : c₂ * x.2 = 0)).resolve_left hc₂0.ne')
  rw [hw, hx1] at hw0
  rw [hc₂]
  linear_combination hw0

end DefectTQFT.FRS.CircleFold

end
