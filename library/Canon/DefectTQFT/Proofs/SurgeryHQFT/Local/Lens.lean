/-
The model tetrahedron as a lens over a square.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Model
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The model tetrahedron as a lens

Over the square `|x| + |y| < 1` the model tetrahedron is the region between its two lower and its
two upper faces.  The lens height of a point is `0` on the lower faces and `1` on the upper ones,
increases along each vertical, is `z / 2 + 1 / 2` near the coupon and half the vertical depth near
the barycentres of the faces, and is smooth along the piece of the dual graph.  So a change of
diagonals of a square is a cobordism between two flat copies of the square, with upright coupon
and legs that go monotonically up and down.

## Main definitions

* `DefectTQFT.DualModel.lensHeight`: the height.

## Main results

* `DefectTQFT.DualModel.strictMonoOn_lensHeight`, `DefectTQFT.DualModel.exists_lensHeight_eq`:
  each vertical goes bijectively onto `[0, 1]`.
* `DefectTQFT.DualModel.contDiffAt_lensHeight_leg`, `contDiffAt_lensHeight_square`: smoothness
  along the piece.
* `DefectTQFT.DualModel.lensHeight_square`: the coupon stays upright.
* `DefectTQFT.DualModel.lensHeight_eventuallyEq_face`: the height near the faces.
* `DefectTQFT.DualModel.strictMonoOn_lensHeight_leg`: the legs are monotone.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.DualModel

/-- The height of the upper faces over a point of the square. -/
def upperFace (x : ℝ) : ℝ :=
  1 - 2 * |x|

/-- The height of the lower faces over a point of the square. -/
def lowerFace (y : ℝ) : ℝ :=
  2 * |y| - 1

/-- The weight of the core of the square: `1` up to `|x| + |y| = 9 / 20`, `0` from `1 / 2` on. -/
def coreWeight (x y : ℝ) : ℝ :=
  max 0 (min 1 (10 - 20 * (|x| + |y|)))

/-- The middle height over a point of the square: `0` over the core. -/
def middle (x y : ℝ) : ℝ :=
  (1 - coreWeight x y) * ((upperFace x + lowerFace y) / 2)

/-- The width of the band in which the height is linear. -/
def band (D : ℝ) : ℝ :=
  min (1 / 16) (D / 5)

/-- The profile of the height from a face to the middle: from `0` at depth `0` to `1 / 2` at the
depth `D`, of slope `1 / 2` near both ends. -/
def profile (s D : ℝ) : ℝ :=
  s / 2 + (1 - D) / 2 * Real.smoothTransition ((s - band D) / (D - 2 * band D))

/-- The height of a point of the model tetrahedron in the lens. -/
def lensHeight (p : ℝ × ℝ × ℝ) : ℝ :=
  if middle p.1 p.2.1 ≤ p.2.2 then
    1 - profile (upperFace p.1 - p.2.2) (upperFace p.1 - middle p.1 p.2.1)
  else profile (p.2.2 - lowerFace p.2.1) (middle p.1 p.2.1 - lowerFace p.2.1)

theorem band_pos {D : ℝ} (hD : 0 < D) : 0 < band D :=
  lt_min (by norm_num) (by linarith)

theorem band_gap {D : ℝ} (hD : 0 < D) : 0 < D - 2 * band D := by
  linarith [min_le_right (1 / 16 : ℝ) (D / 5), show band D ≤ D / 5 from min_le_right _ _]

theorem profile_of_le {s D : ℝ} (hD : 0 < D) (h : s ≤ band D) : profile s D = s / 2 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (band_gap hD).le)]
  ring

theorem profile_of_ge {s D : ℝ} (hD : 0 < D) (h : D - band D ≤ s) :
    profile s D = 1 / 2 - (D - s) / 2 := by
  rw [profile, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (band_gap hD)).2 (by linarith))]
  ring

theorem profile_zero {D : ℝ} (hD : 0 < D) : profile 0 D = 0 := by
  rw [profile_of_le hD (band_pos hD).le]
  simp

theorem profile_self {D : ℝ} (hD : 0 < D) : profile D D = 1 / 2 := by
  rw [profile_of_ge hD (by linarith [band_pos hD])]
  simp

theorem strictMono_profile {D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) :
    StrictMono fun s => profile s D := by
  intro a b hab
  have hm : Real.smoothTransition ((a - band D) / (D - 2 * band D)) ≤
      Real.smoothTransition ((b - band D) / (D - 2 * band D)) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (band_gap hD).le)
  simp only [profile]
  have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 - D) / 2 by linarith)
  linarith

theorem coreWeight_mem (x y : ℝ) : coreWeight x y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem coreWeight_eq_one {x y : ℝ} (h : |x| + |y| ≤ 9 / 20) : coreWeight x y = 1 := by
  rw [coreWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem middle_eq_zero {x y : ℝ} (h : |x| + |y| ≤ 9 / 20) : middle x y = 0 := by
  simp [middle, coreWeight_eq_one h]

/-- Inside the square the middle is strictly between the faces, at most one away from either. -/
theorem middle_between {x y : ℝ} (h : |x| + |y| < 1) :
    (0 < upperFace x - middle x y ∧ upperFace x - middle x y ≤ 1) ∧
      (0 < middle x y - lowerFace y ∧ middle x y - lowerFace y ≤ 1) := by
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  obtain ⟨h0, h1⟩ := coreWeight_mem x y
  have key : coreWeight x y = 0 ∨ |x| + |y| < 1 / 2 := by
    by_cases hh : |x| + |y| < 1 / 2
    · exact Or.inr hh
    · left
      rw [coreWeight, max_eq_left]
      exact min_le_of_right_le (by linarith)
  simp only [middle, upperFace, lowerFace]
  rcases key with hw | hh
  · rw [hw]
    constructor <;> constructor <;> linarith
  · constructor <;> constructor <;> nlinarith

theorem abs_add_abs_le_of_between {x y z : ℝ} (h₁ : lowerFace y ≤ z) (h₂ : z ≤ upperFace x) :
    |x| + |y| ≤ 1 := by
  simp only [lowerFace, upperFace] at h₁ h₂
  linarith

theorem lensHeight_upperFace {x y : ℝ} (h : |x| + |y| < 1) :
    lensHeight (x, y, upperFace x) = 1 := by
  obtain ⟨⟨hu, -⟩, -, -⟩ := middle_between h
  simp [lensHeight, show middle x y ≤ upperFace x by linarith, profile_zero hu]

theorem lensHeight_lowerFace {x y : ℝ} (h : |x| + |y| < 1) :
    lensHeight (x, y, lowerFace y) = 0 := by
  obtain ⟨-, hd, -⟩ := middle_between h
  simp [lensHeight, show ¬ middle x y ≤ lowerFace y by linarith, profile_zero hd]

/-- Along a vertical the height increases. -/
theorem strictMono_lensHeight {x y : ℝ} (h : |x| + |y| < 1) :
    StrictMono fun z => lensHeight (x, y, z) := by
  obtain ⟨⟨hu, hu1⟩, hd, hd1⟩ := middle_between h
  have hA := strictMono_profile hu hu1
  have hB := strictMono_profile hd hd1
  intro a b hab
  simp only [lensHeight]
  split_ifs with h₁ h₂ h₂
  · linarith [hA (show upperFace x - b < upperFace x - a by linarith)]
  · linarith
  · have e₁ : profile (a - lowerFace y) (middle x y - lowerFace y) < 1 / 2 := by
      rw [← profile_self hd]
      exact hB (by linarith)
    have e₂ : profile (upperFace x - b) (upperFace x - middle x y) ≤ 1 / 2 := by
      rw [← profile_self hu]
      exact hA.monotone (by linarith)
    linarith
  · exact hB (by linarith)

theorem strictMonoOn_lensHeight {x y : ℝ} (h : |x| + |y| < 1) :
    StrictMonoOn (fun z => lensHeight (x, y, z)) (Icc (lowerFace y) (upperFace x)) :=
  (strictMono_lensHeight h).strictMonoOn _

theorem lensHeight_mem_Icc {x y z : ℝ} (h : |x| + |y| < 1) (h₁ : lowerFace y ≤ z)
    (h₂ : z ≤ upperFace x) : lensHeight (x, y, z) ∈ Icc (0 : ℝ) 1 :=
  ⟨(lensHeight_lowerFace h).ge.trans ((strictMono_lensHeight h).monotone h₁),
    ((strictMono_lensHeight h).monotone h₂).trans (lensHeight_upperFace h).le⟩

theorem continuous_upperFace : Continuous upperFace := by
  unfold upperFace
  fun_prop

theorem continuous_lowerFace : Continuous lowerFace := by
  unfold lowerFace
  fun_prop

theorem continuous_middle : Continuous fun q : ℝ × ℝ => middle q.1 q.2 := by
  unfold middle coreWeight upperFace lowerFace
  fun_prop

/-- The height is continuous over the open square. -/
theorem continuousOn_lensHeight :
    ContinuousOn lensHeight {p : ℝ × ℝ × ℝ | |p.1| + |p.2.1| < 1} := by
  have hm : Continuous fun p : ℝ × ℝ × ℝ => middle p.1 p.2.1 :=
    continuous_middle.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hu : Continuous fun p : ℝ × ℝ × ℝ => upperFace p.1 :=
    continuous_upperFace.comp continuous_fst
  have hl : Continuous fun p : ℝ × ℝ × ℝ => lowerFace p.2.1 :=
    continuous_lowerFace.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  have hp : ∀ (f g : ℝ × ℝ × ℝ → ℝ), Continuous f → Continuous g →
      ContinuousOn (fun p => profile (f p) (g p)) {p | 0 < g p} := fun f g hf hg => by
    have hden : ∀ p ∈ {p | 0 < g p}, g p - 2 * band (g p) ≠ 0 := fun p hp => (band_gap hp).ne'
    have hb : Continuous fun p => band (g p) := by
      unfold band
      fun_prop
    exact (hf.div_const 2).continuousOn.add
      (((continuous_const.sub hg).div_const 2).continuousOn.mul
      (Real.smoothTransition.continuous.comp_continuousOn
        ((hf.sub hb).continuousOn.div (hg.sub (hb.const_mul 2)).continuousOn hden)))
  refine ContinuousOn.if (p := fun p : ℝ × ℝ × ℝ => middle p.1 p.2.1 ≤ p.2.2) ?_ ?_ ?_
  · rintro p ⟨hq, hfr⟩
    have e : middle p.1 p.2.1 = p.2.2 := frontier_le_subset_eq hm hz hfr
    obtain ⟨⟨ha, -⟩, hb, -⟩ := middle_between hq
    rw [← e, profile_self ha, profile_self hb]
    norm_num
  · exact ((continuousOn_const.sub (hp _ _ (hu.sub hz) (hu.sub hm))).mono
      fun p hp' => (middle_between hp'.1).1.1)
  · exact ((hp _ _ (hz.sub hl) (hm.sub hl)).mono fun p hp' => (middle_between hp'.1).2.1)

/-- Every height occurs on every vertical. -/
theorem exists_lensHeight_eq {x y : ℝ} (h : |x| + |y| < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ Icc (lowerFace y) (upperFace x), lensHeight (x, y, z) = t := by
  have hle : lowerFace y ≤ upperFace x := by
    simp only [lowerFace, upperFace]
    linarith
  have hc : ContinuousOn (fun z => lensHeight (x, y, z)) (Icc (lowerFace y) (upperFace x)) :=
    continuousOn_lensHeight.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)).continuousOn fun z _ => h
  exact intermediate_value_Icc hle hc (by rwa [lensHeight_lowerFace h, lensHeight_upperFace h])

section Smooth

variable {p : ℝ × ℝ × ℝ}

/-- Near the middle of the core the height is linear. -/
theorem lensHeight_eventuallyEq_band (hq : |p.1| + |p.2.1| < 9 / 20)
    (hu : 5 / 16 < upperFace p.1) (hl : lowerFace p.2.1 < -(5 / 16)) (hz : |p.2.2| < 1 / 16) :
    lensHeight =ᶠ[𝓝 p] fun w => (1 + w.2.2) / 2 := by
  have o₁ : IsOpen {w : ℝ × ℝ × ℝ | |w.1| + |w.2.1| < 9 / 20} :=
    isOpen_lt (by fun_prop) continuous_const
  have o₂ : IsOpen {w : ℝ × ℝ × ℝ | 5 / 16 < upperFace w.1} :=
    isOpen_lt continuous_const (continuous_upperFace.comp continuous_fst)
  have o₃ : IsOpen {w : ℝ × ℝ × ℝ | lowerFace w.2.1 < -(5 / 16)} :=
    isOpen_lt (continuous_lowerFace.comp (continuous_fst.comp continuous_snd)) continuous_const
  have o₄ : IsOpen {w : ℝ × ℝ × ℝ | |w.2.2| < 1 / 16} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [o₁.mem_nhds hq, o₂.mem_nhds hu, o₃.mem_nhds hl, o₄.mem_nhds hz]
    with w h₁ h₂ h₃ h₄
  have hm : middle w.1 w.2.1 = 0 := middle_eq_zero h₁.le
  have hb : ∀ D : ℝ, 5 / 16 < D → band D = 1 / 16 := fun D hD => min_eq_left (by linarith)
  obtain ⟨h4, h4'⟩ := abs_lt.1 h₄
  rw [lensHeight, hm]
  simp only [sub_zero, zero_sub]
  split
  · rw [profile_of_ge (by linarith [h₂] : (0 : ℝ) < upperFace w.1)
      (by rw [hb _ h₂]; linarith)]
    ring
  · rw [profile_of_ge (by linarith [h₃] : (0 : ℝ) < -lowerFace w.2.1)
      (by rw [hb _ (by linarith [h₃])]; linarith)]
    ring

/-- Above the middle of the core and off `x = 0` the height is smooth. -/
theorem contDiffAt_lensHeight_upper (hq : |p.1| + |p.2.1| < 9 / 20)
    (hu : 5 / 16 < upperFace p.1) (hx : p.1 ≠ 0) (hz : 0 < p.2.2) :
    ContDiffAt ℝ ∞ lensHeight p := by
  have hev : lensHeight =ᶠ[𝓝 p] fun w =>
      1 - ((upperFace w.1 - w.2.2) / 2 + (1 - upperFace w.1) / 2 *
        Real.smoothTransition ((upperFace w.1 - w.2.2 - 1 / 16) / (upperFace w.1 - 1 / 8))) := by
    have o₁ : IsOpen {w : ℝ × ℝ × ℝ | |w.1| + |w.2.1| < 9 / 20} :=
      isOpen_lt (by fun_prop) continuous_const
    have o₂ : IsOpen {w : ℝ × ℝ × ℝ | 5 / 16 < upperFace w.1} :=
      isOpen_lt continuous_const (continuous_upperFace.comp continuous_fst)
    have o₃ : IsOpen {w : ℝ × ℝ × ℝ | 0 < w.2.2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [o₁.mem_nhds hq, o₂.mem_nhds hu, o₃.mem_nhds hz] with w h₁ h₂ h₃
    rw [lensHeight, middle_eq_zero h₁.le, if_pos h₃.le, sub_zero, profile,
      show band (upperFace w.1) = 1 / 16 from min_eq_left (by linarith [h₂])]
    ring_nf
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have habs : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => upperFace w.1) p :=
    contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_abs hx).comp p contDiffAt_fst))
  have hzc : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.sub (((habs.sub hzc).div_const 2).add
    (((contDiffAt_const.sub habs).div_const 2).mul (Real.smoothTransition.contDiffAt.comp p
      (((habs.sub hzc).sub contDiffAt_const).div (habs.sub contDiffAt_const) (by linarith)))))

/-- Below the middle of the core and off `y = 0` the height is smooth. -/
theorem contDiffAt_lensHeight_lower (hq : |p.1| + |p.2.1| < 9 / 20)
    (hl : lowerFace p.2.1 < -(5 / 16)) (hy : p.2.1 ≠ 0) (hz : p.2.2 < 0) :
    ContDiffAt ℝ ∞ lensHeight p := by
  have hev : lensHeight =ᶠ[𝓝 p] fun w =>
      (w.2.2 - lowerFace w.2.1) / 2 + (1 + lowerFace w.2.1) / 2 *
        Real.smoothTransition ((w.2.2 - lowerFace w.2.1 - 1 / 16) /
          (-lowerFace w.2.1 - 1 / 8)) := by
    have o₁ : IsOpen {w : ℝ × ℝ × ℝ | |w.1| + |w.2.1| < 9 / 20} :=
      isOpen_lt (by fun_prop) continuous_const
    have o₂ : IsOpen {w : ℝ × ℝ × ℝ | lowerFace w.2.1 < -(5 / 16)} :=
      isOpen_lt (continuous_lowerFace.comp (continuous_fst.comp continuous_snd)) continuous_const
    have o₃ : IsOpen {w : ℝ × ℝ × ℝ | w.2.2 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
    filter_upwards [o₁.mem_nhds hq, o₂.mem_nhds hl, o₃.mem_nhds hz] with w h₁ h₂ h₃
    rw [lensHeight, middle_eq_zero h₁.le, if_neg (not_le.2 h₃), zero_sub, profile,
      show band (-lowerFace w.2.1) = 1 / 16 from min_eq_left (by linarith [h₂])]
    ring_nf
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have habs : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => lowerFace w.2.1) p :=
    (contDiffAt_const.mul ((contDiffAt_abs hy).comp p
      (contDiff_fst.comp contDiff_snd).contDiffAt)).sub contDiffAt_const
  have hzc : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  exact ((hzc.sub habs).div_const 2).add
    (((contDiffAt_const.add habs).div_const 2).mul (Real.smoothTransition.contDiffAt.comp p
      (((hzc.sub habs).sub contDiffAt_const).div (habs.neg.sub contDiffAt_const) (by linarith))))

/-- The legs stay over the core, away from the edges of the faces. -/
theorem leg_core {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(leg j t).1| + |(leg j t).2.1| < 9 / 20 ∧ 5 / 16 < upperFace (leg j t).1 ∧
      lowerFace (leg j t).2.1 < -(5 / 16) := by
  have hh := abs_height (j := j) ht.1
  have hx : ∀ c : ℝ, |c| ≤ 1 → |side j * radius (height j t) * c| ≤ radius (height j t) := by
    intro c hc
    rw [abs_mul, abs_mul, abs_side, one_mul, abs_of_pos (radius_pos _)]
    exact mul_le_of_le_one_right (radius_pos _).le hc
  have e₁ : |(leg j t).1| ≤ radius (height j t) := by
    simpa [leg, turn, abs_neg, neg_mul] using hx _ (Real.abs_sin_le_one (angle (height j t)))
  have e₂ : |(leg j t).2.1| ≤ radius (height j t) := hx _ (Real.abs_cos_le_one _)
  have hr : radius (height j t) ≤ 1 / 3 :=
    (tenth_le_radius _).2.trans (max_le (by norm_num) (by rw [hh]; linarith [ht.2]))
  refine ⟨?_, by simp only [upperFace]; linarith, by simp only [lowerFace]; linarith⟩
  rcases le_total (|height j t|) (1 / 5) with h | h
  · rw [radius_eq_tenth h] at e₁ e₂
    linarith
  · rcases le_abs'.1 h with h' | h'
    · have : (leg j t).1 = 0 := by
        simp [leg, turn, angle_eq_zero (by linarith : height j t ≤ -1 / 5)]
      rw [this, abs_zero]
      linarith
    · have : (leg j t).2.1 = 0 := by simp [leg, turn, angle_eq_quarter h']
      rw [this, abs_zero]
      linarith

/-- The angle has made its first step above `-1 / 10` and none of the second below `1 / 10`. -/
theorem angle_neg {z : ℝ} (h : -(1 / 10) ≤ z) : angle z < 0 ∧ -Real.pi < angle z := by
  have a₀ := Real.smoothTransition.nonneg (10 * z - 1)
  have a₁ := Real.smoothTransition.le_one (10 * z - 1)
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 10 * z + 2)]
  constructor <;> nlinarith [Real.pi_pos]

theorem angle_low {z : ℝ} (h : z ≤ 1 / 10) :
    -(Real.pi / 2) < angle z ∧ angle z ≤ 0 := by
  have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
  have a₁ := Real.smoothTransition.le_one (10 * z + 2)
  rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith : 10 * z - 1 ≤ 0)]
  constructor <;> nlinarith [Real.pi_pos]

/-- The height is smooth along the legs. -/
theorem contDiffAt_lensHeight_leg (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ lensHeight (leg j t) := by
  obtain ⟨hq, hu, hl⟩ := leg_core (j := j) ht
  have hh := abs_height (j := j) ht.1
  have hr := radius_pos (height j t)
  have hs : side j ≠ 0 := fun h => by simpa [h] using abs_side j
  rcases lt_trichotomy (height j t) 0 with h | h | h
  · refine contDiffAt_lensHeight_lower hq hl ?_ h
    obtain ⟨a, b⟩ := angle_low (z := height j t) (by linarith)
    exact mul_ne_zero (mul_ne_zero hs hr.ne')
      (Real.cos_pos_of_mem_Ioo ⟨a, by linarith [Real.pi_pos]⟩).ne'
  · rw [h, abs_zero] at hh
    linarith [ht.1]
  · refine contDiffAt_lensHeight_upper hq hu ?_ h
    obtain ⟨a, b⟩ := angle_neg (z := height j t) (by linarith)
    simp only [leg, turn, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
    exact ⟨⟨hs, hr.ne'⟩, (Real.sin_neg_of_neg_of_neg_pi_lt a b).ne⟩

theorem square_core {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    |(square q).1| + |(square q).2.1| < 9 / 20 ∧ 5 / 16 < upperFace (square q).1 ∧
      lowerFace (square q).2.1 < -(5 / 16) ∧ |(square q).2.2| < 1 / 16 := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := hq
  have hs : Real.sqrt 2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs₀ : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e : |3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2)| ≤ 213 / 1000 := by
    rw [abs_le]
    constructor <;> nlinarith
  have e' : |(q.2 - 1 / 2) / 10| ≤ 1 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [square, upperFace, lowerFace]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The height is smooth along the coupon. -/
theorem contDiffAt_lensHeight_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ContDiffAt ℝ ∞ lensHeight (square q) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := square_core hq
  exact ((contDiff_const.add (contDiff_snd.comp contDiff_snd)).div_const 2).contDiffAt
    |>.congr_of_eventuallyEq (lensHeight_eventuallyEq_band h₁ h₂ h₃ h₄)

/-- **The coupon stays upright**: its height is affine. -/
theorem lensHeight_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    lensHeight (square q) = 1 / 2 + (q.2 - 1 / 2) / 20 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := square_core hq
  rw [(lensHeight_eventuallyEq_band h₁ h₂ h₃ h₄).eq_of_nhds]
  simp only [square]
  ring

end Smooth

section Faces

/-- **Near the barycentre of a face the height is half the depth**, counted from that face. -/
theorem lensHeight_eventuallyEq_face (j : Fin 4) :
    lensHeight =ᶠ[𝓝 (leg j 1)] fun w =>
      if isUpper j then 1 - 2 * bary w j else 2 * bary w j := by
  have hb : bary (leg j 1) j = 0 := by
    rw [leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, bary, vertex] <;> norm_num
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hq, hu, hl⟩ := leg_core (j := j) ht
  have o₁ : IsOpen {w : ℝ × ℝ × ℝ | |w.1| + |w.2.1| < 9 / 20} :=
    isOpen_lt (by fun_prop) continuous_const
  have o₂ : IsOpen {w : ℝ × ℝ × ℝ | 5 / 16 < upperFace w.1} :=
    isOpen_lt continuous_const (continuous_upperFace.comp continuous_fst)
  have o₃ : IsOpen {w : ℝ × ℝ × ℝ | lowerFace w.2.1 < -(5 / 16)} :=
    isOpen_lt (continuous_lowerFace.comp (continuous_fst.comp continuous_snd)) continuous_const
  have hbc : Continuous fun w : ℝ × ℝ × ℝ => bary w j := by
    fin_cases j <;> simp [bary] <;> fun_prop
  have o₄ : IsOpen {w : ℝ × ℝ × ℝ | bary w j < 1 / 64} := isOpen_lt hbc continuous_const
  have o₅ : IsOpen {w : ℝ × ℝ × ℝ | 0 < side j * (if isUpper j then w.1 else w.2.1)} :=
    isOpen_lt continuous_const (by cases isUpper j <;> simp <;> fun_prop)
  have h₅ : leg j 1 ∈ {w : ℝ × ℝ × ℝ | 0 < side j * (if isUpper j then w.1 else w.2.1)} := by
    rw [mem_ofPred_eq, leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, vertex, side, isUpper] <;> norm_num
  filter_upwards [o₁.mem_nhds hq, o₂.mem_nhds hu, o₃.mem_nhds hl,
    o₄.mem_nhds (show bary (leg j 1) j < 1 / 64 by rw [hb]; norm_num), o₅.mem_nhds h₅]
    with w h₁ h₂ h₃ h₄ h₅
  have hm : middle w.1 w.2.1 = 0 := middle_eq_zero h₁.le
  change 5 / 16 < upperFace w.1 at h₂
  have hband : ∀ D : ℝ, 5 / 16 < D → band D = 1 / 16 := fun D hD => min_eq_left (by linarith)
  rw [lensHeight, hm, sub_zero, zero_sub]
  have key : (isUpper j = true → upperFace w.1 - w.2.2 = 4 * bary w j) ∧
      (isUpper j = false → w.2.2 - lowerFace w.2.1 = 4 * bary w j) := by
    constructor <;> intro hup <;> simp only [hup, Bool.false_eq_true, if_false, if_true] at h₅
    · fin_cases j <;> simp [isUpper, side] at hup h₅ <;>
        simp [upperFace, bary, abs_of_neg, abs_of_pos, h₅] <;> ring
    · fin_cases j <;> simp [isUpper, side] at hup h₅ <;>
        simp [lowerFace, bary, abs_of_neg, abs_of_pos, h₅] <;> ring
  cases hup : isUpper j
  · have e := key.2 hup
    have hlow : ¬ (0 : ℝ) ≤ w.2.2 := fun h => by linarith
    rw [if_neg hlow, profile_of_le (by linarith) (by rw [hband _ (by linarith)]; linarith), e]
    simp
    ring
  · have e := key.1 hup
    have hhigh : (0 : ℝ) ≤ w.2.2 := by linarith
    rw [if_pos hhigh, profile_of_le (by linarith) (by rw [hband _ (by linarith)]; linarith), e]
    simp
    ring

end Faces

section Monotone

/-- A face that comes nearer to the middle brings the profile down. -/
theorem profile_sub_le {s D d : ℝ} (hd : 0 ≤ d) (hD : 5 / 16 ≤ D - d) (hD1 : D ≤ 1)
    (hs : s ≤ D) : profile (s - d) (D - d) ≤ profile s D := by
  have hb : ∀ E : ℝ, 5 / 16 ≤ E → band E = 1 / 16 := fun E hE => min_eq_left (by linarith)
  simp only [profile, hb _ hD, hb D (by linarith)]
  set a := (s - d - 1 / 16) / (D - d - 2 * (1 / 16)) with ha
  set b := (s - 1 / 16) / (D - 2 * (1 / 16)) with hb'
  have hle : Real.smoothTransition a ≤ Real.smoothTransition b := by
    rcases le_or_gt 1 b with h | h
    · rw [Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one a
    · refine Real.smoothTransition.monotone ?_
      rw [hb', div_lt_one (by linarith)] at h
      rw [ha, hb', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have h0 := Real.smoothTransition.nonneg a
  have h1 := Real.smoothTransition.le_one a
  nlinarith

theorem antitone_angle : Antitone angle := fun a b h => by
  have h₁ : Real.smoothTransition (10 * a + 2) ≤ Real.smoothTransition (10 * b + 2) :=
    Real.smoothTransition.monotone (by linarith)
  have h₂ : Real.smoothTransition (10 * a - 1) ≤ Real.smoothTransition (10 * b - 1) :=
    Real.smoothTransition.monotone (by linarith)
  simp only [angle]
  nlinarith [Real.pi_pos]

theorem radius_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    radius a ≤ radius b ∧ radius (-a) ≤ radius (-b) := by
  have hm : Real.smoothTransition (20 * a - 4) ≤ Real.smoothTransition (20 * b - 4) :=
    Real.smoothTransition.monotone (by linarith)
  have key : Real.smoothTransition (20 * a - 4) * (a - 1 / 10) ≤
      Real.smoothTransition (20 * b - 4) * (b - 1 / 10) := by
    rcases le_or_gt a (1 / 5) with h' | h'
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 20 * a - 4 ≤ 0), zero_mul]
      rcases le_or_gt b (1 / 5) with h'' | h''
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 20 * b - 4 ≤ 0), zero_mul]
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    · exact mul_le_mul hm (by linarith) (by linarith) (Real.smoothTransition.nonneg _)
  have z : ∀ u : ℝ, 0 ≤ u → Real.smoothTransition (-20 * u - 4) = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [radius]
  constructor
  · rw [z a ha, z b (ha.trans h)]
    linarith
  · simp only [neg_mul_neg, neg_neg]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 20 * -a - 4 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : 20 * -b - 4 ≤ 0)]
    linarith

/-- **The height increases along the upper legs and decreases along the lower ones**, from the
coupon to the faces. -/
theorem strictMonoOn_lensHeight_leg (j : Fin 4) :
    StrictMonoOn (fun t => outward (isUpper j) * lensHeight (leg j t)) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨hqa, hua, hla⟩ := leg_core (j := j) ha
  obtain ⟨hqb, hub, hlb⟩ := leg_core (j := j) hb
  have hab' : 1 / 20 + 17 / 60 * a < 1 / 20 + 17 / 60 * b := by linarith
  have hpi := Real.pi_pos
  have haz := abs_height (j := j) ha.1
  have hbz := abs_height (j := j) hb.1
  simp only [lensHeight, middle_eq_zero hqa.le, middle_eq_zero hqb.le, sub_zero, zero_sub,
    leg_snd_snd]
  simp only [upperFace, lowerFace] at hua hub hla hlb ⊢
  have hya := abs_nonneg (leg j a).2.1
  have hyb := abs_nonneg (leg j b).2.1
  have hxa := abs_nonneg (leg j a).1
  have hxb := abs_nonneg (leg j b).1
  cases hup : isUpper j
  · simp only [height, hup, outward, Bool.false_eq_true, if_false]
    rw [if_neg (by linarith [ha.1]), if_neg (by linarith [hb.1])]
    have hy : |(leg j a).2.1| ≤ |(leg j b).2.1| := by
      simp only [leg, turn, abs_mul, abs_side, one_mul, abs_of_pos (radius_pos _), height, hup,
        outward, Bool.false_eq_true, if_false]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (radius_pos _).le
      · have := (radius_le (by linarith [ha.1] : (0:ℝ) ≤ 1 / 20 + 17 / 60 * a) hab'.le).2
        simpa using this
      · obtain ⟨-, l₂⟩ := angle_low (z := -(1 / 20 + 17 / 60 * b)) (by linarith [hb.1])
        obtain ⟨l₁', l₂'⟩ := angle_low (z := -(1 / 20 + 17 / 60 * a)) (by linarith [ha.1])
        obtain ⟨l₁, -⟩ := angle_low (z := -(1 / 20 + 17 / 60 * b)) (by linarith [hb.1])
        simp only [neg_mul, one_mul]
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨l₁'.le, by linarith⟩),
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨l₁.le, by linarith⟩), ← Real.cos_neg,
          ← Real.cos_neg (angle (-(1 / 20 + 17 / 60 * b)))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
          (neg_le_neg (antitone_angle (by linarith)))
    set za := 1 / 20 + 17 / 60 * a with hza
    set zb := 1 / 20 + 17 / 60 * b with hzb
    set d := 2 * |(leg j b).2.1| - 2 * |(leg j a).2.1| with hd
    set Da := -(2 * |(leg j a).2.1| - 1) with hDa
    have h₁ := profile_sub_le (s := -zb + Da) (D := Da) (d := d) (by linarith) (by linarith)
      (by linarith) (by linarith [hb.1])
    have h₂ := strictMono_profile (D := Da) (by linarith) (by linarith)
      (show -zb + Da < -za + Da by linarith)
    have e₁ : -1 * zb - (2 * |(leg j b).2.1| - 1) = -zb + Da - d := by
      rw [hd, hDa]; ring
    have e₂ : -(2 * |(leg j b).2.1| - 1) = Da - d := by rw [hd, hDa]; ring
    have e₃ : -1 * za - (2 * |(leg j a).2.1| - 1) = -za + Da := by rw [hDa]; ring
    rw [e₁, e₂, e₃]
    linarith
  · simp only [height, hup, outward, if_true, one_mul]
    rw [if_pos (by linarith [ha.1]), if_pos (by linarith [hb.1])]
    have hx : |(leg j a).1| ≤ |(leg j b).1| := by
      simp only [leg, turn, abs_mul, abs_neg, neg_mul, abs_side, one_mul,
        abs_of_pos (radius_pos _), height, hup, outward, if_true]
      refine mul_le_mul ((radius_le (by linarith [ha.1]) hab'.le).1) ?_ (abs_nonneg _)
        (radius_pos _).le
      obtain ⟨u₁, u₂⟩ := angle_neg (z := 1 / 20 + 17 / 60 * a) (by linarith [ha.1])
      obtain ⟨u₁', u₂'⟩ := angle_neg (z := 1 / 20 + 17 / 60 * b) (by linarith [hb.1])
      rw [abs_of_nonpos (Real.sin_neg_of_neg_of_neg_pi_lt u₁ u₂).le,
        abs_of_nonpos (Real.sin_neg_of_neg_of_neg_pi_lt u₁' u₂').le]
      have q : ∀ z, -(Real.pi / 2) ≤ angle z ∧ angle z ≤ 0 := fun z => by
        have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
        have a₁ := Real.smoothTransition.le_one (10 * z + 2)
        have b₀ := Real.smoothTransition.nonneg (10 * z - 1)
        have b₁ := Real.smoothTransition.le_one (10 * z - 1)
        simp only [angle]
        constructor <;> nlinarith
      exact neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (q _).1 (by linarith [(q
        (1 / 20 + 17 / 60 * a)).2]) (antitone_angle hab'.le))
    set za := 1 / 20 + 17 / 60 * a with hza
    set zb := 1 / 20 + 17 / 60 * b with hzb
    set d := 2 * |(leg j b).1| - 2 * |(leg j a).1| with hd
    set Da := 1 - 2 * |(leg j a).1| with hDa
    have h₁ := profile_sub_le (s := Da - zb) (D := Da) (d := d) (by linarith) (by linarith)
      (by linarith) (by linarith [hb.1])
    have h₂ := strictMono_profile (D := Da) (by linarith) (by linarith)
      (show Da - zb < Da - za by linarith)
    have e₁ : 1 - 2 * |(leg j b).1| - zb = Da - zb - d := by rw [hd, hDa]; ring
    have e₂ : 1 - 2 * |(leg j b).1| = Da - d := by rw [hd, hDa]; ring
    rw [e₁, e₂]
    linarith

end Monotone

end DefectTQFT.DualModel

end
