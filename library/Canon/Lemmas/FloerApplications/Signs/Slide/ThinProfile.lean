/-
The profile of the thin circle of a handleslide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ProfileCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two circles joined by a band

Over the diameter `[l₁, r₂]` the profile follows the circle with diameter `[l₁, r₁]` left of
`r₁ - 2 σ`, the one with diameter `[l₂, r₂]` right of `l₂ + 2 σ`, and in between it is a convex
combination of these and of the constant height `h`.  The curve is then the first circle joined
to the second by a band of height `h`, as a slid circle is.

## Main results

* `FarFloer.Signs.thinProfile`: the profile as a scale of the circle with diameter `[l₁, r₂]`.
* `FarFloer.Signs.mul_thinProfile`: the squared height is the convex combination.
* `FarFloer.Signs.IsThinShape.contDiff_thinProfile`, `IsThinShape.thinProfile_pos`: it is smooth
  and positive.
* `FarFloer.Signs.IsThinShape.mul_thinProfile_of_le`: left of the band it is the first circle.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The ends `l₁ < r₁ < l₂ < r₂` of two diameters and the width `σ` of the junctions. -/
structure IsThinShape (l₁ r₁ l₂ r₂ σ : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < σ
  /-- The first junction lies on the first diameter. -/
  left : l₁ < r₁ - 2 * σ
  /-- The diameters are apart. -/
  gap : r₁ < l₂
  /-- The second junction lies on the second diameter. -/
  right : l₂ + 2 * σ < r₂

/-- The weight of the first circle: one left of `r₁ - 2 σ`, zero right of `r₁ - σ`. -/
def leftWeight (r₁ σ x : ℝ) : ℝ :=
  Real.smoothTransition ((r₁ - σ - x) / σ)

/-- The weight of the second circle: zero left of `l₂ + σ`, one right of `l₂ + 2 σ`. -/
def rightWeight (l₂ σ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (l₂ + σ)) / σ)

/-- The profile of two circles joined by a band of height `h`, relative to the circle with
diameter `[l₁, r₂]`. -/
def thinProfile (l₁ r₁ l₂ r₂ σ h x : ℝ) : ℝ :=
  leftWeight r₁ σ x * ((r₁ - x) / (r₂ - x)) + rightWeight l₂ σ x * ((x - l₂) / (x - l₁)) +
    (1 - leftWeight r₁ σ x - rightWeight l₂ σ x) * (h ^ 2 / ((x - l₁) * (r₂ - x)))

variable {l₁ r₁ l₂ r₂ σ h x : ℝ}

/-- **The squared height** is the convex combination of those of the two circles and the band. -/
theorem mul_thinProfile (hx : x ∈ Ioo l₁ r₂) :
    (x - l₁) * (r₂ - x) * thinProfile l₁ r₁ l₂ r₂ σ h x =
      leftWeight r₁ σ x * ((x - l₁) * (r₁ - x)) + rightWeight l₂ σ x * ((x - l₂) * (r₂ - x)) +
        (1 - leftWeight r₁ σ x - rightWeight l₂ σ x) * h ^ 2 := by
  have h1 : x - l₁ ≠ 0 := (sub_pos.2 hx.1).ne'
  have h2 : r₂ - x ≠ 0 := (sub_pos.2 hx.2).ne'
  rw [thinProfile]
  field_simp

namespace IsThinShape

variable (H : IsThinShape l₁ r₁ l₂ r₂ σ)
include H

/-- The first weight vanishes right of its junction. -/
theorem leftWeight_eq_zero (hx : r₁ - σ ≤ x) : leftWeight r₁ σ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) H.pos.le)

/-- The first weight is one left of its junction. -/
theorem leftWeight_eq_one (hx : x ≤ r₁ - 2 * σ) : leftWeight r₁ σ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div H.pos).2 (by linarith))

/-- The second weight vanishes left of its junction. -/
theorem rightWeight_eq_zero (hx : x ≤ l₂ + σ) : rightWeight l₂ σ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) H.pos.le)

/-- The second weight is one right of its junction. -/
theorem rightWeight_eq_one (hx : l₂ + 2 * σ ≤ x) : rightWeight l₂ σ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div H.pos).2 (by linarith))

/-- The three weights are not negative. -/
theorem weights_nonneg :
    0 ≤ leftWeight r₁ σ x ∧ 0 ≤ rightWeight l₂ σ x ∧
      0 ≤ 1 - leftWeight r₁ σ x - rightWeight l₂ σ x := by
  refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.nonneg _, ?_⟩
  have h1 : leftWeight r₁ σ x ≤ 1 := Real.smoothTransition.le_one _
  have h2 : rightWeight l₂ σ x ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt x (l₂ + σ) with hx | hx
  · rw [H.rightWeight_eq_zero hx]; linarith
  · rw [H.leftWeight_eq_zero (by linarith [H.gap, H.pos])]; linarith

/-- Left of the band the squared height is that of the first circle. -/
theorem mul_thinProfile_of_le (hx : x ≤ r₁ - 2 * σ) :
    (x - l₁) * (r₂ - x) * thinProfile l₁ r₁ l₂ r₂ σ h x = (x - l₁) * (r₁ - x) := by
  have h2 : r₂ - x ≠ 0 := by linarith [H.pos, H.gap, H.right]
  rw [thinProfile, H.leftWeight_eq_one hx, H.rightWeight_eq_zero (by linarith [H.pos, H.gap])]
  field_simp
  ring

/-- Right of the band the squared height is that of the second circle. -/
theorem mul_thinProfile_of_ge (hx : l₂ + 2 * σ ≤ x) :
    (x - l₁) * (r₂ - x) * thinProfile l₁ r₁ l₂ r₂ σ h x = (x - l₂) * (r₂ - x) := by
  have h1 : x - l₁ ≠ 0 := by linarith [H.pos, H.gap, H.left]
  rw [thinProfile, H.rightWeight_eq_one hx, H.leftWeight_eq_zero (by linarith [H.pos, H.gap])]
  field_simp
  ring

/-- The profile is smooth: each weight vanishes near the pole of its quotient. -/
theorem contDiff_thinProfile (h : ℝ) : ContDiff ℝ ∞ (thinProfile l₁ r₁ l₂ r₂ σ h) := by
  have hσ := H.pos; have hl := H.left; have hg := H.gap; have hr := H.right
  have hw₁ : ContDiff ℝ ∞ (leftWeight r₁ σ) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const σ)
  have hw₂ : ContDiff ℝ ∞ (rightWeight l₂ σ) := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const σ)
  have key : ∀ {f w : ℝ → ℝ}, ContDiff ℝ ∞ w → ∀ y, (w =ᶠ[𝓝 y] 0 ∨ ContDiffAt ℝ ∞ f y) →
      ContDiffAt ℝ ∞ (fun z => w z * f z) y := fun {f w} hw y => by
    rintro (hy | hy)
    · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (hy.mono fun z hz => by simp [hz])
    · exact hw.contDiffAt.mul hy
  refine contDiff_iff_contDiffAt.2 fun y => ((key hw₁ y ?_).add (key hw₂ y ?_)).add
    (key ((contDiff_const.sub hw₁).sub hw₂) y ?_)
  · rcases lt_or_ge y r₂ with hy | hy
    · exact Or.inr ((contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
        (sub_pos.2 hy).ne')
    · exact Or.inl ((eventually_gt_nhds (show r₁ - σ < y by linarith)).mono fun z hz =>
        H.leftWeight_eq_zero hz.le)
  · rcases lt_or_ge l₁ y with hy | hy
    · exact Or.inr ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
        (sub_pos.2 hy).ne')
    · exact Or.inl ((eventually_lt_nhds (show y < l₂ + σ by linarith)).mono fun z hz =>
        H.rightWeight_eq_zero hz.le)
  · rcases lt_or_ge y (r₁ - 2 * σ) with hy | hy
    · refine Or.inl ((eventually_lt_nhds hy).mono fun z hz => ?_)
      simp [H.leftWeight_eq_one hz.le, H.rightWeight_eq_zero (show z ≤ l₂ + σ by linarith)]
    rcases lt_or_ge (l₂ + 2 * σ) y with hy' | hy'
    · refine Or.inl ((eventually_gt_nhds hy').mono fun z hz => ?_)
      simp [H.rightWeight_eq_one hz.le, H.leftWeight_eq_zero (show r₁ - σ ≤ z by linarith)]
    · exact Or.inr (contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).mul
        (contDiffAt_const.sub contDiffAt_id)) (mul_pos (show (0 : ℝ) < y - l₁ by linarith)
          (show (0 : ℝ) < r₂ - y by linarith)).ne')

/-- The profile is positive. -/
theorem thinProfile_pos (hh : h ≠ 0) (x : ℝ) :
    0 < thinProfile l₁ r₁ l₂ r₂ σ h x := by
  have hσ := H.pos; have hl := H.left; have hg := H.gap; have hr := H.right
  rcases le_or_gt x (r₁ - 2 * σ) with hy | hy
  · rw [thinProfile, H.leftWeight_eq_one hy, H.rightWeight_eq_zero (by linarith)]
    simpa using div_pos (show (0 : ℝ) < r₁ - x by linarith) (show (0 : ℝ) < r₂ - x by linarith)
  rcases le_or_gt (l₂ + 2 * σ) x with hy' | hy'
  · rw [thinProfile, H.rightWeight_eq_one hy', H.leftWeight_eq_zero (by linarith)]
    simpa using div_pos (show (0 : ℝ) < x - l₂ by linarith) (show (0 : ℝ) < x - l₁ by linarith)
  have hI : x ∈ Ioo l₁ r₂ := ⟨by linarith, by linarith⟩
  refine (mul_pos_iff_of_pos_left (mul_pos (sub_pos.2 hI.1) (sub_pos.2 hI.2))).1 ?_
  rw [FarFloer.Signs.mul_thinProfile hI]
  obtain ⟨n1, n2, n3⟩ := H.weights_nonneg (x := x)
  rcases n3.lt_or_eq with h3 | h3
  · have t1 : 0 ≤ leftWeight r₁ σ x * ((x - l₁) * (r₁ - x)) := by
      rcases le_or_gt (r₁ - σ) x with hz | hz
      · simp [H.leftWeight_eq_zero hz]
      · exact mul_nonneg n1 (mul_nonneg (by linarith) (by linarith))
    have t2 : 0 ≤ rightWeight l₂ σ x * ((x - l₂) * (r₂ - x)) := by
      rcases le_or_gt x (l₂ + σ) with hz | hz
      · simp [H.rightWeight_eq_zero hz]
      · exact mul_nonneg n2 (mul_nonneg (by linarith) (by linarith))
    have := mul_pos h3 (sq_pos_of_ne_zero hh)
    linarith
  rw [← h3, zero_mul, add_zero]
  rcases le_or_gt x (l₂ + σ) with hz | hz
  · rw [H.rightWeight_eq_zero hz] at h3 ⊢
    have hx1 : x < r₁ - σ := lt_of_not_ge fun h' => by
      rw [H.leftWeight_eq_zero h'] at h3
      norm_num at h3
    rw [show leftWeight r₁ σ x = 1 by linarith]
    nlinarith
  · rw [H.leftWeight_eq_zero (by linarith)] at h3 ⊢
    rw [show rightWeight l₂ σ x = 1 by linarith]
    nlinarith

end IsThinShape

end FarFloer.Signs
