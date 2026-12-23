import Canon.Lemmas.Braid.ConfLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The profile of a rectilinear closed braid

The curve `θ ↦ (cos θ / ρ θ, sin θ / ρ θ)` with `ρ = profR κ` is a planar curve, given in polar
coordinates by its inverse radius, that runs once around the origin:
up the vertical line `x = 1` to the corner `(1, 1)` (angle `π / 4`), along the horizontal line
`y = 1` to `(-1, 1)` (angle `3π / 4`), down the vertical line `x = -1` to `(-1, -κ)` (angle
`π + arctan κ`), along the horizontal line `y = -κ` to `(κ, -κ)` (angle `7π / 4`) and up the
vertical line `x = κ`.  The horizontal parts are exactly straight; the vertical parts are
straight except for a smooth rounding next to each corner, on the vertical side of it.
-/

open scoped ContDiff

namespace Braid

namespace GridProfile

/-- The coefficient of `cos θ` in the inverse radius of the profile. -/
noncomputable def profA (κ θ : ℝ) : ℝ :=
  (1 - step (Real.arctan (4 / 5)) (Real.pi / 4) θ)
    - (step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ
        - step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ)
    + step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ / κ

/-- The coefficient of `sin θ` in the inverse radius of the profile. -/
noncomputable def profB (κ θ : ℝ) : ℝ :=
  (step (Real.arctan (4 / 5)) (Real.pi / 4) θ
      - step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ)
    - (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ
        - step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ) / κ

/-- The inverse radius of the profile at the angle `θ`. -/
noncomputable def profR (κ θ : ℝ) : ℝ :=
  profA κ θ * Real.cos θ + profB κ θ * Real.sin θ

/-- The coefficient of `cos θ` is a smooth function of the angle. -/
theorem contDiff_profA (κ : ℝ) : ContDiff ℝ ∞ (profA κ) := by
  unfold profA
  exact ((contDiff_const.sub (contDiff_step _ _)).sub
    ((contDiff_step _ _).sub (contDiff_step _ _))).add ((contDiff_step _ _).div_const _)

/-- The coefficient of `sin θ` is a smooth function of the angle. -/
theorem contDiff_profB (κ : ℝ) : ContDiff ℝ ∞ (profB κ) := by
  unfold profB
  exact (((contDiff_step _ _).sub (contDiff_step _ _))).sub
    (((contDiff_step _ _).sub (contDiff_step _ _)).div_const _)

/-! ### The angles at which the pieces meet -/

/-- The angle `arctan (4 / 5)` is positive. -/
private theorem arctan_const_pos : 0 < Real.arctan (4 / 5) :=
  Real.arctan_pos.mpr (by norm_num)

/-- The angle `arctan (4 / 5)` is less than `π / 4`: the first step runs over a proper
interval. -/
private theorem step_one_lt : Real.arctan (4 / 5) < Real.pi / 4 := by
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono (by norm_num)

/-- The second step runs over a proper interval. -/
private theorem step_two_lt : 3 * Real.pi / 4 < Real.pi - Real.arctan (4 / 5) := by
  have := step_one_lt
  linarith

/-- The third step runs over a proper interval, for a positive `κ`. -/
private theorem step_three_lt {κ : ℝ} (hκ : 0 < κ) :
    Real.pi + Real.arctan (4 * κ / 5) < Real.pi + Real.arctan κ := by
  have : Real.arctan (4 * κ / 5) < Real.arctan κ := Real.arctan_strictMono (by linarith)
  linarith

/-- The fourth step runs over a proper interval. -/
private theorem step_four_lt : 7 * Real.pi / 4 < 2 * Real.pi - Real.arctan (4 / 5) := by
  have := step_one_lt
  linarith

/-- The angle `arctan (4 κ / 5)` is positive for a positive `κ`. -/
private theorem arctan_four_fifths_pos {κ : ℝ} (hκ : 0 < κ) : 0 < Real.arctan (4 * κ / 5) :=
  Real.arctan_pos.mpr (by positivity)

/-- The angle `arctan κ` is less than `π / 2`. -/
private theorem arctan_lt_half (κ : ℝ) : Real.arctan κ < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two κ

/-! ### The coefficients on the four windows, each with one active step -/

/-- Before the angle `3π / 4` only the first step is active. -/
private theorem window_one {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : t ≤ 3 * Real.pi / 4) :
    profA κ t = 1 - step (Real.arctan (4 / 5)) (Real.pi / 4) t ∧
      profB κ t = step (Real.arctan (4 / 5)) (Real.pi / 4) t := by
  have hg := arctan_four_fifths_pos hκ
  have hp := Real.pi_pos
  have e2 : step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) t = 0 :=
    step_of_le step_two_lt ht
  have e3 : step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) t = 0 :=
    step_of_le (step_three_lt hκ) (by linarith)
  have e4 : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) t = 0 :=
    step_of_le step_four_lt (by linarith)
  unfold profA profB
  rw [e2, e3, e4]
  constructor <;> simp

/-- Between the angles `π / 4` and `π + arctan (4 κ / 5)` only the second step is active. -/
private theorem window_two {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : Real.pi / 4 ≤ t)
    (ht' : t ≤ Real.pi + Real.arctan (4 * κ / 5)) :
    profA κ t = -step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) t ∧
      profB κ t = 1 - step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) t := by
  have hb := arctan_lt_half κ
  have hg : Real.arctan (4 * κ / 5) < Real.arctan κ := Real.arctan_strictMono (by linarith)
  have hp := Real.pi_pos
  have e1 : step (Real.arctan (4 / 5)) (Real.pi / 4) t = 1 := step_of_ge step_one_lt ht
  have e3 : step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) t = 0 :=
    step_of_le (step_three_lt hκ) ht'
  have e4 : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) t = 0 :=
    step_of_le step_four_lt (by linarith)
  unfold profA profB
  rw [e1, e3, e4]
  constructor <;> simp

/-- Between the angles `π - arctan (4 / 5)` and `7π / 4` only the third step is active. -/
private theorem window_three (κ : ℝ) {t : ℝ}
    (ht : Real.pi - Real.arctan (4 / 5) ≤ t) (ht' : t ≤ 7 * Real.pi / 4) :
    profA κ t = -(1 - step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) t) ∧
      profB κ t = -step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) t / κ := by
  have ha := step_one_lt
  have hp := Real.pi_pos
  have e1 : step (Real.arctan (4 / 5)) (Real.pi / 4) t = 1 := step_of_ge step_one_lt (by linarith)
  have e2 : step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) t = 1 :=
    step_of_ge step_two_lt ht
  have e4 : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) t = 0 :=
    step_of_le step_four_lt ht'
  unfold profA profB
  rw [e1, e2, e4]
  constructor
  · simp
  · ring

/-- After the angle `π + arctan κ` only the fourth step is active. -/
private theorem window_four {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : Real.pi + Real.arctan κ ≤ t) :
    profA κ t = step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) t / κ ∧
      profB κ t = -(1 - step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) t) / κ := by
  have ha := step_one_lt
  have ha0 := arctan_const_pos
  have hb : 0 < Real.arctan κ := Real.arctan_pos.mpr hκ
  have hp := Real.pi_pos
  have e1 : step (Real.arctan (4 / 5)) (Real.pi / 4) t = 1 := step_of_ge step_one_lt (by linarith)
  have e2 : step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) t = 1 :=
    step_of_ge step_two_lt (by linarith)
  have e3 : step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) t = 1 :=
    step_of_ge (step_three_lt hκ) ht
  unfold profA profB
  rw [e1, e2, e3]
  constructor
  · simp
  · ring

/-! ### Trigonometry -/

/-- The sine of the difference of an angle and `arctan x`. -/
private theorem sin_sub_arctan (x θ : ℝ) :
    Real.sin (θ - Real.arctan x) =
      Real.cos (Real.arctan x) * (Real.sin θ - x * Real.cos θ) := by
  have h : Real.sin (Real.arctan x) = x * Real.cos (Real.arctan x) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [Real.sin_sub, h]
  ring

/-- From the angle `arctan x` on, for half a turn, `x * cos θ ≤ sin θ`. -/
private theorem mul_cos_le_sin {x θ : ℝ} (h : Real.arctan x ≤ θ)
    (h' : θ ≤ Real.arctan x + Real.pi) : x * Real.cos θ ≤ Real.sin θ := by
  have hs : 0 ≤ Real.sin (θ - Real.arctan x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub_arctan] at hs
  have hf := nonneg_of_mul_nonneg_right hs (Real.cos_arctan_pos x)
  linarith

/-- Up to the angle `arctan x`, for half a turn, `sin θ ≤ x * cos θ`. -/
private theorem sin_le_mul_cos {x θ : ℝ} (h : θ ≤ Real.arctan x)
    (h' : Real.arctan x - Real.pi ≤ θ) : Real.sin θ ≤ x * Real.cos θ := by
  have hs : Real.sin (θ - Real.arctan x) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  rw [sin_sub_arctan] at hs
  have hf := nonpos_of_mul_nonpos_right hs (Real.cos_arctan_pos x)
  linarith

/-- The angle `arctan (-1)` is `-π / 4`. -/
private theorem arctan_neg_one : Real.arctan (-1) = -(Real.pi / 4) := by
  rw [Real.arctan_neg, Real.arctan_one]

/-- On `[-3π / 4, π / 4]` the sine is at most the cosine. -/
private theorem sin_le_cos {θ : ℝ} (h : -(3 * Real.pi / 4) ≤ θ) (h' : θ ≤ Real.pi / 4) :
    Real.sin θ ≤ Real.cos θ := by
  have := sin_le_mul_cos (x := 1) (θ := θ) (by rw [Real.arctan_one]; exact h')
    (by rw [Real.arctan_one]; linarith)
  linarith

/-- On `[3π / 4, 7π / 4]` the sum of the cosine and the sine is not positive. -/
private theorem cos_add_sin_nonpos {θ : ℝ} (h : 3 * Real.pi / 4 ≤ θ)
    (h' : θ ≤ 7 * Real.pi / 4) : Real.cos θ + Real.sin θ ≤ 0 := by
  have := mul_cos_le_sin (x := -1) (θ := θ - Real.pi) (by rw [arctan_neg_one]; linarith)
    (by rw [arctan_neg_one]; linarith)
  rw [Real.cos_sub_pi, Real.sin_sub_pi] at this
  linarith

/-- On `[7π / 4, 2π + 3π / 4]` the sum of the cosine and the sine is not negative. -/
private theorem cos_add_sin_nonneg {θ : ℝ} (h : 7 * Real.pi / 4 ≤ θ)
    (h' : θ ≤ 2 * Real.pi + 3 * Real.pi / 4) : 0 ≤ Real.cos θ + Real.sin θ := by
  have := mul_cos_le_sin (x := -1) (θ := θ - 2 * Real.pi) (by rw [arctan_neg_one]; linarith)
    (by rw [arctan_neg_one]; linarith)
  rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi] at this
  linarith

/-- The sine is not positive on `[π, 2π]`. -/
private theorem sin_nonpos {θ : ℝ} (h : Real.pi ≤ θ) (h' : θ ≤ 2 * Real.pi) :
    Real.sin θ ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- The sine is negative on `(π, 2π)`. -/
private theorem sin_neg {θ : ℝ} (h : Real.pi < θ) (h' : θ < 2 * Real.pi) : Real.sin θ < 0 := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- The cosine is positive on `(3π / 2, 2π + π / 2)`. -/
private theorem cos_pos {θ : ℝ} (h : 3 * Real.pi / 2 < θ) (h' : θ < 2 * Real.pi + Real.pi / 2) :
    0 < Real.cos θ := by
  have := Real.cos_pos_of_mem_Ioo (x := θ - 2 * Real.pi) ⟨by linarith, by linarith⟩
  rwa [Real.cos_sub_two_pi] at this

/-! ### Derivatives -/

/-- The derivative of `sin / ρ` for an inverse radius `ρ = A cos + B sin`. -/
private theorem hasDerivAt_sin_div {A B : ℝ → ℝ} {A' B' θ : ℝ} (hA : HasDerivAt A A' θ)
    (hB : HasDerivAt B B' θ) (hρ : A θ * Real.cos θ + B θ * Real.sin θ ≠ 0) :
    HasDerivAt (fun t => Real.sin t / (A t * Real.cos t + B t * Real.sin t))
      ((A θ - Real.sin θ * (A' * Real.cos θ + B' * Real.sin θ)) /
        (A θ * Real.cos θ + B θ * Real.sin θ) ^ 2) θ := by
  have hρ' : HasDerivAt (fun t => A t * Real.cos t + B t * Real.sin t)
      (A' * Real.cos θ + A θ * (-Real.sin θ) + (B' * Real.sin θ + B θ * Real.cos θ)) θ :=
    (hA.mul (Real.hasDerivAt_cos θ)).add (hB.mul (Real.hasDerivAt_sin θ))
  refine ((Real.hasDerivAt_sin θ).div hρ' hρ).congr_deriv ?_
  rw [div_left_inj' (pow_ne_zero 2 hρ)]
  linear_combination (A θ) * Real.sin_sq_add_cos_sq θ

/-- The derivative of `cos / ρ` for an inverse radius `ρ = A cos + B sin`. -/
private theorem hasDerivAt_cos_div {A B : ℝ → ℝ} {A' B' θ : ℝ} (hA : HasDerivAt A A' θ)
    (hB : HasDerivAt B B' θ) (hρ : A θ * Real.cos θ + B θ * Real.sin θ ≠ 0) :
    HasDerivAt (fun t => Real.cos t / (A t * Real.cos t + B t * Real.sin t))
      ((-B θ - Real.cos θ * (A' * Real.cos θ + B' * Real.sin θ)) /
        (A θ * Real.cos θ + B θ * Real.sin θ) ^ 2) θ := by
  have hρ' : HasDerivAt (fun t => A t * Real.cos t + B t * Real.sin t)
      (A' * Real.cos θ + A θ * (-Real.sin θ) + (B' * Real.sin θ + B θ * Real.cos θ)) θ :=
    (hA.mul (Real.hasDerivAt_cos θ)).add (hB.mul (Real.hasDerivAt_sin θ))
  refine ((Real.hasDerivAt_cos θ).div hρ' hρ).congr_deriv ?_
  rw [div_left_inj' (pow_ne_zero 2 hρ)]
  linear_combination (-(B θ)) * Real.sin_sq_add_cos_sq θ

/-- The derivative of the ordinate `sin / ρ` of the profile. -/
private theorem deriv_sin_div_profR {κ θ A' B' : ℝ} (hA : HasDerivAt (profA κ) A' θ)
    (hB : HasDerivAt (profB κ) B' θ) (hρ : profR κ θ ≠ 0) :
    deriv (fun t => Real.sin t / profR κ t) θ =
      (profA κ θ - Real.sin θ * (A' * Real.cos θ + B' * Real.sin θ)) / profR κ θ ^ 2 :=
  (hasDerivAt_sin_div hA hB hρ).deriv

/-- The derivative of the abscissa `cos / ρ` of the profile. -/
private theorem deriv_cos_div_profR {κ θ A' B' : ℝ} (hA : HasDerivAt (profA κ) A' θ)
    (hB : HasDerivAt (profB κ) B' θ) (hρ : profR κ θ ≠ 0) :
    deriv (fun t => Real.cos t / profR κ t) θ =
      (-profB κ θ - Real.cos θ * (A' * Real.cos θ + B' * Real.sin θ)) / profR κ θ ^ 2 :=
  (hasDerivAt_cos_div hA hB hρ).deriv

/-- A step has a derivative at every angle. -/
private theorem hasDerivAt_step (α β θ : ℝ) :
    HasDerivAt (step α β) (deriv (step α β) θ) θ :=
  ((contDiff_step α β).differentiable (by simp)).differentiableAt.hasDerivAt

/-- The derivative of a step is not negative. -/
private theorem deriv_step_nonneg {α β : ℝ} (hαβ : α < β) (θ : ℝ) : 0 ≤ deriv (step α β) θ :=
  (monotone_step hαβ).deriv_nonneg

/-- The derivatives of the coefficients before the angle `3π / 4`. -/
private theorem hasDerivAt_window_one {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (hθ : θ < 3 * Real.pi / 4) :
    HasDerivAt (profA κ) (-deriv (step (Real.arctan (4 / 5)) (Real.pi / 4)) θ) θ ∧
      HasDerivAt (profB κ) (deriv (step (Real.arctan (4 / 5)) (Real.pi / 4)) θ) θ := by
  have hs := hasDerivAt_step (Real.arctan (4 / 5)) (Real.pi / 4) θ
  have hev : ∀ᶠ t in nhds θ, t ≤ 3 * Real.pi / 4 :=
    Filter.eventually_of_mem (Iio_mem_nhds hθ) fun t ht => le_of_lt ht
  exact ⟨(hs.const_sub 1).congr_of_eventuallyEq (hev.mono fun t ht => (window_one hκ ht).1),
    hs.congr_of_eventuallyEq (hev.mono fun t ht => (window_one hκ ht).2)⟩

/-- The derivatives of the coefficients between `π / 4` and `π + arctan (4 κ / 5)`. -/
private theorem hasDerivAt_window_two {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (hθ : Real.pi / 4 < θ)
    (hθ' : θ < Real.pi + Real.arctan (4 * κ / 5)) :
    HasDerivAt (profA κ)
        (-deriv (step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5))) θ) θ ∧
      HasDerivAt (profB κ)
        (-deriv (step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5))) θ) θ := by
  have hs := hasDerivAt_step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ
  have hev : ∀ᶠ t in nhds θ, Real.pi / 4 ≤ t ∧ t ≤ Real.pi + Real.arctan (4 * κ / 5) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hθ hθ') fun t ht => ⟨ht.1.le, ht.2.le⟩
  exact ⟨hs.neg.congr_of_eventuallyEq (hev.mono fun t ht => (window_two hκ ht.1 ht.2).1),
    (hs.const_sub 1).congr_of_eventuallyEq (hev.mono fun t ht => (window_two hκ ht.1 ht.2).2)⟩

/-- The derivatives of the coefficients between `π - arctan (4 / 5)` and `7π / 4`. -/
private theorem hasDerivAt_window_three (κ : ℝ) {θ : ℝ}
    (hθ : Real.pi - Real.arctan (4 / 5) < θ) (hθ' : θ < 7 * Real.pi / 4) :
    HasDerivAt (profA κ)
        (deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ) θ ∧
      HasDerivAt (profB κ)
        (-deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ / κ)
        θ := by
  have hs := hasDerivAt_step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ
  have hev : ∀ᶠ t in nhds θ, Real.pi - Real.arctan (4 / 5) ≤ t ∧ t ≤ 7 * Real.pi / 4 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hθ hθ') fun t ht => ⟨ht.1.le, ht.2.le⟩
  exact ⟨((hs.const_sub 1).neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq
      (hev.mono fun t ht => (window_three κ ht.1 ht.2).1),
    (hs.neg.div_const κ).congr_of_eventuallyEq
      (hev.mono fun t ht => (window_three κ ht.1 ht.2).2)⟩

/-- The derivatives of the coefficients after the angle `π + arctan κ`. -/
private theorem hasDerivAt_window_four {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (hθ : Real.pi + Real.arctan κ < θ) :
    HasDerivAt (profA κ)
        (deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ / κ) θ ∧
      HasDerivAt (profB κ)
        (deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ / κ) θ := by
  have hs := hasDerivAt_step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ
  have hev : ∀ᶠ t in nhds θ, Real.pi + Real.arctan κ ≤ t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hθ) fun t ht => le_of_lt ht
  exact ⟨(hs.div_const κ).congr_of_eventuallyEq (hev.mono fun t ht => (window_four hκ ht).1),
    (((hs.const_sub 1).neg.congr_deriv (neg_neg _)).div_const κ).congr_of_eventuallyEq
      (hev.mono fun t ht => (window_four hκ ht).2)⟩

/-! ### The straight ends -/

/-- At the beginning the profile is the line `x = 1`: the coefficient of `cos θ` is `1`. -/
theorem profA_of_le {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : θ ≤ Real.arctan (4 / 5)) :
    profA κ θ = 1 := by
  have ha := step_one_lt
  have hp := Real.pi_pos
  rw [(window_one hκ (by linarith)).1, step_of_le step_one_lt h, sub_zero]

/-- At the beginning the profile is the line `x = 1`: the coefficient of `sin θ` is `0`. -/
theorem profB_of_le {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : θ ≤ Real.arctan (4 / 5)) :
    profB κ θ = 0 := by
  have ha := step_one_lt
  have hp := Real.pi_pos
  rw [(window_one hκ (by linarith)).2, step_of_le step_one_lt h]

/-- At the end the profile is the line `x = κ`: the coefficient of `cos θ` is `1 / κ`. -/
theorem profA_of_ge {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ) :
    profA κ θ = 1 / κ := by
  have ha := step_one_lt
  have hb := arctan_lt_half κ
  have hp := Real.pi_pos
  rw [(window_four hκ (by linarith)).1, step_of_ge step_four_lt h]

/-- At the end the profile is the line `x = κ`: the coefficient of `sin θ` is `0`. -/
theorem profB_of_ge {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ) :
    profB κ θ = 0 := by
  have ha := step_one_lt
  have hb := arctan_lt_half κ
  have hp := Real.pi_pos
  rw [(window_four hκ (by linarith)).2, step_of_ge step_four_lt h, sub_self, neg_zero, zero_div]

/-- A convex combination of two positive numbers is positive. -/
private theorem convex_pos {s p q : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1 - s) * p + s * q := by
  rcases eq_or_lt_of_le hs0 with rfl | hs
  · simpa using hp
  · have e1 := mul_pos hs hq
    have e2 := mul_nonneg (sub_nonneg.mpr hs1) hp.le
    linarith

/-- The inverse radius is positive on the whole turn. -/
theorem profR_pos {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    0 < profR κ θ := by
  obtain ⟨h0, h2π⟩ := h
  have ha := step_one_lt
  have ha0 := arctan_const_pos
  have hb := arctan_lt_half κ
  have hb0 : 0 < Real.arctan κ := Real.arctan_pos.mpr hκ
  have hg0 := arctan_four_fifths_pos hκ
  have hg : Real.arctan (4 * κ / 5) < Real.arctan κ := Real.arctan_strictMono (by linarith)
  have hp := Real.pi_pos
  unfold profR
  rcases le_or_gt θ (3 * Real.pi / 4) with c1 | c1
  · -- first window
    rw [(window_one hκ c1).1, (window_one hκ c1).2]
    rcases le_or_gt θ (Real.arctan (4 / 5)) with c2 | c2
    · rw [step_of_le step_one_lt c2]
      have := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith, by linarith⟩
      linarith
    · rcases le_or_gt θ (Real.pi / 4) with c3 | c3
      · exact convex_pos (step_nonneg _ _ _) (step_le_one _ _ _)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · rw [step_of_ge step_one_lt c3.le]
        have := Real.sin_pos_of_pos_of_lt_pi (x := θ) (by linarith) (by linarith)
        linarith
  · rcases le_or_gt θ (Real.pi + Real.arctan (4 * κ / 5)) with c2 | c2
    · -- second window
      rw [(window_two hκ (by linarith) c2).1, (window_two hκ (by linarith) c2).2]
      have hcos : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      rcases le_or_gt θ (Real.pi - Real.arctan (4 / 5)) with c3 | c3
      · have := convex_pos (step_nonneg (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ)
          (step_le_one _ _ _) (Real.sin_pos_of_pos_of_lt_pi (x := θ) (by linarith) (by linarith))
          (neg_pos.mpr hcos)
        linarith
      · rw [step_of_ge step_two_lt c3.le]
        linarith
    · rcases le_or_gt θ (7 * Real.pi / 4) with c3 | c3
      · -- third window
        rw [(window_three κ (by linarith) c3).1, (window_three κ (by linarith) c3).2]
        have hsin : Real.sin θ < 0 := sin_neg (by linarith) (by linarith)
        rcases le_or_gt θ (Real.pi + Real.arctan κ) with c4 | c4
        · have hcos : Real.cos θ < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
          have := convex_pos
            (step_nonneg (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ)
            (step_le_one _ _ _) (neg_pos.mpr hcos) (div_pos (neg_pos.mpr hsin) hκ)
          have e : -(1 - step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ) *
              Real.cos θ + -step (Real.pi + Real.arctan (4 * κ / 5))
                (Real.pi + Real.arctan κ) θ / κ * Real.sin θ =
              (1 - step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ) *
                -Real.cos θ + step (Real.pi + Real.arctan (4 * κ / 5))
                  (Real.pi + Real.arctan κ) θ * (-Real.sin θ / κ) := by ring
          rw [e]
          exact this
        · rw [step_of_ge (step_three_lt hκ) c4.le]
          have := div_pos (neg_pos.mpr hsin) hκ
          have e : -(1 - 1) * Real.cos θ + -1 / κ * Real.sin θ = -Real.sin θ / κ := by ring
          rw [e]
          exact this
      · -- fourth window
        rw [(window_four hκ (by linarith)).1, (window_four hκ (by linarith)).2]
        have hcos : 0 < Real.cos θ := cos_pos (by linarith) (by linarith)
        rcases lt_or_ge θ (2 * Real.pi - Real.arctan (4 / 5)) with c4 | c4
        · have hsin : Real.sin θ < 0 := sin_neg (by linarith) (by linarith)
          have := convex_pos
            (step_nonneg (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ)
            (step_le_one _ _ _) (div_pos (neg_pos.mpr hsin) hκ) (div_pos hcos hκ)
          have e : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ / κ *
              Real.cos θ + -(1 - step (7 * Real.pi / 4)
                (2 * Real.pi - Real.arctan (4 / 5)) θ) / κ * Real.sin θ =
              (1 - step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ) *
                (-Real.sin θ / κ) + step (7 * Real.pi / 4)
                  (2 * Real.pi - Real.arctan (4 / 5)) θ * (Real.cos θ / κ) := by ring
          rw [e]
          exact this
        · rw [step_of_ge step_four_lt c4]
          have := div_pos hcos hκ
          have e : 1 / κ * Real.cos θ + -(1 - 1) / κ * Real.sin θ = Real.cos θ / κ := by ring
          rw [e]
          exact this

/-- The derivative of a step vanishes after the end of its interval. -/
private theorem deriv_step_of_gt {α β θ : ℝ} (hαβ : α < β) (h : β < θ) :
    deriv (step α β) θ = 0 := by
  have hev : step α β =ᶠ[nhds θ] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) fun t ht => step_of_ge hαβ (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

/-! ### The four corners -/

/-- The first corner of the profile is the point `(1, 1)`. -/
theorem profile_corner_one {κ : ℝ} (hκ : 0 < κ) :
    Real.cos (Real.pi / 4) / profR κ (Real.pi / 4) = 1 ∧
      Real.sin (Real.pi / 4) / profR κ (Real.pi / 4) = 1 := by
  have hp := Real.pi_pos
  have hR : profR κ (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    unfold profR
    rw [(window_one hκ (by linarith)).1, (window_one hκ (by linarith)).2, step_right step_one_lt]
    ring
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]
    positivity
  rw [hR]
  refine ⟨?_, div_self hs⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact div_self (by positivity)

/-- The second corner of the profile is the point `(-1, 1)`. -/
theorem profile_corner_two {κ : ℝ} (hκ : 0 < κ) :
    Real.cos (3 * Real.pi / 4) / profR κ (3 * Real.pi / 4) = -1 ∧
      Real.sin (3 * Real.pi / 4) / profR κ (3 * Real.pi / 4) = 1 := by
  have hp := Real.pi_pos
  have e : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have hsin : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hR : profR κ (3 * Real.pi / 4) = Real.sin (3 * Real.pi / 4) := by
    unfold profR
    rw [(window_one hκ le_rfl).1, (window_one hκ le_rfl).2, step_of_ge step_one_lt (by linarith)]
    ring
  rw [hR, hsin, hcos]
  constructor
  · rw [neg_div, div_self (by positivity)]
  · exact div_self (by positivity)

/-- The third corner of the profile is the point `(-1, -κ)`. -/
theorem profile_corner_three {κ : ℝ} (hκ : 0 < κ) :
    Real.cos (Real.pi + Real.arctan κ) / profR κ (Real.pi + Real.arctan κ) = -1 ∧
      Real.sin (Real.pi + Real.arctan κ) / profR κ (Real.pi + Real.arctan κ) = -κ := by
  have hp := Real.pi_pos
  have ha0 := arctan_const_pos
  have hb := arctan_lt_half κ
  have hb0 : 0 < Real.arctan κ := Real.arctan_pos.mpr hκ
  have hR : profR κ (Real.pi + Real.arctan κ) = -Real.sin (Real.pi + Real.arctan κ) / κ := by
    unfold profR
    rw [(window_three κ (by linarith) (by linarith)).1,
      (window_three κ (by linarith) (by linarith)).2, step_right (step_three_lt hκ)]
    ring
  have hsin : Real.sin (Real.pi + Real.arctan κ) = -Real.sin (Real.arctan κ) := by
    rw [add_comm, Real.sin_add_pi]
  have hcos : Real.cos (Real.pi + Real.arctan κ) = -Real.cos (Real.arctan κ) := by
    rw [add_comm, Real.cos_add_pi]
  have hc := Real.cos_arctan_pos κ
  have hsc : Real.sin (Real.arctan κ) = κ * Real.cos (Real.arctan κ) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [hR, hsin, hcos, hsc]
  constructor <;> field_simp

/-- The fourth corner of the profile is the point `(κ, -κ)`. -/
theorem profile_corner_four {κ : ℝ} (hκ : 0 < κ) :
    Real.cos (7 * Real.pi / 4) / profR κ (7 * Real.pi / 4) = κ ∧
      Real.sin (7 * Real.pi / 4) / profR κ (7 * Real.pi / 4) = -κ := by
  have hp := Real.pi_pos
  have ha0 := arctan_const_pos
  have hb := arctan_lt_half κ
  have e : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
  have hsin : Real.sin (7 * Real.pi / 4) = -(√2 / 2) := by
    rw [e, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos (7 * Real.pi / 4) = √2 / 2 := by
    rw [e, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hR : profR κ (7 * Real.pi / 4) = -Real.sin (7 * Real.pi / 4) / κ := by
    unfold profR
    rw [(window_three κ (by linarith) le_rfl).1, (window_three κ (by linarith) le_rfl).2,
      step_of_ge (step_three_lt hκ) (by linarith)]
    ring
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  rw [hR, hsin, hcos]
  constructor <;> field_simp

/-! ### The vertical parts -/

/-- On the first vertical part the abscissa stays within `[1, 5 / 4]` and the ordinate
increases. -/
theorem profile_right_up {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : θ ∈ Set.Ico 0 (Real.pi / 4)) :
    1 ≤ Real.cos θ / profR κ θ ∧ Real.cos θ / profR κ θ ≤ 5 / 4 ∧
      0 < deriv (fun t => Real.sin t / profR κ t) θ := by
  obtain ⟨h0, hθ⟩ := h
  have hp := Real.pi_pos
  have hpos : 0 < profR κ θ := profR_pos hκ ⟨h0, by linarith⟩
  obtain ⟨hA, hB⟩ := window_one hκ (t := θ) (by linarith)
  obtain ⟨dA, dB⟩ := hasDerivAt_window_one hκ (θ := θ) (by linarith)
  have hs0 : 0 ≤ step (Real.arctan (4 / 5)) (Real.pi / 4) θ := step_nonneg _ _ _
  have hs1 : step (Real.arctan (4 / 5)) (Real.pi / 4) θ < 1 := step_lt_one_of_lt step_one_lt hθ
  have hd0 : 0 ≤ deriv (step (Real.arctan (4 / 5)) (Real.pi / 4)) θ :=
    deriv_step_nonneg step_one_lt θ
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hnc : Real.sin θ ≤ Real.cos θ := sin_le_cos (by linarith) hθ.le
  have hR : profR κ θ = (1 - step (Real.arctan (4 / 5)) (Real.pi / 4) θ) * Real.cos θ +
      step (Real.arctan (4 / 5)) (Real.pi / 4) θ * Real.sin θ := by
    unfold profR
    rw [hA, hB]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, hR]
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hnc)]
  · rw [div_le_iff₀ hpos, hR]
    rcases le_or_gt θ (Real.arctan (4 / 5)) with c | c
    · rw [step_of_le step_one_lt c]
      linarith
    · have h45 := mul_cos_le_sin (x := 4 / 5) (θ := θ) c.le (by linarith [arctan_const_pos])
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h45), mul_nonneg (sub_nonneg.mpr hs1.le) hc.le]
  · rw [deriv_sin_div_profR dA dB hpos.ne', hA]
    apply div_pos _ (pow_pos hpos 2)
    nlinarith [mul_nonneg (mul_nonneg hd0 hn) (sub_nonneg.mpr hnc)]

/-- The left vertical part before the angle `π`: the rounding after the second corner. -/
private theorem profile_left_down_of_lt {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (hθ : 3 * Real.pi / 4 < θ) (hθ' : θ < Real.pi) :
    -(5 / 4) ≤ Real.cos θ / profR κ θ ∧ Real.cos θ / profR κ θ ≤ -1 ∧
      deriv (fun t => Real.sin t / profR κ t) θ < 0 := by
  have hp := Real.pi_pos
  have ha := step_one_lt
  have ha0 := arctan_const_pos
  have hg0 := arctan_four_fifths_pos hκ
  have hpos : 0 < profR κ θ := profR_pos hκ ⟨by linarith, by linarith⟩
  obtain ⟨hA, hB⟩ := window_two hκ (t := θ) (by linarith) (by linarith)
  obtain ⟨dA, dB⟩ := hasDerivAt_window_two hκ (θ := θ) (by linarith) (by linarith)
  have hs0 : 0 < step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ :=
    step_pos_of_lt step_two_lt hθ
  have hs1 : step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ ≤ 1 := step_le_one _ _ _
  have hd0 : 0 ≤ deriv (step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5))) θ :=
    deriv_step_nonneg step_two_lt θ
  have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ'
  have hcn : Real.cos θ + Real.sin θ ≤ 0 := cos_add_sin_nonpos hθ.le (by linarith)
  have hR : profR κ θ = -step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ * Real.cos θ +
      (1 - step (3 * Real.pi / 4) (Real.pi - Real.arctan (4 / 5)) θ) * Real.sin θ := by
    unfold profR
    rw [hA, hB]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, hR]
    rcases le_or_gt (Real.pi - Real.arctan (4 / 5)) θ with c | c
    · rw [step_of_ge step_two_lt c]
      linarith
    · have h45 := mul_cos_le_sin (x := 4 / 5) (θ := Real.pi - θ) (by linarith) (by linarith)
      rw [Real.cos_pi_sub, Real.sin_pi_sub] at h45
      have e : (0 : ℝ) ≤ 4 * Real.cos θ + 5 * Real.sin θ := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) e, mul_nonneg hs0.le (neg_nonneg.mpr hc.le)]
  · rw [div_le_iff₀ hpos, hR]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (neg_nonneg.mpr hcn)]
  · rw [deriv_sin_div_profR dA dB hpos.ne', hA]
    apply div_neg_of_neg_of_pos _ (pow_pos hpos 2)
    nlinarith [mul_nonneg (mul_nonneg hd0 hn.le) (neg_nonneg.mpr hcn)]

/-- The left vertical part from the angle `π` on: the rounding before the third corner. -/
private theorem profile_left_down_of_ge {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (hθ : Real.pi ≤ θ) (hθ' : θ < Real.pi + Real.arctan κ) :
    -(5 / 4) ≤ Real.cos θ / profR κ θ ∧ Real.cos θ / profR κ θ ≤ -1 ∧
      deriv (fun t => Real.sin t / profR κ t) θ < 0 := by
  have hp := Real.pi_pos
  have ha := step_one_lt
  have ha0 := arctan_const_pos
  have hb := arctan_lt_half κ
  have hb0 : 0 < Real.arctan κ := Real.arctan_pos.mpr hκ
  have hg0 := arctan_four_fifths_pos hκ
  have hpos : 0 < profR κ θ := profR_pos hκ ⟨by linarith, by linarith⟩
  obtain ⟨hA, hB⟩ := window_three κ (t := θ) (by linarith) (by linarith)
  obtain ⟨dA, dB⟩ := hasDerivAt_window_three κ (θ := θ) (by linarith) (by linarith)
  have hs0 : 0 ≤ step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ :=
    step_nonneg _ _ _
  have hs1 : step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ < 1 :=
    step_lt_one_of_lt (step_three_lt hκ) hθ'
  have hd0 : 0 ≤ deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ :=
    deriv_step_nonneg (step_three_lt hκ) θ
  have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hn : Real.sin θ ≤ 0 := sin_nonpos hθ (by linarith)
  -- the ordinate divided by `κ`
  have hκc : κ * Real.cos θ ≤ Real.sin θ := by
    have := sin_le_mul_cos (x := κ) (θ := θ - Real.pi) (by linarith) (by linarith)
    rw [Real.cos_sub_pi, Real.sin_sub_pi] at this
    linarith
  have hm : Real.sin θ / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hκ.le
  have hcm : Real.cos θ ≤ Real.sin θ / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hR : profR κ θ =
      -(1 - step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ) * Real.cos θ -
        step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ) θ *
          (Real.sin θ / κ) := by
    unfold profR
    rw [hA, hB]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, hR]
    rcases le_or_gt θ (Real.pi + Real.arctan (4 * κ / 5)) with c | c
    · rw [step_of_le (step_three_lt hκ) c]
      linarith
    · have h45 := mul_cos_le_sin (x := 4 * κ / 5) (θ := θ - Real.pi) (by linarith)
        (by linarith)
      rw [Real.cos_sub_pi, Real.sin_sub_pi] at h45
      have e : Real.sin θ / κ ≤ 4 / 5 * Real.cos θ := by
        rw [div_le_iff₀ hκ]
        linarith
      have e' : (0 : ℝ) ≤ 4 * Real.cos θ - 5 * (Real.sin θ / κ) := by linarith
      nlinarith [mul_nonneg hs0 e', mul_nonneg (sub_nonneg.mpr hs1.le) (neg_nonneg.mpr hc.le)]
  · rw [div_le_iff₀ hpos, hR]
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hcm)]
  · rw [deriv_sin_div_profR dA dB hpos.ne', hA]
    apply div_neg_of_neg_of_pos _ (pow_pos hpos 2)
    have e : Real.sin θ *
        (deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ *
            Real.cos θ +
          -deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ / κ *
            Real.sin θ) =
        deriv (step (Real.pi + Real.arctan (4 * κ / 5)) (Real.pi + Real.arctan κ)) θ *
          (-Real.sin θ) * (Real.sin θ / κ - Real.cos θ) := by
      ring
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hd0 (neg_nonneg.mpr hn)) (sub_nonneg.mpr hcm)]

/-- On the left vertical part the abscissa stays within `[-5 / 4, -1]` and the ordinate
decreases. -/
theorem profile_left_down {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (h : θ ∈ Set.Ioo (3 * Real.pi / 4) (Real.pi + Real.arctan κ)) :
    -(5 / 4) ≤ Real.cos θ / profR κ θ ∧ Real.cos θ / profR κ θ ≤ -1 ∧
      deriv (fun t => Real.sin t / profR κ t) θ < 0 := by
  rcases lt_or_ge θ Real.pi with c | c
  · exact profile_left_down_of_lt hκ h.1 c
  · exact profile_left_down_of_ge hκ c h.2

/-- On the last vertical part the abscissa stays within `[κ, 5 κ / 4]` and the ordinate
increases. -/
theorem profile_return_up {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (h : θ ∈ Set.Ioc (7 * Real.pi / 4) (2 * Real.pi)) :
    κ ≤ Real.cos θ / profR κ θ ∧ Real.cos θ / profR κ θ ≤ 5 / 4 * κ ∧
      0 < deriv (fun t => Real.sin t / profR κ t) θ := by
  obtain ⟨hθ, hθ'⟩ := h
  have hp := Real.pi_pos
  have ha := step_one_lt
  have ha0 := arctan_const_pos
  have hb := arctan_lt_half κ
  have hpos : 0 < profR κ θ := profR_pos hκ ⟨by linarith, hθ'⟩
  obtain ⟨hA, hB⟩ := window_four hκ (t := θ) (by linarith)
  obtain ⟨dA, dB⟩ := hasDerivAt_window_four hκ (θ := θ) (by linarith)
  have hs0 : 0 < step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ :=
    step_pos_of_lt step_four_lt hθ
  have hs1 : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ ≤ 1 :=
    step_le_one _ _ _
  have hd0 : 0 ≤ deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ :=
    deriv_step_nonneg step_four_lt θ
  have hc : 0 < Real.cos θ := cos_pos (by linarith) (by linarith)
  have hn : Real.sin θ ≤ 0 := sin_nonpos (by linarith) hθ'
  have hcn : 0 ≤ Real.cos θ + Real.sin θ := cos_add_sin_nonneg hθ.le (by linarith)
  have hR : κ * profR κ θ =
      step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ * Real.cos θ -
        (1 - step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ) * Real.sin θ := by
    unfold profR
    rw [hA, hB]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, hR]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hcn]
  · rw [div_le_iff₀ hpos, mul_assoc, hR]
    rcases le_or_gt (2 * Real.pi - Real.arctan (4 / 5)) θ with c | c
    · rw [step_of_ge step_four_lt c]
      linarith
    · have h45 := mul_cos_le_sin (x := 4 / 5) (θ := 2 * Real.pi - θ) (by linarith)
        (by linarith)
      rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub] at h45
      have e : (0 : ℝ) ≤ -(4 * Real.cos θ) - 5 * Real.sin θ := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) e, mul_nonneg hs0.le hc.le]
  · rw [deriv_sin_div_profR dA dB hpos.ne', hA]
    apply div_pos _ (pow_pos hpos 2)
    have e : step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ / κ -
        Real.sin θ *
          (deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ / κ *
              Real.cos θ +
            deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ / κ *
              Real.sin θ) =
        (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5)) θ +
          deriv (step (7 * Real.pi / 4) (2 * Real.pi - Real.arctan (4 / 5))) θ *
            (-Real.sin θ) * (Real.cos θ + Real.sin θ)) / κ := by
      ring
    rw [e]
    apply div_pos _ hκ
    nlinarith [mul_nonneg (mul_nonneg hd0 (neg_nonneg.mpr hn)) hcn]

/-! ### The horizontal parts -/

/-- On the top part the ordinate is `1` and the abscissa decreases. -/
theorem profile_top {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (h : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    Real.sin θ / profR κ θ = 1 ∧ deriv (fun t => Real.cos t / profR κ t) θ < 0 := by
  obtain ⟨hθ, hθ'⟩ := h
  have hp := Real.pi_pos
  obtain ⟨hA, hB⟩ := window_one hκ (t := θ) hθ'.le
  obtain ⟨dA, dB⟩ := hasDerivAt_window_one hκ (θ := θ) hθ'
  rw [step_of_ge step_one_lt hθ.le] at hA hB
  rw [deriv_step_of_gt step_one_lt hθ] at dA dB
  have hn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : profR κ θ = Real.sin θ := by
    unfold profR
    rw [hA, hB]
    ring
  refine ⟨by rw [hR, div_self hn.ne'], ?_⟩
  rw [deriv_cos_div_profR dA dB (by rw [hR]; exact hn.ne'), hB, hR]
  apply div_neg_of_neg_of_pos _ (pow_pos hn 2)
  norm_num

/-- On the bottom part the ordinate is `-κ` and the abscissa increases. -/
theorem profile_bottom {κ : ℝ} (hκ : 0 < κ) {θ : ℝ}
    (h : θ ∈ Set.Ioo (Real.pi + Real.arctan κ) (7 * Real.pi / 4)) :
    Real.sin θ / profR κ θ = -κ ∧ 0 < deriv (fun t => Real.cos t / profR κ t) θ := by
  obtain ⟨hθ, hθ'⟩ := h
  have hp := Real.pi_pos
  have ha0 := arctan_const_pos
  have hb0 : 0 < Real.arctan κ := Real.arctan_pos.mpr hκ
  obtain ⟨hA, hB⟩ := window_three κ (t := θ) (by linarith) hθ'.le
  obtain ⟨dA, dB⟩ := hasDerivAt_window_three κ (θ := θ) (by linarith) hθ'
  rw [step_of_ge (step_three_lt hκ) hθ.le] at hA hB
  rw [deriv_step_of_gt (step_three_lt hκ) hθ] at dA dB
  have hn : Real.sin θ < 0 := sin_neg (by linarith) (by linarith)
  have hR : profR κ θ = -Real.sin θ / κ := by
    unfold profR
    rw [hA, hB]
    ring
  have hpos : 0 < profR κ θ := by
    rw [hR]
    exact div_pos (neg_pos.mpr hn) hκ
  refine ⟨?_, ?_⟩
  · have hn' : Real.sin θ ≠ 0 := hn.ne
    rw [hR]
    field_simp
  · rw [deriv_cos_div_profR dA dB hpos.ne', hB]
    apply div_pos _ (pow_pos hpos 2)
    have e : -(-1 / κ) - Real.cos θ * (0 * Real.cos θ + -0 / κ * Real.sin θ) = 1 / κ := by
      ring
    rw [e]
    positivity

/-! ### The inverse radius -/

/-- At the beginning the profile is the line `x = 1`: the inverse radius is `cos θ`. -/
theorem profR_of_le {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : θ ≤ Real.arctan (4 / 5)) :
    profR κ θ = Real.cos θ := by
  unfold profR
  rw [profA_of_le hκ h, profB_of_le hκ h]
  ring

/-- At the end the profile is the line `x = κ`: the inverse radius is `cos θ / κ`. -/
theorem profR_of_ge {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (h : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ) :
    profR κ θ = Real.cos θ / κ := by
  unfold profR
  rw [profA_of_ge hκ h, profB_of_ge hκ h]
  ring

end GridProfile

end Braid
