/-
A complex function of the cube whose zero set is the bigon of the graph of a local modification.
-/
import Canon.RibbonGraph.Boundary
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Complex.Basic

/-!
# A complex function vanishing on the bigon of a modification

The graph `Γ_α` of a local modification, drawn in the cube by `RibbonDiagramB.figure`, has two
coupons joined by two ribbons, which lie in the plane `x = 1 / 2` on the curves
`y = 1 / 2 ∓ w(t)` for the heights `1 / 3 ≤ t ≤ 2 / 3`, where `w` is `CGP.bigonWidth`.  This
file gives a continuous complex function `CGP.bigonFunction` of space which is `1` outside the
open cube and whose zero set is a closed curve: the two ribbons, closed by two arcs of a circle
inside the squares of the two coupons.  Along each ribbon the function is differentiable, and
its derivative is an isomorphism across the ribbon, orientation-preserving for the ribbon
`y = 1 / 2 - w(t)` and orientation-reversing for the ribbon `y = 1 / 2 + w(t)`, both directed
upwards.

## Main definitions and results

* `CGP.bigonWidth`, `CGP.bigonSlope`: the half width of the bigon at the height `t`, and its
  derivative.
* `CGP.bigonFunction`: the function.
* `CGP.bigonFunction_eq_one_of_notMem_openCube`: it is `1` outside the open cube.
* `CGP.bigonFunction_eq_zero_iff`: its zero set.
* `CGP.hasFDerivAt_bigonFunction_left`, `CGP.hasFDerivAt_bigonFunction_right`: its derivative
  along the two ribbons.
-/

open Set RibbonGraphB
open scoped Topology

noncomputable section

namespace CGP

/-- The half width of the bigon at the height `t`: `1 / 8` near the two coupons, at the heights
`t ≤ 7 / 18` and `t ≥ 11 / 18`, and `1 / 4` in the middle. -/
def bigonWidth (t : ℝ) : ℝ :=
  1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * t - 2) / 8 - smoothStep (1 / 3) (2 / 3) (6 * t - 3) / 8

/-- The derivative of the half width of the bigon. -/
def bigonSlope (t : ℝ) : ℝ :=
  3 / 4 * (deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 2) -
    deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 3))

/-- The two levels of the step are in order. -/
private theorem step_lt : (1 / 3 : ℝ) < 2 / 3 := by norm_num

/-- The half width of the bigon is differentiable, with derivative `CGP.bigonSlope`. -/
theorem hasDerivAt_bigonWidth (t : ℝ) : HasDerivAt bigonWidth (bigonSlope t) t := by
  have hd : Differentiable ℝ (smoothStep (1 / 3) (2 / 3)) :=
    (contDiff_smoothStep _ _).differentiable (by simp)
  have h1 : HasDerivAt (fun s : ℝ => 6 * s - 2) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).sub_const 2
  have h2 : HasDerivAt (fun s : ℝ => 6 * s - 3) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).sub_const 3
  have h3 : HasDerivAt (smoothStep (1 / 3) (2 / 3) ∘ fun s : ℝ => 6 * s - 2)
      (deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 2) * 6) t :=
    HasDerivAt.comp t (hd (6 * t - 2)).hasDerivAt h1
  have h4 : HasDerivAt (smoothStep (1 / 3) (2 / 3) ∘ fun s : ℝ => 6 * s - 3)
      (deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 3) * 6) t :=
    HasDerivAt.comp t (hd (6 * t - 3)).hasDerivAt h2
  have h5 : HasDerivAt bigonWidth
      (deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 2) * 6 / 8 -
        deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 3) * 6 / 8) t :=
    ((h3.div_const 8).const_add (1 / 8)).sub (h4.div_const 8)
  have e : bigonSlope t = deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 2) * 6 / 8 -
      deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 3) * 6 / 8 := by
    unfold bigonSlope
    ring
  rw [e]
  exact h5

/-- Below the middle height the half width is given by the first step. -/
theorem bigonWidth_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    bigonWidth t = 1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * t - 2) / 8 := by
  unfold bigonWidth
  rw [smoothStep_of_le step_lt (by linarith : 6 * t - 3 ≤ 1 / 3)]
  ring

/-- Above the middle height the half width is given by the second step. -/
theorem bigonWidth_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    bigonWidth t = 1 / 4 - smoothStep (1 / 3) (2 / 3) (6 * t - 3) / 8 := by
  unfold bigonWidth
  rw [smoothStep_of_ge step_lt (by linarith : (2 / 3 : ℝ) ≤ 6 * t - 2)]
  ring

/-- The half width of the bigon lies between `1 / 8` and `1 / 4`. -/
theorem bigonWidth_mem (t : ℝ) : bigonWidth t ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [bigonWidth_of_le ht]
    have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (6 * t - 2)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (6 * t - 2)
    exact ⟨by linarith, by linarith⟩
  · rw [bigonWidth_of_ge ht]
    have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (6 * t - 3)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (6 * t - 3)
    exact ⟨by linarith, by linarith⟩

/-- Below the middle height the slope is given by the first step. -/
theorem bigonSlope_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    bigonSlope t = 3 / 4 * deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 2) := by
  unfold bigonSlope
  rw [deriv_smoothStep_of_lt step_lt (by linarith : 6 * t - 3 < 1 / 3), sub_zero]

/-- Above the middle height the slope is given by the second step. -/
theorem bigonSlope_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    bigonSlope t = -(3 / 4 * deriv (smoothStep (1 / 3) (2 / 3)) (6 * t - 3)) := by
  unfold bigonSlope
  rw [deriv_smoothStep_of_gt step_lt (by linarith : (2 / 3 : ℝ) < 6 * t - 2)]
  ring

/-- Near the two coupons the half width is `1 / 8`. -/
private theorem bigonWidth_of_outer {t : ℝ} (ht : t ≤ 7 / 18 ∨ 11 / 18 ≤ t) :
    bigonWidth t = 1 / 8 := by
  rcases ht with ht | ht
  · rw [bigonWidth_of_le (by linarith),
      smoothStep_of_le step_lt (by linarith : 6 * t - 2 ≤ 1 / 3)]
    ring
  · rw [bigonWidth_of_ge (by linarith),
      smoothStep_of_ge step_lt (by linarith : (2 / 3 : ℝ) ≤ 6 * t - 3)]
    ring

/-- The half width of the bigon is a continuous function of the height. -/
private theorem continuous_bigonWidth : Continuous bigonWidth :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_bigonWidth t).continuousAt

/-- The square of the half width of the bigon, cut off by a circle inside the coupons: it is
the square of `CGP.bigonWidth` at the heights of the two ribbons, and negative at the heights
`t ≤ 1 / 6` and `t ≥ 5 / 6`, below the first coupon and above the second. -/
def bigonCap (t : ℝ) : ℝ :=
  min (bigonWidth t ^ 2) (5 / 64 - (t - 1 / 2) ^ 2)

/-- The function whose zero set in the plane `x = 1 / 2` is the bigon. -/
def bigonLevel (q : ℝ × ℝ × ℝ) : ℝ :=
  (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2 - bigonCap q.2.2

/-- A continuous complex function of space which is `1` outside the open cube and whose zero
set is the bigon: the closed curve `x = 1 / 2`, `(y - 1 / 2) ^ 2 = bigonCap t`. -/
def bigonFunction (q : ℝ × ℝ × ℝ) : ℂ :=
  ⟨min (8 * bigonLevel q) 1, (q.1 - 1 / 2) * max 0 (1 - 8 * bigonLevel q)⟩

/-- The cap is a continuous function of the height. -/
private theorem continuous_bigonCap : Continuous bigonCap := by
  unfold bigonCap
  exact (continuous_bigonWidth.pow 2).min
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))

/-- The level function of the bigon is continuous. -/
private theorem continuous_bigonLevel : Continuous bigonLevel := by
  unfold bigonLevel
  exact (((continuous_fst.sub continuous_const).pow 2).add
    (((continuous_fst.comp continuous_snd).sub continuous_const).pow 2)).sub
    (continuous_bigonCap.comp (continuous_snd.comp continuous_snd))

/-- The function is continuous. -/
theorem continuous_bigonFunction : Continuous bigonFunction := by
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => min (8 * bigonLevel q) 1 :=
    (continuous_const.mul continuous_bigonLevel).min continuous_const
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - 1 / 2) * max 0 (1 - 8 * bigonLevel q) :=
    (continuous_fst.sub continuous_const).mul
      (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_bigonLevel)))
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The cap is at most `1 / 16`. -/
theorem bigonCap_le (t : ℝ) : bigonCap t ≤ 1 / 16 := by
  have h := bigonWidth_mem t
  have h1 : bigonWidth t ^ 2 ≤ 1 / 16 := by nlinarith [h.1, h.2]
  exact (min_le_left _ _).trans h1

/-- The function is `1` outside the open cube. -/
theorem bigonFunction_eq_one_of_notMem_openCube {q : ℝ × ℝ × ℝ} (hq : q ∉ openCube) :
    bigonFunction q = 1 := by
  have hρ : 1 / 8 ≤ bigonLevel q := by
    by_contra hlt
    rw [not_le] at hlt
    apply hq
    have hcap := bigonCap_le q.2.2
    have hcap2 : bigonCap q.2.2 ≤ 5 / 64 - (q.2.2 - 1 / 2) ^ 2 := min_le_right _ _
    unfold bigonLevel at hlt
    have hx : (q.1 - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (q.2.1 - 1 / 2)]
    have hy : (q.2.1 - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (q.1 - 1 / 2)]
    have ht : (q.2.2 - 1 / 2) ^ 2 < 1 / 4 := by
      nlinarith [sq_nonneg (q.1 - 1 / 2), sq_nonneg (q.2.1 - 1 / 2)]
    have key : ∀ s : ℝ, (s - 1 / 2) ^ 2 < 1 / 4 → s ∈ Ioo (0 : ℝ) 1 := by
      intro s hs
      constructor <;> nlinarith
    exact ⟨⟨key _ hx, key _ hy⟩, key _ ht⟩
  unfold bigonFunction
  rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  rfl

/-- The zero set of the function. -/
theorem bigonFunction_eq_zero_iff {q : ℝ × ℝ × ℝ} :
    bigonFunction q = 0 ↔ q.1 = 1 / 2 ∧ (q.2.1 - 1 / 2) ^ 2 = bigonCap q.2.2 := by
  unfold bigonFunction
  rw [Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have hρ : bigonLevel q = 0 := by
      rcases min_choice (8 * bigonLevel q) 1 with h | h
      · rw [h] at h1
        linarith
      · rw [h] at h1
        exact absurd h1 one_ne_zero
    rw [hρ, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one] at h2
    have hx : q.1 = 1 / 2 := by linarith
    refine ⟨hx, ?_⟩
    unfold bigonLevel at hρ
    rw [hx] at hρ
    nlinarith
  · rintro ⟨hx, hy⟩
    have hρ : bigonLevel q = 0 := by
      unfold bigonLevel
      rw [hx, hy]
      ring
    rw [hρ, hx]
    simp

/-- At the heights of the two ribbons the square of the half width is below the circle. -/
private theorem bigonWidth_sq_lt {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    bigonWidth t ^ 2 < 5 / 64 - (t - 1 / 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := ht
  by_cases ho : t ≤ 7 / 18 ∨ 11 / 18 ≤ t
  · rw [bigonWidth_of_outer ho]
    nlinarith
  · rw [not_or, not_le, not_le] at ho
    have h := bigonWidth_mem t
    have hw : bigonWidth t ^ 2 ≤ 1 / 16 := by nlinarith [h.1, h.2]
    nlinarith [ho.1, ho.2]

/-- At the heights of the two ribbons the cap is the square of the half width. -/
theorem bigonCap_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    bigonCap t = bigonWidth t ^ 2 :=
  min_eq_left (bigonWidth_sq_lt ht).le

/-- Below the first coupon and above the second the cap is negative. -/
theorem bigonCap_neg {t : ℝ} (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) : bigonCap t < 0 := by
  have h : 5 / 64 - (t - 1 / 2) ^ 2 < 0 := by
    rcases ht with ht | ht <;> nlinarith
  exact (min_le_right _ _).trans_lt h

/-- The function does not vanish on the axis of the cube below the first coupon and above the
second. -/
theorem bigonFunction_axis_ne_zero {t : ℝ} (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) :
    bigonFunction (1 / 2, 1 / 2, t) ≠ 0 := by
  intro h
  have h2 := (bigonFunction_eq_zero_iff.1 h).2
  have h3 := bigonCap_neg ht
  simp only [sub_self] at h2
  nlinarith

/-- The derivative of the function along the ribbon `y = 1 / 2 - w(t)`. -/
def bigonDerivLeft (t : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
  (-16 * bigonWidth t) • (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    bigonSlope t • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (1 : ℂ)) +
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight Complex.I

/-- The two components of the derivative along the ribbon `y = 1 / 2 - w(t)`. -/
theorem bigonDerivLeft_apply (t : ℝ) (ξ : ℝ × ℝ × ℝ) :
    bigonDerivLeft t ξ = ⟨-16 * bigonWidth t * (ξ.2.1 + bigonSlope t * ξ.2.2), ξ.1⟩ := by
  unfold bigonDerivLeft
  apply Complex.ext
  · simp
    ring
  · simp

/-- The derivative of the function along the ribbon `y = 1 / 2 + w(t)`. -/
def bigonDerivRight (t : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
  (16 * bigonWidth t) • (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
    bigonSlope t • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (1 : ℂ)) +
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight Complex.I

/-- The two components of the derivative along the ribbon `y = 1 / 2 + w(t)`. -/
theorem bigonDerivRight_apply (t : ℝ) (ξ : ℝ × ℝ × ℝ) :
    bigonDerivRight t ξ = ⟨16 * bigonWidth t * (ξ.2.1 - bigonSlope t * ξ.2.2), ξ.1⟩ := by
  unfold bigonDerivRight
  apply Complex.ext <;> simp

/-- **The function near a point of a ribbon.**  Let `q₀ = (1 / 2, y₀, t)` be a point with
`1 / 3 ≤ t ≤ 2 / 3` and `(y₀ - 1 / 2) ^ 2 = w(t) ^ 2`.  Then the function is differentiable at
`q₀`, with derivative `ξ ↦ (16 (y₀ - 1 / 2) ξ_y - 16 w(t) w'(t) ξ_t, ξ_x)`. -/
private theorem hasFDerivAt_bigonFunction_aux {q₀ : ℝ × ℝ × ℝ}
    (ht : q₀.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hx₀ : q₀.1 = 1 / 2)
    (hy₀ : (q₀.2.1 - 1 / 2) ^ 2 = bigonWidth q₀.2.2 ^ 2) {D : ℝ × ℝ × ℝ →L[ℝ] ℂ}
    (hD : ∀ ξ : ℝ × ℝ × ℝ, D ξ = ⟨16 * (q₀.2.1 - 1 / 2) * ξ.2.1 -
      16 * bigonWidth q₀.2.2 * bigonSlope q₀.2.2 * ξ.2.2, ξ.1⟩) :
    HasFDerivAt bigonFunction D q₀ := by
  -- the coordinates
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q₀ :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q₀ :=
    hasFDerivAt_fst.comp q₀ hasFDerivAt_snd
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q₀ :=
    hasFDerivAt_snd.comp q₀ hasFDerivAt_snd
  have hw : HasFDerivAt (bigonWidth ∘ fun q : ℝ × ℝ × ℝ => q.2.2)
      (bigonSlope q₀.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q₀ :=
    HasDerivAt.comp_hasFDerivAt q₀ (hasDerivAt_bigonWidth q₀.2.2) hz
  -- the level function with the square of the width in place of the cap
  set ρ : ℝ × ℝ × ℝ → ℝ := fun q =>
    (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2 - bigonWidth q.2.2 ^ 2 with hρ
  obtain ⟨R, hR, hRapp⟩ : ∃ R : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt ρ R q₀ ∧
      ∀ ξ : ℝ × ℝ × ℝ, R ξ = 2 * (q₀.2.1 - 1 / 2) * ξ.2.1 -
        2 * bigonWidth q₀.2.2 * bigonSlope q₀.2.2 * ξ.2.2 := by
    refine ⟨_, (((hx.sub_const (1 / 2)).pow 2).add ((hy.sub_const (1 / 2)).pow 2)).sub (hw.pow 2),
      fun ξ => ?_⟩
    simp [hx₀]
    ring
  have hρ0 : ρ q₀ = 0 := by
    simp only [hρ]
    rw [hy₀, hx₀]
    ring
  -- near the point the function is given by `ρ`
  have hcap : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, bigonLevel q = ρ q := by
    have h1 : ∀ᶠ s in 𝓝 q₀.2.2, bigonWidth s ^ 2 < 5 / 64 - (s - 1 / 2) ^ 2 := by
      have hc : Continuous fun s : ℝ => 5 / 64 - (s - 1 / 2) ^ 2 - bigonWidth s ^ 2 :=
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sub
          (continuous_bigonWidth.pow 2)
      have hpos : (0 : ℝ) < 5 / 64 - (q₀.2.2 - 1 / 2) ^ 2 - bigonWidth q₀.2.2 ^ 2 := by
        linarith [bigonWidth_sq_lt ht]
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with s hs
      linarith
    have h2 : Filter.Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) (𝓝 q₀) (𝓝 q₀.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt
    filter_upwards [h2.eventually h1] with q hq
    simp only [bigonLevel, bigonCap, hρ]
    rw [min_eq_left hq.le]
  have hsmall : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, 8 * ρ q < 1 := by
    have hc : ContinuousAt (fun q => 8 * ρ q) q₀ := (hR.const_mul 8).continuousAt
    have h0 : 8 * ρ q₀ < 1 := by rw [hρ0]; norm_num
    exact hc.eventually (gt_mem_nhds h0)
  have heq : bigonFunction =ᶠ[𝓝 q₀] fun q =>
      (8 * ρ q) • (1 : ℂ) + ((q.1 - 1 / 2) * (1 - 8 * ρ q)) • Complex.I := by
    filter_upwards [hcap, hsmall] with q h1 h2
    unfold bigonFunction
    rw [h1, min_eq_left h2.le, max_eq_right (by linarith)]
    apply Complex.ext <;> simp
  -- the derivative of the model
  have hre : HasFDerivAt (fun q => (8 * ρ q) • (1 : ℂ)) (((8 : ℝ) • R).smulRight (1 : ℂ)) q₀ :=
    (hR.const_mul 8).smul_const (1 : ℂ)
  have him : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((q.1 - 1 / 2) * (1 - 8 * ρ q)) • Complex.I)
      (((q₀.1 - 1 / 2) • (-((8 : ℝ) • R)) +
        (1 - 8 * ρ q₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight Complex.I) q₀ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => 1 - 8 * ρ q) (-((8 : ℝ) • R)) q₀ :=
      (hR.const_mul 8).const_sub 1
    exact ((hx.sub_const (1 / 2)).mul h1).smul_const Complex.I
  have hsum := hre.add him
  have hDeq : D = ((8 : ℝ) • R).smulRight (1 : ℂ) +
      ((q₀.1 - 1 / 2) • (-((8 : ℝ) • R)) +
        (1 - 8 * ρ q₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight Complex.I := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    rw [hD ξ, hρ0, hx₀]
    apply Complex.ext
    · simp [hRapp]
      ring
    · simp [hRapp]
  rw [hDeq]
  exact hsum.congr_of_eventuallyEq heq

/-- Along the ribbon `y = 1 / 2 - w(t)`, `1 / 3 ≤ t ≤ 2 / 3`, the function is differentiable. -/
theorem hasFDerivAt_bigonFunction_left {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    HasFDerivAt bigonFunction (bigonDerivLeft t) (1 / 2, 1 / 2 - bigonWidth t, t) := by
  refine hasFDerivAt_bigonFunction_aux (q₀ := (1 / 2, 1 / 2 - bigonWidth t, t)) ht rfl ?_
    fun ξ => ?_
  · show (1 / 2 - bigonWidth t - 1 / 2) ^ 2 = bigonWidth t ^ 2
    ring
  · rw [bigonDerivLeft_apply]
    apply Complex.ext
    · show -16 * bigonWidth t * (ξ.2.1 + bigonSlope t * ξ.2.2) =
        16 * (1 / 2 - bigonWidth t - 1 / 2) * ξ.2.1 - 16 * bigonWidth t * bigonSlope t * ξ.2.2
      ring
    · rfl

/-- Along the ribbon `y = 1 / 2 + w(t)`, `1 / 3 ≤ t ≤ 2 / 3`, the function is differentiable. -/
theorem hasFDerivAt_bigonFunction_right {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    HasFDerivAt bigonFunction (bigonDerivRight t) (1 / 2, 1 / 2 + bigonWidth t, t) := by
  refine hasFDerivAt_bigonFunction_aux (q₀ := (1 / 2, 1 / 2 + bigonWidth t, t)) ht rfl ?_
    fun ξ => ?_
  · show (1 / 2 + bigonWidth t - 1 / 2) ^ 2 = bigonWidth t ^ 2
    ring
  · rw [bigonDerivRight_apply]
    apply Complex.ext
    · show 16 * bigonWidth t * (ξ.2.1 - bigonSlope t * ξ.2.2) =
        16 * (1 / 2 + bigonWidth t - 1 / 2) * ξ.2.1 - 16 * bigonWidth t * bigonSlope t * ξ.2.2
      ring
    · rfl

/-- Across the ribbon `y = 1 / 2 - w(t)` the derivative preserves orientation. -/
theorem bigonDerivLeft_det (t : ℝ) (u₁ u₂ : ℝ × ℝ × ℝ) :
    (bigonDerivLeft t u₁).re * (bigonDerivLeft t u₂).im -
        (bigonDerivLeft t u₁).im * (bigonDerivLeft t u₂).re =
      16 * bigonWidth t * det3 u₁ u₂ (0, -bigonSlope t, 1) := by
  rw [bigonDerivLeft_apply, bigonDerivLeft_apply]
  simp only [det3]
  ring

/-- Across the ribbon `y = 1 / 2 + w(t)` the derivative reverses orientation. -/
theorem bigonDerivRight_det (t : ℝ) (u₁ u₂ : ℝ × ℝ × ℝ) :
    (bigonDerivRight t u₁).re * (bigonDerivRight t u₂).im -
        (bigonDerivRight t u₁).im * (bigonDerivRight t u₂).re =
      -(16 * bigonWidth t) * det3 u₁ u₂ (0, bigonSlope t, 1) := by
  rw [bigonDerivRight_apply, bigonDerivRight_apply]
  simp only [det3]
  ring

end CGP
