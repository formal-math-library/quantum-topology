/-
A closed angular one-form on the punctured plane in two factors, and its cut-off.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.DiscPeriod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The angular step

A smooth function of the direction in the plane is `0` in a sector about the negative axis and `1`
in one about the positive axis, and the indicator of the lower half plane is smoothed where it is
constant.  Their product is a closed one-form on the punctured plane which vanishes on the upper
half plane and has total `1` counterclockwise.  Cut off near the origin it is a smooth one-form
whose rotation lives in a disc and has integral `-1` there, after a change of sign.

## Main definitions

* `FarTopology.InstantonClosed.Casson.angularStep`,
  `FarTopology.InstantonClosed.Casson.lowerStep`: the two factors.

## Main results

* `FarTopology.InstantonClosed.Casson.angularStep_cases`: the three regions.
* `FarTopology.InstantonClosed.Casson.exists_puncturePair`: the cut-off form.
-/

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The step of the direction from the negative to the positive axis. -/
def angularStep (v : E2) : ℝ :=
  Real.smoothTransition (2 * (v 0 / ‖v‖) + 1 / 2)

/-- The smoothed indicator of the lower half plane. -/
def lowerStep (v : E2) : ℝ :=
  Real.smoothTransition (-(2 * (v 1 / ‖v‖)))

/-- The direction is smooth off the origin. -/
theorem contDiffAt_coord_div_norm (i : Fin 2) {v : E2} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : E2 => w i / ‖w‖) v :=
  ((contDiff_euclidean.1 contDiff_id i).contDiffAt).div (contDiffAt_norm ℝ hv)
    (norm_ne_zero_iff.2 hv)

/-- The step is smooth off the origin. -/
theorem contDiffAt_angularStep {v : E2} (hv : v ≠ 0) : ContDiffAt ℝ ∞ angularStep v :=
  Real.smoothTransition.contDiff.contDiffAt.comp v
    ((contDiffAt_const.mul (contDiffAt_coord_div_norm 0 hv)).add contDiffAt_const)

/-- The smoothed indicator is smooth off the origin. -/
theorem contDiffAt_lowerStep {v : E2} (hv : v ≠ 0) : ContDiffAt ℝ ∞ lowerStep v :=
  Real.smoothTransition.contDiff.contDiffAt.comp v
    (contDiffAt_const.mul (contDiffAt_coord_div_norm 1 hv)).neg

/-- Near the negative axis the step is `0`. -/
theorem angularStep_eventuallyEq_zero {v : E2} (h : 4 * v 0 < -‖v‖) :
    angularStep =ᶠ[𝓝 v] fun _ => 0 := by
  have hev : ∀ᶠ w : E2 in 𝓝 v, 4 * w 0 < -‖w‖ :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h
  filter_upwards [hev] with w hw
  have hw0 : 0 < ‖w‖ := by
    refine lt_of_le_of_ne (norm_nonneg w) fun h0 => ?_
    have h00 : w = 0 := norm_eq_zero.1 h0.symm
    simp [h00] at hw
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : w 0 / ‖w‖ ≤ -(1 / 4) := by rw [div_le_iff₀ hw0]; linarith
  linarith

/-- Near the positive axis the step is `1`. -/
theorem angularStep_eventuallyEq_one {v : E2} (h : ‖v‖ < 4 * v 0) :
    angularStep =ᶠ[𝓝 v] fun _ => 1 := by
  have hev : ∀ᶠ w : E2 in 𝓝 v, ‖w‖ < 4 * w 0 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h
  filter_upwards [hev] with w hw
  have hw0 : 0 < ‖w‖ := by
    refine lt_of_le_of_ne (norm_nonneg w) fun h0 => ?_
    have h00 : w = 0 := norm_eq_zero.1 h0.symm
    simp [h00] at hw
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 / 4 ≤ w 0 / ‖w‖ := by rw [le_div_iff₀ hw0]; linarith
  linarith

/-- On the upper half plane the indicator is `0`. -/
theorem lowerStep_eq_zero {v : E2} (h : 0 ≤ v 1) : lowerStep v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 0 ≤ v 1 / ‖v‖ := div_nonneg h (norm_nonneg v)
    linarith)

/-- **The three regions** of the punctured plane: the step is `0`, it is `1`, or the point is
above the axis, or below it with the indicator `1`. -/
theorem angularStep_cases {v : E2} (hv : v ≠ 0) :
    angularStep =ᶠ[𝓝 v] (fun _ => 0) ∨ angularStep =ᶠ[𝓝 v] (fun _ => 1) ∨
      (0 < v 1) ∨ (v 1 < 0 ∧ lowerStep =ᶠ[𝓝 v] fun _ => 1) := by
  rcases lt_or_ge (4 * v 0) (-‖v‖) with h | h
  · exact Or.inl (angularStep_eventuallyEq_zero h)
  rcases lt_or_ge ‖v‖ (4 * v 0) with h' | h'
  · exact Or.inr (Or.inl (angularStep_eventuallyEq_one h'))
  refine Or.inr (Or.inr ?_)
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  rcases lt_or_ge 0 (v 1) with h1 | h1
  · exact Or.inl h1
  have hlow : 2 * v 1 < -‖v‖ := by nlinarith
  refine Or.inr ⟨by linarith, ?_⟩
  have hev : ∀ᶠ w : E2 in 𝓝 v, 2 * w 1 < -‖w‖ :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlow
  filter_upwards [hev] with w hw
  have hw0 : 0 < ‖w‖ := by
    refine lt_of_le_of_ne (norm_nonneg w) fun h0 => ?_
    have h00 : w = 0 := norm_eq_zero.1 h0.symm
    simp [h00] at hw
  refine Real.smoothTransition.one_of_one_le ?_
  have : w 1 / ‖w‖ ≤ -(1 / 2) := by rw [div_le_iff₀ hw0]; linarith
  linarith

/-- Minus the rotation of `W dP`. -/
def puncDensity (W P : E2 → ℝ) (v : E2) : ℝ :=
  fderiv ℝ (fun w => -(W w * fderiv ℝ P w (EuclideanSpace.single 1 1))) v
      (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun w => -(W w * fderiv ℝ P w (EuclideanSpace.single 0 1))) v
      (EuclideanSpace.single 1 1)

/-- Outside a disc, where the factors are those of the angular step, the rotation vanishes. -/
theorem puncDensity_eq_zero {W P : E2 → ℝ} (hP : ContDiff ℝ ∞ P) {v : E2} (hv : v ≠ 0)
    (hWv : W =ᶠ[𝓝 v] lowerStep) (hPv : P =ᶠ[𝓝 v] angularStep) : puncDensity W P v = 0 := by
  have hsym := (hP.contDiffAt (x := v)).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.2 le_top)
  have hDP : DifferentiableAt ℝ (fderiv ℝ P) v :=
    ((hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) v
  have h2 : ∀ u x, fderiv ℝ (fun w => -fderiv ℝ P w u) v x =
      -(fderiv ℝ (fderiv ℝ P) v x u) := fun u x => by
    rw [fderiv_fun_neg, fderiv_clm_apply hDP (differentiableAt_const u)]
    simp
  have hzero : ∀ u x, (fun w => -(W w * fderiv ℝ P w u)) =ᶠ[𝓝 v] (fun _ => 0) →
      fderiv ℝ (fun w => -(W w * fderiv ℝ P w u)) v x = 0 := fun u x h => by
    rw [h.fderiv_eq]
    simp
  -- both components fall in the same case
  rcases angularStep_cases hv with h | h | h | ⟨-, h⟩
  all_goals rw [puncDensity]
  iterate 2
    · have hh : ∀ u, (fun w => -(W w * fderiv ℝ P w u)) =ᶠ[𝓝 v] fun _ => 0 := fun u => by
        filter_upwards [(hPv.trans h).eventuallyEq_nhds] with w hw
        rw [hw.fderiv_eq]
        simp
      rw [hzero _ _ (hh _), hzero _ _ (hh _), sub_zero]
  · have hh : ∀ u, (fun w => -(W w * fderiv ℝ P w u)) =ᶠ[𝓝 v] fun _ => 0 := fun u => by
      filter_upwards [hWv, (isOpen_lt (g := fun w : E2 => w 1)
        continuous_const (by fun_prop)).mem_nhds h] with w hw hw'
      rw [hw, lowerStep_eq_zero (le_of_lt hw')]
      simp
    rw [hzero _ _ (hh _), hzero _ _ (hh _), sub_zero]
  · have hh : ∀ u, (fun w => -(W w * fderiv ℝ P w u)) =ᶠ[𝓝 v] fun w => -fderiv ℝ P w u := fun u =>
      by
      filter_upwards [hWv, h] with w hw hw'
      rw [hw, hw', one_mul]
    rw [(hh _).fderiv_eq, (hh _).fderiv_eq, h2, h2, hsym.eq, sub_self]

/-- **The cut-off angular form**: two smooth functions which outside a disc are the steps, with
`-W dP` of rotation zero outside the disc and integral `-1` over every larger one. -/
theorem exists_puncturePair {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ W P : E2 → ℝ, ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ P ∧ W =ᶠ[𝓝 0] (fun _ => 0) ∧
      (∀ v, r₂ ≤ ‖v‖ → W v = lowerStep v ∧ P v = angularStep v) ∧
      ContDiff ℝ ∞ (puncDensity W P) ∧ (∀ v, r₂ < ‖v‖ → puncDensity W P v = 0) ∧
      ∀ r, r₂ < r → ∫ v in closedBall (0 : E2) r, puncDensity W P v = -1 := by
  let η : ContDiffBump (0 : E2) := ⟨r₁, r₂, h₁, h₂⟩
  let cut : E2 → ℝ := fun v => 1 - η v
  have hcut : ContDiff ℝ ∞ cut := contDiff_const.sub η.contDiff
  have h0 : cut =ᶠ[𝓝 0] fun _ => 0 := η.eventuallyEq_one.mono fun v hv => by simp [cut, hv]
  have h1 : ∀ v, r₂ ≤ ‖v‖ → cut v = 1 := fun v hv => by
    simp [cut, η.zero_of_le_dist (show η.rOut ≤ dist v 0 by simpa using hv)]
  have hsmooth : ∀ F : E2 → ℝ, (∀ v, v ≠ 0 → ContDiffAt ℝ ∞ F v) →
      ContDiff ℝ ∞ fun v => cut v * F v := fun F hF => contDiff_iff_contDiffAt.2 fun v => by
    by_cases hv : v = 0
    · subst hv
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (h0.mono fun w hw => by simp [hw])
    · exact hcut.contDiffAt.mul (hF v hv)
  set W : E2 → ℝ := fun v => cut v * lowerStep v
  set P : E2 → ℝ := fun v => cut v * angularStep v
  have hW : ContDiff ℝ ∞ W := hsmooth _ fun v => contDiffAt_lowerStep
  have hP : ContDiff ℝ ∞ P := hsmooth _ fun v => contDiffAt_angularStep
  have hout : ∀ v : E2, r₂ ≤ ‖v‖ → W v = lowerStep v ∧ P v = angularStep v := fun v hv => by
    simp [W, P, h1 v hv]
  have hne : ∀ v : E2, r₂ ≤ ‖v‖ → v ≠ 0 := fun v hv h => by
    simp [h] at hv
    linarith
  have hm : ∀ u, ContDiff ℝ ∞ fun v => -(W v * fderiv ℝ P v u) := fun u =>
    (hW.mul ((hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).neg
  refine ⟨W, P, hW, hP, h0.mono fun v hv => by simp [W, hv], hout, ?_, fun v hv => ?_, fun r hr =>
    ?_⟩
  · exact (((hm _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (((hm _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  · have hopen : ∀ᶠ w : E2 in 𝓝 v, r₂ < ‖w‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hv
    exact puncDensity_eq_zero hP (hne v hv.le) (hopen.mono fun w hw => (hout w hw.le).1)
      (hopen.mono fun w hw => (hout w hw.le).2)
  -- the total round the circle
  have hr0 : 0 < r := by linarith
  have hG := setIntegral_closedBall_curl
    (P := fun v => -(W v * fderiv ℝ P v (EuclideanSpace.single 0 1)))
    (Q := fun v => -(W v * fderiv ℝ P v (EuclideanSpace.single 1 1)))
    ((hm _).of_le (by simp)) ((hm _).of_le (by simp)) hr0.le
  refine hG.trans ?_
  set d : ℝ → E2 := fun θ => discCircle r (θ + Real.pi / 2)
  set g : ℝ → ℝ := fun θ => fderiv ℝ P (discCircle r θ) (d θ)
  have hn : ∀ θ, ‖discCircle r θ‖ = r := fun θ => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [discCircle, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, Real.sqrt_sq hr0.le]
  have hint : ∀ θ, -(W (discCircle r θ) * fderiv ℝ P (discCircle r θ)
        (EuclideanSpace.single 0 1)) * d θ 0 +
      -(W (discCircle r θ) * fderiv ℝ P (discCircle r θ) (EuclideanSpace.single 1 1)) * d θ 1 =
      -(W (discCircle r θ) * g θ) := fun θ => by
    have hd : d θ = d θ 0 • EuclideanSpace.single 0 1 + d θ 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    simp only [g]
    conv_rhs => rw [hd]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  simp only [d] at hint
  simp only [hint]
  have hc : Continuous (discCircle r) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_discCircle r θ).continuousAt
  have hPd : ∀ θ, HasDerivAt (fun s => P (discCircle r s)) (g θ) θ := fun θ =>
    ((hP.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_discCircle r θ)
  have hgc : Continuous g :=
    ((hP.continuous_fderiv (by simp)).comp hc).clm_apply
      (hc.comp (continuous_id.add continuous_const))
  have hWg : Continuous fun θ => -(W (discCircle r θ) * g θ) :=
    ((hW.continuous.comp hc).mul hgc).neg
  -- on the upper half circle the form is zero, on the lower the derivative of the step
  have hzero : ∀ θ ∈ Icc (0 : ℝ) Real.pi, -(W (discCircle r θ) * g θ) = 0 := fun θ hθ => by
    rw [(hout _ (by rw [hn]; exact hr.le)).1, lowerStep_eq_zero]
    · simp
    · simpa [discCircle] using mul_nonneg hr0.le (Real.sin_nonneg_of_mem_Icc hθ)
  have hlow : ∀ θ ∈ Ioo Real.pi (2 * Real.pi), -(W (discCircle r θ) * g θ) = -g θ :=
      fun θ hθ => by
    have hs : Real.sin θ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith [hθ.1])
        (by linarith [hθ.2])
      rw [Real.sin_sub_pi] at this
      linarith
    set v := discCircle r θ with hvdef
    have hv1 : v 1 < 0 := by simpa [v, discCircle] using mul_neg_of_pos_of_neg hr0 hs
    have hopen : ∀ᶠ w : E2 in 𝓝 v, r₂ < ‖w‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by rw [mem_ofPred_eq, hn]; exact hr)
    have hPv : P =ᶠ[𝓝 v] angularStep := hopen.mono fun w hw => (hout w hw.le).2
    rcases angularStep_cases (hne v (by rw [hn]; exact hr.le)) with h | h | h | ⟨-, h⟩
    iterate 2
      · have hz : g θ = 0 := by
          simp only [g, ← hvdef, (hPv.trans h).fderiv_eq]
          simp
        simp [hz]
    · linarith
    · rw [(hout v (by rw [hn]; exact hr.le)).1, h.self_of_nhds, one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hWg.intervalIntegrable _ _) (hWg.intervalIntegrable _ _)]
  have hπ := Real.pi_pos
  have hI1 : ∫ θ in (0 : ℝ)..Real.pi, -(W (discCircle r θ) * g θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => by
      exact hzero θ (by rwa [uIcc_of_le hπ.le] at hθ)]
    simp
  have hI2 : ∫ θ in Real.pi..2 * Real.pi, -(W (discCircle r θ) * g θ) =
      ∫ θ in Real.pi..2 * Real.pi, -g θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ θ : ℝ, θ ≠ 2 * Real.pi := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with θ hθ hmem
    rw [uIoc_of_le (by linarith)] at hmem
    exact hlow θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
  rw [hI1, hI2, zero_add, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hPd θ)
      (hgc.intervalIntegrable _ _)]
  have hend : ∀ θ, P (discCircle r θ) = angularStep (discCircle r θ) := fun θ =>
    (hout _ (by rw [hn]; exact hr.le)).2
  rw [hend, hend]
  have ha : angularStep (discCircle r (2 * Real.pi)) = 1 := by
    refine (angularStep_eventuallyEq_one ?_).self_of_nhds
    rw [hn]
    simp [discCircle]
    linarith
  have hb : angularStep (discCircle r Real.pi) = 0 := by
    refine (angularStep_eventuallyEq_zero ?_).self_of_nhds
    rw [hn]
    simp [discCircle]
    linarith
  rw [ha, hb]
  norm_num

end FarTopology.InstantonClosed.Casson

end
