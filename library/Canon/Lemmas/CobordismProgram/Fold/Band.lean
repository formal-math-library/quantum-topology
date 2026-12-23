import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A fold that agrees with a given one on a half-line

For a time `τ` with values in `[0, 1]` and a small positive width `η` the function
`bandFun τ η (y, t, s)` is `τ y + (1 - τ) y²` for `-η/2 ≤ y` and `y²` for `y ≤ -η`.  In between
it is of size `η` and its derivative in `t` is of the size of the derivative of `η`.

## Main definitions

* `CobordismProgram.Fold.bandFun`: the function.

## Main results

* `CobordismProgram.Fold.bandFun_spec`: its values and derivatives.
-/

open Set
open scoped ContDiff Topology

namespace CobordismProgram.Fold

noncomputable section

/-- The step of the band: `1` from `-1/2` on and `0` up to `-1`. -/
def bandStep (u : ℝ) : ℝ := Real.smoothTransition (2 * u + 2)

/-- The step is smooth. -/
theorem contDiff_bandStep : ContDiff ℝ ∞ bandStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The step is one from `-1/2` on. -/
theorem bandStep_of_ge {u : ℝ} (hu : -1 / 2 ≤ u) : bandStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is zero up to `-1`. -/
theorem bandStep_of_le {u : ℝ} (hu : u ≤ -1) : bandStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is stationary up to `-1` and from `-1/2` on. -/
theorem deriv_bandStep_eq_zero {u : ℝ} (hu : u ≤ -1 ∨ -1 / 2 ≤ u) : deriv bandStep u = 0 := by
  rcases hu with hu | hu
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
      rw [bandStep_of_le hu]
      exact Real.smoothTransition.nonneg _)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
      rw [bandStep_of_ge hu]
      exact Real.smoothTransition.le_one _)

/-- The derivative of the step is bounded. -/
theorem exists_abs_deriv_bandStep_le : ∃ B, 0 ≤ B ∧ ∀ u, |deriv bandStep u| ≤ B := by
  have hc : Continuous (deriv bandStep) := contDiff_bandStep.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc (-1 : ℝ) 0
  · exact (hB u hu).trans (le_max_left _ _)
  · rw [deriv_bandStep_eq_zero, abs_zero]
    · exact le_max_right _ _
    · rcases not_and_or.1 hu with h | h
      · exact Or.inl (not_le.1 h).le
      · exact Or.inr (by linarith [not_le.1 h])

variable {T S : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup S]
  [NormedSpace ℝ S] (τ : S → ℝ) (η : T × S → ℝ)

/-- The fold of the band. -/
def bandFun (q : ℝ × T × S) : ℝ :=
  q.1 * q.1 + τ q.2.2 * bandStep (q.1 * (η q.2)⁻¹) * (q.1 - q.1 * q.1)

variable {τ η} {W : Set (T × S)}

/-- The fold of the band is smooth where its width is positive. -/
theorem contDiffOn_bandFun (hτ : ContDiff ℝ ∞ τ) (hη : ContDiff ℝ ∞ η)
    (hpos : ∀ p ∈ W, 0 < η p) : ContDiffOn ℝ ∞ (bandFun τ η) (univ ×ˢ W) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × T × S => q.1) (univ ×ˢ W) := contDiff_fst.contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun q : ℝ × T × S => (η q.2)⁻¹) (univ ×ˢ W) :=
    (hη.comp contDiff_snd).contDiffOn.inv fun q hq => (hpos q.2 hq.2).ne'
  exact (h1.mul h1).add ((((hτ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).mul
    (contDiff_bandStep.comp_contDiffOn (h1.mul hi))).mul (h1.sub (h1.mul h1)))

/-- The derivative of the band in `y` and in `t`. -/
theorem fderiv_bandFun (hτ : ContDiff ℝ ∞ τ) (hη : ContDiff ℝ ∞ η) {q : ℝ × T × S}
    (hq : 0 < η q.2) (a : ℝ) (w : T) :
    fderiv ℝ (bandFun τ η) q (a, w, 0) = 2 * q.1 * a + τ q.2.2 *
      (deriv bandStep (q.1 * (η q.2)⁻¹) *
          (a * (η q.2)⁻¹ - q.1 * ((η q.2) ^ 2)⁻¹ * fderiv ℝ η q.2 (w, 0)) *
          (q.1 - q.1 * q.1) +
        bandStep (q.1 * (η q.2)⁻¹) * (a - 2 * q.1 * a)) := by
  have hy := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hp := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hinv := (hasDerivAt_inv hq.ne').comp_hasFDerivAt q
    (((hη.differentiable (by simp)) q.2).hasFDerivAt.comp q hp)
  have hb := ((contDiff_bandStep.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt q
    (hy.mul hinv)
  have ht := ((hτ.differentiable (by simp)) q.2.2).hasFDerivAt.comp q
    (hasFDerivAt_snd.comp q hp)
  have h := ((hy.mul hy).add ((ht.mul hb).mul (hy.sub (hy.mul hy)))).fderiv
  refine (congrArg (fun L => L (a, w, (0 : S))) h).trans ?_
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul,
    Pi.mul_apply, Pi.sub_apply]
  ring

/-- The values and derivatives of the band: it is the given fold from `-η/2` on, the square up to
`-η`, and small with small derivative in `t` in between. -/
theorem bandFun_spec (hτ : ContDiff ℝ ∞ τ) (hτ01 : ∀ s, τ s ∈ Icc (0 : ℝ) 1)
    (hη : ContDiff ℝ ∞ η) {B : ℝ} (hB : ∀ u, |deriv bandStep u| ≤ B) (y : ℝ) (p : T × S)
    (hp : 0 < η p) (hp1 : η p ≤ 1) :
      (0 ≤ y → bandFun τ η (y, p) = τ p.2 * y + (1 - τ p.2) * (y * y) ∧
        fderiv ℝ (bandFun τ η) (y, p) (1, 0, 0) = τ p.2 + (1 - τ p.2) * (y + y)) ∧
      (y ≤ -η p → bandFun τ η (y, p) = y * y ∧
        fderiv ℝ (bandFun τ η) (y, p) (1, 0, 0) = y + y) ∧
      (y ∈ Ioo (-η p) 0 → |bandFun τ η (y, p)| ≤ 3 * η p) ∧
      (y ∉ Ioo (-η p) 0 → ∀ w, fderiv ℝ (bandFun τ η) (y, p) (0, w, 0) = 0) ∧
      ∀ w, |fderiv ℝ (bandFun τ η) (y, p) (0, w, 0)| ≤ 2 * B * ‖fderiv ℝ η p‖ * ‖w‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hform := fderiv_bandFun hτ hη (q := (y, p)) hp
  have hi := inv_pos.2 hp
  have hu1 : ∀ {b : ℝ}, b * η p ≤ y → b ≤ y * (η p)⁻¹ := fun h => by
    rwa [← div_eq_mul_inv, le_div_iff₀ hp]
  have hu2 : y ≤ -η p → y * (η p)⁻¹ ≤ -1 := fun h => by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hzero : y ∉ Ioo (-η p) 0 → ∀ w, fderiv ℝ (bandFun τ η) (y, p) (0, w, 0) = 0 := by
    intro hy w
    rw [hform 0 w]
    rcases not_and_or.1 hy with h | h
    · rw [deriv_bandStep_eq_zero (Or.inl (hu2 (not_lt.1 h)))]
      ring
    · rw [deriv_bandStep_eq_zero (Or.inr (hu1 (by nlinarith [not_lt.1 h])))]
      ring
  refine ⟨fun hy => ⟨?_, ?_⟩, fun hy => ⟨?_, ?_⟩, fun hy => ?_, hzero, fun w => ?_⟩
  · rw [bandFun, bandStep_of_ge (hu1 (by nlinarith))]
    ring
  · rw [hform 1 0, bandStep_of_ge (hu1 (by nlinarith)),
      deriv_bandStep_eq_zero (Or.inr (hu1 (by nlinarith)))]
    ring
  · rw [bandFun, bandStep_of_le (hu2 hy)]
    ring
  · rw [hform 1 0, bandStep_of_le (hu2 hy), deriv_bandStep_eq_zero (Or.inl (hu2 hy))]
    ring
  · obtain ⟨h1, h2⟩ := hy
    have hy2 : 0 ≤ y * y ∧ y * y ≤ η p := ⟨mul_self_nonneg y, by nlinarith⟩
    have hs : 0 ≤ τ p.2 * bandStep (y * (η p)⁻¹) ∧ τ p.2 * bandStep (y * (η p)⁻¹) ≤ 1 :=
      ⟨mul_nonneg (hτ01 _).1 (Real.smoothTransition.nonneg _),
        mul_le_one₀ (hτ01 _).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    rw [bandFun, abs_le]
    constructor <;> nlinarith [hs.1, hs.2, hy2.1, hy2.2]
  · by_cases hy : y ∈ Ioo (-η p) 0
    · obtain ⟨h1, h2⟩ := hy
      have ha : |y * ((η p) ^ 2)⁻¹ * (y - y * y)| ≤ 2 := by
        rw [mul_comm y, mul_assoc, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hp 2)),
          inv_mul_le_iff₀ (pow_pos hp 2), abs_mul]
        have ha1 : |y| ≤ η p := by rw [abs_of_neg h2]; linarith
        have ha2 : |y - y * y| ≤ 2 * η p := by
          rw [abs_le]
          constructor <;> nlinarith
        calc |y| * |y - y * y| ≤ η p * (2 * η p) :=
              mul_le_mul ha1 ha2 (abs_nonneg _) hp.le
          _ = η p ^ 2 * 2 := by ring
      have hw : |fderiv ℝ η p (w, 0)| ≤ ‖fderiv ℝ η p‖ * ‖w‖ := by
        refine ((fderiv ℝ η p).le_opNorm (w, 0)).trans_eq ?_
        simp [Prod.norm_def]
      have heq : fderiv ℝ (bandFun τ η) (y, p) (0, w, 0) = -(τ p.2 *
          deriv bandStep (y * (η p)⁻¹) * (y * ((η p) ^ 2)⁻¹ * (y - y * y)) *
            fderiv ℝ η p (w, 0)) := by
        rw [hform 0 w]
        ring
      rw [heq, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hτ01 _).1]
      calc τ p.2 * |deriv bandStep (y * (η p)⁻¹)| * |y * ((η p) ^ 2)⁻¹ * (y - y * y)| *
            |fderiv ℝ η p (w, 0)| ≤ 1 * B * 2 * (‖fderiv ℝ η p‖ * ‖w‖) := by
            gcongr
            · exact (hτ01 _).2
            · exact hB _
        _ = 2 * B * ‖fderiv ℝ η p‖ * ‖w‖ := by ring
    · rw [hzero hy w, abs_zero]
      positivity

end

end CobordismProgram.Fold
