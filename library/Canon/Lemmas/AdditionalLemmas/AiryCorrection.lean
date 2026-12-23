/-
The first correction in the asymptotics of Airy's equation.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Path
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The first correction to an exponential near a simple turning point

The solutions of Airy's equation `ħ² ψ'' = x ψ` have the form
`x^(-1/4) exp (S / ħ) (1 + c ħ / S + …)` with `S = ± 2/3 x^(3/2)`, and `c = 5/72` for either sign.

## Main results

* `AdditionalLemmas.AiryCorrection.airy_defect`: what is left of the equation for any `c`.
* `AdditionalLemmas.AiryCorrection.isBigO_defect_iff`: it is of order `ħ³` exactly for `c = 5/72`.
* `AdditionalLemmas.AiryCorrection.tendsto_mul_integral`: near the ramification point `s = 0` of the
  curve with `u = i arctan s²` and `v = -2i arctan s` the integral of `(v - v(0)) du`, which takes the
  place of `S`, is `4/3 s³` to first order.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Real

namespace AdditionalLemmas.AiryCorrection

/-- The function `S = 2/3 x^(3/2)`, an integral of `√x`. -/
def action (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

/-- The first two terms of a formal solution of Airy's equation. -/
def twoTerms (c ħ x : ℝ) : ℝ :=
  x ^ (-1 / 4 : ℝ) * Real.exp (action x / ħ) * (1 + c * ħ / action x)

/-- The derivative of a power. -/
theorem hasDerivAt_rpow {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ a) (a * x ^ (a - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

/-- The derivative of `S`. -/
theorem hasDerivAt_action {x : ℝ} (hx : 0 < x) : HasDerivAt action (x ^ (1 / 2 : ℝ)) x := by
  refine ((hasDerivAt_rpow hx (3 / 2)).const_mul (2 / 3)).congr_deriv ?_
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
  ring

/-- The two terms as a sum of powers. -/
theorem twoTerms_eq {c ħ x : ℝ} (hx : 0 < x) : twoTerms c ħ x =
    Real.exp (action x / ħ) * (x ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * x ^ (-7 / 4 : ℝ)) := by
  have h1 : x ^ (-7 / 4 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have h2 : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [twoTerms, action, ← h1]
  field_simp

/-- The derivative of `exp (S / ħ) (A x^a + B x^b)`. -/
theorem hasDerivAt_exp_mul {ħ x : ℝ} (hx : 0 < x) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => Real.exp (action x / ħ) * f x)
      (Real.exp (action x / ħ) * (x ^ (1 / 2 : ℝ) / ħ * f x + f')) x := by
  refine ((((hasDerivAt_action hx).div_const ħ).exp).mul hf).congr_deriv ?_
  ring

/-- **Airy's equation**: put into `ħ² ψ'' - x ψ`, the two terms leave a multiple of
`(5/72 - c) ħ²` and terms with `ħ³`.  So the first correction is `5/72` divided by `S / ħ`. -/
theorem airy_defect {c ħ x : ℝ} (hħ : ħ ≠ 0) (hx : 0 < x) :
    ħ ^ 2 * deriv (deriv (twoTerms c ħ)) x - x * twoTerms c ħ x =
      Real.exp (action x / ħ) * (9 / 2 * (5 / 72 - c) * x ^ (-9 / 4 : ℝ) * ħ ^ 2 +
        231 / 32 * c * x ^ (-15 / 4 : ℝ) * ħ ^ 3) := by
  have hE : twoTerms c ħ =ᶠ[𝓝 x] fun x => Real.exp (action x / ħ) *
      (x ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * x ^ (-7 / 4 : ℝ)) := by
    filter_upwards [lt_mem_nhds hx] with y hy using twoTerms_eq hy
  have h1 (y : ℝ) (hy : 0 < y) : HasDerivAt
      (fun x : ℝ => x ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * x ^ (-7 / 4 : ℝ))
      (-1 / 4 * y ^ (-5 / 4 : ℝ) + ħ * (3 * c / 2) * (-7 / 4 * y ^ (-11 / 4 : ℝ))) y := by
    refine ((hasDerivAt_rpow hy _).add ((hasDerivAt_rpow hy _).const_mul _)).congr_deriv ?_
    norm_num
  have h2 : deriv (twoTerms c ħ) =ᶠ[𝓝 x] fun y => Real.exp (action y / ħ) *
      (y ^ (1 / 2 : ℝ) / ħ * (y ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * y ^ (-7 / 4 : ℝ)) +
        (-1 / 4 * y ^ (-5 / 4 : ℝ) + ħ * (3 * c / 2) * (-7 / 4 * y ^ (-11 / 4 : ℝ)))) := by
    filter_upwards [hE.eventuallyEq_nhds, lt_mem_nhds hx] with y hy hy0
    rw [hy.deriv_eq, (hasDerivAt_exp_mul hy0 (h1 y hy0)).deriv]
  have h3 : HasDerivAt (fun y : ℝ =>
      (y ^ (1 / 2 : ℝ) / ħ * (y ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * y ^ (-7 / 4 : ℝ)) +
        (-1 / 4 * y ^ (-5 / 4 : ℝ) + ħ * (3 * c / 2) * (-7 / 4 * y ^ (-11 / 4 : ℝ)))))
      (1 / 2 * x ^ (-1 / 2 : ℝ) / ħ * (x ^ (-1 / 4 : ℝ) + ħ * (3 * c / 2) * x ^ (-7 / 4 : ℝ)) +
        x ^ (1 / 2 : ℝ) / ħ *
          (-1 / 4 * x ^ (-5 / 4 : ℝ) + ħ * (3 * c / 2) * (-7 / 4 * x ^ (-11 / 4 : ℝ))) +
        (-1 / 4 * (-5 / 4 * x ^ (-9 / 4 : ℝ)) +
          ħ * (3 * c / 2) * (-7 / 4 * (-11 / 4 * x ^ (-15 / 4 : ℝ))))) x := by
    refine (((((hasDerivAt_rpow hx _).div_const ħ).mul (h1 x hx))).add
      (((hasDerivAt_rpow hx _).const_mul _).add
        (((hasDerivAt_rpow hx _).const_mul _).const_mul _))).congr_deriv ?_
    norm_num
  rw [h2.deriv_eq, (hasDerivAt_exp_mul hx h3).deriv, hE.self_of_nhds]
  obtain ⟨y, hy, e⟩ : ∃ y : ℝ, y ≠ 0 ∧ ∀ (k : ℤ) (a : ℝ), a = k / 4 → x ^ a = y ^ k :=
    ⟨x ^ (1 / 4 : ℝ), (Real.rpow_pos_of_pos hx _).ne', fun k a h => by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hx.le, h]
      congr 1
      ring⟩
  have hxy : x = y ^ (4 : ℤ) := by rw [← e 4 1 (by norm_num), Real.rpow_one]
  beta_reduce
  rw [e (-1) (-1 / 4) (by norm_num), e (-7) (-7 / 4) (by norm_num), e (-5) (-5 / 4) (by norm_num),
    e (-11) (-11 / 4) (by norm_num), e (-9) (-9 / 4) (by norm_num),
    e (-15) (-15 / 4) (by norm_num), e 2 (1 / 2) (by norm_num), e (-2) (-1 / 2) (by norm_num)]
  generalize Real.exp (action x / ħ) = E
  rw [hxy]
  field_simp
  ring

/-- What is left is of order `ħ³` exactly for `c = 5/72`. -/
theorem isBigO_defect_iff {c x : ℝ} (hx : 0 < x) :
    (fun ħ => (ħ ^ 2 * deriv (deriv (twoTerms c ħ)) x - x * twoTerms c ħ x) /
      Real.exp (action x / ħ)) =O[𝓝[>] 0] (fun ħ => ħ ^ 3) ↔ c = 5 / 72 := by
  set A := x ^ (-9 / 4 : ℝ)
  set B := x ^ (-15 / 4 : ℝ)
  have h1 : (fun ħ => (ħ ^ 2 * deriv (deriv (twoTerms c ħ)) x - x * twoTerms c ħ x) /
      Real.exp (action x / ħ)) =ᶠ[𝓝[>] 0]
        fun ħ => 9 / 2 * (5 / 72 - c) * A * ħ ^ 2 + 231 / 32 * c * B * ħ ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with ħ (hħ : 0 < ħ)
    rw [airy_defect hħ.ne' hx, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  rw [Asymptotics.isBigO_congr h1 .rfl]
  constructor
  · intro h
    have h2 : Tendsto (fun ħ : ℝ => 9 / 2 * (5 / 72 - c) * A + 231 / 32 * c * B * ħ) (𝓝[>] 0)
        (𝓝 (9 / 2 * (5 / 72 - c) * A)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨C, hC⟩ := h.bound
    have h3 : Tendsto (fun ħ : ℝ => C * ħ) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have h4 := tendsto_nhds_unique h2 (squeeze_zero_norm' (by
      filter_upwards [hC, self_mem_nhdsWithin] with ħ h5 (hħ : 0 < ħ)
      refine le_of_mul_le_mul_right ?_ (pow_pos hħ 2)
      rw [Real.norm_of_nonneg (pow_pos hħ 3).le] at h5
      calc _ = ‖(9 / 2 * (5 / 72 - c) * A + 231 / 32 * c * B * ħ) * ħ ^ 2‖ := by
              rw [norm_mul, Real.norm_of_nonneg (pow_pos hħ 2).le]
        _ ≤ C * ħ ^ 3 := by convert h5 using 2; ring
        _ = _ := by ring) h3)
    have h6 : A ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have h7 : 5 / 72 - c = 0 := by simpa [h6] using h4
    linarith
  · rintro rfl
    simp only [sub_self, mul_zero, zero_mul, zero_add]
    exact Asymptotics.isBigO_const_mul_self _ _ _

open FurtherTheory.ArctanCurve Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The integral of `(v - v(0)) du` along the path from `0` to `p` is a real number. -/
theorem integral_action (p : ℝ) :
    ∫ t in (0 : ℝ)..1, (branch p t - branch p 0) * formAlong curve.du (path p) t =
      (∫ t in (0 : ℝ)..1, 2 * Real.arctan (p * t) * speed p t : ℝ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [formAlong_du, branch, mul_zero, Real.arctan_zero]
  push_cast
  linear_combination (-2 * Real.arctan (p * t) * speed p t : ℂ) * Complex.I_sq

/-- It starts with `4/3 p³`. -/
theorem tendsto_integral_div : Tendsto
    (fun p : ℝ => (∫ t in (0 : ℝ)..1, 2 * Real.arctan (p * t) * speed p t) / p ^ 3) (𝓝[>] 0)
      (𝓝 (4 / 3)) := by
  have h1 : ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∫ t in (0 : ℝ)..1, 4 * (Real.arctan (p * t) / p) * t / (1 + (p * t) ^ 4) =
        (∫ t in (0 : ℝ)..1, 2 * Real.arctan (p * t) * speed p t) / p ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 : 1 + (p * t) ^ 4 ≠ 0 := by positivity
    simp only [speed]
    field_simp
    ring
  refine Tendsto.congr' h1 ?_
  have h3 : ∫ t in (0 : ℝ)..1, 4 * t ^ 2 = 4 / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [← h3]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
    (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · exact Continuous.aestronglyMeasurable <| Continuous.div (by fun_prop) (by fun_prop)
      fun t => by positivity
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have h4 : 0 < p * t := mul_pos hp ht.1
    have h5 : Real.arctan (p * t) ≤ p * t := by
      simpa using Real.le_tan (Real.arctan_nonneg.2 h4.le) (Real.arctan_lt_pi_div_two _)
    have h6 : Real.arctan (p * t) / p ≤ 1 := by
      rw [div_le_one hp]
      exact h5.trans (mul_le_of_le_one_right hp.le ht.2)
    have h7 : 0 ≤ Real.arctan (p * t) / p := div_nonneg (Real.arctan_nonneg.2 h4.le) hp.le
    have h8 : 0 ≤ 4 * (Real.arctan (p * t) / p) * t := by
      have := ht.1
      positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h9 : Real.arctan (p * t) / p * t ≤ 1 := mul_le_one₀ h6 ht.1.le ht.2
    have h10 : 0 ≤ (p * t) ^ 4 := by positivity
    linarith
  · refine Eventually.of_forall fun t _ => ?_
    have h4 : HasDerivAt (fun p : ℝ => Real.arctan (p * t)) t 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const t).arctan).congr_deriv ?_
      simp
    have h5 : Tendsto (fun p : ℝ => Real.arctan (p * t) / p) (𝓝[>] 0) (𝓝 t) := by
      refine (h4.tendsto_slope_zero_right).congr fun p => ?_
      simp [div_eq_inv_mul]
    have h6 : Tendsto (fun p : ℝ => 1 + (p * t) ^ 4) (𝓝[>] 0) (𝓝 1) :=
      (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    refine (((h5.const_mul 4).mul_const t).div h6 one_ne_zero).trans_eq ?_
    rw [div_one, sq, mul_assoc]

/-- A function that grows like `c / p³` has with this integral a product that tends to `4/3 c`. -/
theorem tendsto_mul_integral {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun p => f p * p ^ 3) (𝓝[>] 0) (𝓝 c)) : Tendsto (fun p : ℝ => (f p : ℂ) *
      ∫ t in (0 : ℝ)..1, (branch p t - branch p 0) * formAlong curve.du (path p) t) (𝓝[>] 0)
        (𝓝 (c * (4 / 3) : ℝ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (h.mul tendsto_integral_div)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [Function.comp_apply, integral_action, ← Complex.ofReal_mul]
  congr 1
  field_simp

end AdditionalLemmas.AiryCorrection

end
