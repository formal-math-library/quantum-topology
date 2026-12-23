/-
A continuous function on the line with vanishing distributional derivative is constant.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Continuous functions with vanishing distributional derivative
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace FloerAnalysis

/-- A primitive of a smooth compactly supported function of integral zero is a test function. -/
lemma exists_test_primitive {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : HasCompactSupport θ)
    (h0 : ∫ t, θ t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ deriv ψ = θ := by
  obtain ⟨R, hR⟩ := hθ'.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ t, R < |t| → θ t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => by
    have := mem_closedBall_zero_iff.1 (hR h)
    rw [Real.norm_eq_abs] at this
    linarith
  set S : ℝ := max R 0 + 1
  have hS : R < S := by linarith [le_max_left R 0]
  have hS0 : 0 < S := by linarith [le_max_right R 0]
  set ψ : ℝ → ℝ := fun t => ∫ x in (-S)..t, θ x
  have hd : ∀ t, HasDerivAt ψ (θ t) t := fun t =>
    (hθ.continuous.integral_hasStrictDerivAt (-S) t).hasDerivAt
  have hderiv : deriv ψ = θ := funext fun t => (hd t).deriv
  refine ⟨ψ, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, hderiv ▸ hθ⟩,
    HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S)) fun t ht => ?_, hderiv⟩
  have hts : t < -S ∨ S < t := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    exact ht
  rcases hts with h | h
  · rw [show ψ t = ∫ x in (-S)..t, θ x from rfl,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_ge h.le] at hx
      exact hsupp x (lt_of_lt_of_le hS ((le_neg.2 hx.2).trans (neg_le_abs x)))
  · rw [show ψ t = ∫ x in (-S)..t, θ x from rfl, intervalIntegral.integral_eq_integral_of_support_subset
      (fun x hx => ?_), h0]
    have hx' : |x| ≤ R := not_lt.1 fun h' => hx (hsupp x h')
    rw [abs_le] at hx'
    exact ⟨by linarith, by linarith⟩

/-- A continuous function `h` with `∫ ψ' h = 0` for every test function `ψ` is constant. -/
theorem eq_const_of_integral_deriv_eq_zero {h : ℝ → ℝ} (hh : Continuous h)
    (H : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ t, deriv ψ t * h t = 0)
    (s t : ℝ) : h s = h t := by
  let f : ContDiffBump (0 : ℝ) := default
  set ρ : ℝ → ℝ := f.normed volume
  have hρ : ContDiff ℝ ∞ ρ := f.contDiff_normed
  have hρ' : HasCompactSupport ρ := f.hasCompactSupport_normed
  set K : ℝ := ∫ x, ρ x * h x with hKdef
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • (h x - K) = 0 := fun φ hφ hφ' => by
    set m : ℝ := ∫ x, φ x with hmdef
    have hint : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ'
    have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρ'
    obtain ⟨ψ, hψ, hψ', hd⟩ := exists_test_primitive (θ := fun x => φ x - m * ρ x)
      (hφ.sub (contDiff_const.mul hρ)) (hφ'.sub hρ'.mul_left) (by
        rw [integral_sub hint (hρi.const_mul m), integral_const_mul,
          f.integral_normed, mul_one, ← hmdef, sub_self])
    have h1 : Integrable fun x => φ x * h x :=
      (hφ.continuous.mul hh).integrable_of_hasCompactSupport hφ'.mul_right
    have h2 : Integrable fun x => ρ x * h x :=
      (hρ.continuous.mul hh).integrable_of_hasCompactSupport hρ'.mul_right
    have e := H ψ hψ hψ'
    rw [hd] at e
    simp only [sub_mul, mul_assoc] at e
    rw [integral_sub h1 (h2.const_mul m), integral_const_mul, ← hKdef] at e
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub h1 (hint.mul_const K), integral_mul_const, ← hmdef]
    exact e
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hh.sub continuous_const).locallyIntegrable key
  have hall : (fun x => h x - K) = fun _ => 0 :=
    Measure.eq_of_ae_eq hae (hh.sub continuous_const) continuous_const
  have hs := congrFun hall s
  have ht := congrFun hall t
  linarith

end FloerAnalysis
