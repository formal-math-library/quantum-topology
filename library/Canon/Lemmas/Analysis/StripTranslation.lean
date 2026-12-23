/-
Cauchy's theorem on a strip, integrated over a translation invariant measure.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifting an integral across a strip

Let `F z x` be holomorphic in `z` on the strip `0 ≤ Im z ≤ 1`, with real translations of `z` acting
as translations of `x` along a vector `δ` that preserve the measure.  If `F (iτ)` is dominated by
one integrable function for `0 ≤ τ ≤ 1`, the integrals of `F 0` and `F i` agree.

## Main results

* `MeasureTheory.integral_eq_integral_of_strip`
-/

open Complex Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The integrals over the two sides of a strip agree when the horizontal translations are
absorbed by measure preserving translations of the variable. -/
theorem integral_eq_integral_of_strip {μ : Measure E} [SFinite μ] (δ : E)
    (htr : ∀ r : ℝ, MeasurePreserving (· + r • δ) μ μ) {F : ℂ → E → ℂ} {G : E → ℝ}
    (hG : Integrable G μ) (hshift : ∀ (z : ℂ) (r : ℝ) (x : E), F (z + r) x = F z (x + r • δ))
    (hcont : ∀ p : ℂ × E, 0 ≤ p.1.im → p.1.im ≤ 1 →
      ContinuousAt (fun p : ℂ × E => F p.1 p.2) p)
    (hdiff : ∀ (x : E) (z : ℂ), 0 ≤ z.im → z.im ≤ 1 → DifferentiableAt ℂ (fun z => F z x) z)
    (hbound : ∀ᵐ x ∂μ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖F (τ * I) x‖ ≤ G x) :
    ∫ x, F 0 x ∂μ = ∫ x, F I x ∂μ := by
  have hreim : ∀ (z : ℂ) (x : E), F z x = F (z.im * I) (x + z.re • δ) := fun z x => by
    rw [← hshift, add_comm, re_add_im]
  have hline : ∀ z : ℂ, ∫ x, F z x ∂μ = ∫ x, F (z.im * I) x ∂μ := fun z => by
    rw [← (htr z.re).integral_comp (Homeomorph.addRight (z.re • δ)).measurableEmbedding
      (fun x => F (z.im * I) x)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hreim z x)
  -- paths in the strip
  have hswap : ∀ γ : ℝ → ℂ, Continuous γ → (∀ s, 0 ≤ (γ s).im ∧ (γ s).im ≤ 1) →
      Integrable (fun x => ∫ s in (0 : ℝ)..1, F (γ s) x) μ ∧
      ∫ x, (∫ s in (0 : ℝ)..1, F (γ s) x) ∂μ = ∫ s in (0 : ℝ)..1, ∫ x, F (γ s) x ∂μ := by
    intro γ hγ him
    set ν : Measure ℝ := volume.restrict (Ioc 0 1)
    have hT : MeasurePreserving (fun p : ℝ × E => (p.1, p.2 + (γ p.1).re • δ))
        (ν.prod μ) (ν.prod μ) :=
      (MeasurePreserving.id _).skew_product (g := fun s x => x + (γ s).re • δ)
        (measurable_snd.add
          (((Complex.continuous_re.comp hγ).measurable.comp measurable_fst).smul_const δ))
        (Filter.Eventually.of_forall fun s => (htr _).map_eq)
    have h : Integrable (fun p : ℝ × E => F (γ p.1) p.2) (ν.prod μ) := by
      refine Integrable.mono' (hT.integrable_comp_of_integrable (hG.comp_snd ν))
        (continuous_iff_continuousAt.2 fun p => ?_).aestronglyMeasurable ?_
      · exact ContinuousAt.comp (g := fun q : ℂ × E => F q.1 q.2)
          (f := fun q : ℝ × E => (γ q.1, q.2))
          (hcont (γ p.1, p.2) (him p.1).1 (him p.1).2)
          ((hγ.comp continuous_fst).prodMk continuous_snd).continuousAt
      · filter_upwards [hT.quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd.ae hbound)] with p hp
        rw [hreim]
        exact hp _ (him p.1).1 (him p.1).2
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ⟨h.integral_prod_right, (integral_integral_swap h).symm⟩
  -- the rectangle
  set clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp : ∀ (r : ℝ) (x : E), (∫ s in (0 : ℝ)..1, F ((r : ℂ) + s * I) x) =
      ∫ s in (0 : ℝ)..1, F ((r : ℂ) + clamp s * I) x := fun r x => by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hrect : ∀ x : E,
      (∫ s in (0 : ℝ)..1, F (s + (0 : ℝ) * I) x) - (∫ s in (0 : ℝ)..1, F (s + (1 : ℝ) * I) x) +
        I * (∫ s in (0 : ℝ)..1, F ((1 : ℝ) + clamp s * I) x) -
        I * (∫ s in (0 : ℝ)..1, F ((0 : ℝ) + clamp s * I) x) = 0 := by
    intro x
    rw [← hclamp, ← hclamp]
    have h := integral_boundary_rect_eq_zero_of_differentiableOn (fun z => F z x) 0 (1 + I) ?_
    · simpa using h
    intro z hz
    have hz' := hz.2
    simp only [zero_im, add_im, one_im, I_im, zero_add, mem_preimage] at hz'
    rw [uIcc_of_le zero_le_one, mem_Icc] at hz'
    exact (hdiff x z hz'.1 hz'.2).differentiableWithinAt
  have hvc : ∀ r : ℝ, Continuous fun s : ℝ => (r : ℂ) + (clamp s : ℂ) * I := fun r =>
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const)
  have hvim : ∀ r s : ℝ, (0 : ℝ) ≤ ((r : ℂ) + clamp s * I).im ∧
      ((r : ℂ) + clamp s * I).im ≤ 1 := fun r s => by simp [clamp]
  obtain ⟨iA, eA⟩ := hswap (fun s : ℝ => (s : ℂ) + (0 : ℝ) * I) (by fun_prop) fun s => by simp
  obtain ⟨iB, eB⟩ := hswap (fun s : ℝ => (s : ℂ) + (1 : ℝ) * I) (by fun_prop) fun s => by simp
  obtain ⟨iR, eR⟩ := hswap _ (hvc 1) (hvim 1)
  obtain ⟨iL, eL⟩ := hswap _ (hvc 0) (hvim 0)
  have key := congrArg (fun f : E → ℂ => ∫ x, f x ∂μ) (funext hrect)
  simp only [integral_zero] at key
  have iAB : Integrable (fun x => (∫ s in (0 : ℝ)..1, F (s + (0 : ℝ) * I) x) -
      ∫ s in (0 : ℝ)..1, F (s + (1 : ℝ) * I) x) μ := iA.sub iB
  have iABR : Integrable (fun x => ((∫ s in (0 : ℝ)..1, F (s + (0 : ℝ) * I) x) -
      ∫ s in (0 : ℝ)..1, F (s + (1 : ℝ) * I) x) +
        I * ∫ s in (0 : ℝ)..1, F ((1 : ℝ) + clamp s * I) x) μ := iAB.add (iR.const_mul I)
  rw [integral_sub iABR (iL.const_mul I),
    integral_add iAB (iR.const_mul I), integral_sub iA iB, integral_const_mul,
    integral_const_mul, eA, eB, eR, eL] at key
  have hRL : (∫ s in (0 : ℝ)..1, ∫ x, F (((1 : ℝ) : ℂ) + clamp s * I) x ∂μ) =
      ∫ s in (0 : ℝ)..1, ∫ x, F (((0 : ℝ) : ℂ) + clamp s * I) x ∂μ :=
    intervalIntegral.integral_congr fun s _ => by
      rw [hline, hline (((0 : ℝ) : ℂ) + clamp s * I)]
      simp
  have hA : ∀ s : ℝ, ∫ x, F ((s : ℂ) + (0 : ℝ) * I) x ∂μ = ∫ x, F 0 x ∂μ := fun s => by
    rw [hline]
    simp
  have hB : ∀ s : ℝ, ∫ x, F ((s : ℂ) + (1 : ℝ) * I) x ∂μ = ∫ x, F I x ∂μ := fun s => by
    rw [hline]
    simp
  simp only [hRL, hA, hB, intervalIntegral.integral_const, sub_zero, one_smul] at key
  linear_combination key

end MeasureTheory
