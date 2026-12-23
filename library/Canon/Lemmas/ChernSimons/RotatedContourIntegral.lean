import Canon.Lemmas.ChernSimons.SurgerySplitting.Assembly
import Canon.Lemmas.FurtherTheory.SeifertResidueRankOne
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# The integral over a power of a line

The integral over a line through the origin is the limit of Mathlib's curve integrals over its
segments.  It depends on the direction of the line alone, and the integral over a power of the line
is an iterated integral.

## Main results

* `ChernSimons.tendsto_curveIntegral_rotatedContourIntegral`
* `ChernSimons.rotatedContourIntegral_real_mul`
* `ChernSimons.rotatedContourIntegral_succ`
-/

open Filter MeasureTheory Topology

namespace ChernSimons

open FurtherTheory.SeifertRankOne

/-- The integral over the line `ω ℝ` is the limit of the curve integrals over its segments. -/
theorem tendsto_curveIntegral_rotatedContourIntegral {ω : ℂ} {f : ℂ → ℂ}
    (hf : Integrable fun u : ℝ => f (ω * u)) :
    Tendsto (fun R : ℝ => ∫ᶜ z in .segment (ω * (-R : ℝ)) (ω * R), f z • (1 : ℂ →L[ℂ] ℂ)) atTop
      (𝓝 (rotatedContourIntegral ω fun β : Fin 1 → ℂ => f (β 0))) := by
  rw [rotatedContourIntegral_fin_one]
  refine ((intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id).const_mul
    ω).congr fun R => ?_
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun u : ℝ => f (ω * u)) (2 * R) (-R)
  rw [show -R + 2 * R * 0 = -R by ring, show -R + 2 * R * 1 = R by ring] at h
  rw [curveIntegral_segment, id, ← h, Complex.real_smul, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : AffineMap.lineMap (ω * (-R : ℝ)) (ω * R) t = ω * (-R + 2 * R * t : ℝ) := by
    rw [AffineMap.lineMap_apply_module', Complex.real_smul]
    push_cast
    ring
  rw [e]
  simp only [smul_apply, smul_eq_mul, one_apply_eq_self]
  push_cast
  ring

/-- The integral over a power of a line depends only on the direction of the line. -/
theorem rotatedContourIntegral_real_mul {N : ℕ} {c : ℝ} (hc : 0 < c) (ω : ℂ)
    (F : (Fin N → ℂ) → ℂ) :
    rotatedContourIntegral (c * ω) F = rotatedContourIntegral ω F := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun u : Fin N → ℝ => F fun i => ω * u i) c (hR := hc.le)
  have e : ∀ u : Fin N → ℝ, (fun i => (c : ℂ) * ω * u i) = fun i => ω * ((c • u) i : ℝ) :=
    fun u => funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
  simp only [rotatedContourIntegral, e, h, Module.finrank_fin_fun, mul_pow]
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have : (c : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hc.ne')
  field_simp

/-- The integral over a power of a line is an iterated integral. -/
theorem rotatedContourIntegral_succ {N : ℕ} {ω : ℂ} {F : (Fin (N + 1) → ℂ) → ℂ}
    (hF : Integrable fun u : Fin (N + 1) → ℝ => F fun i => ω * u i) :
    rotatedContourIntegral ω F = rotatedContourIntegral ω fun β : Fin N → ℂ =>
      rotatedContourIntegral ω fun z : Fin 1 → ℂ => F (Fin.cons (z 0) β) := by
  have h (β : Fin N → ℂ) := rotatedContourIntegral_fin_one ω fun z => F (Fin.cons z β)
  simp only [h]
  rw [rotatedContourIntegral, (SurgerySplitting.integral_fin_succ _ hF).2, rotatedContourIntegral,
    integral_const_mul, pow_succ, mul_assoc]
  refine congrArg _ (congrArg _ (integral_congr_ae (.of_forall fun v => integral_congr_ae
    (.of_forall fun t => congrArg F (funext fun i => ?_)))))
  cases i using Fin.cases <;> rfl

end ChernSimons
