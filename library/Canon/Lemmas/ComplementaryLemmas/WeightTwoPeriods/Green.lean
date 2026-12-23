import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Strip
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Green's formula on the fundamental domain of the modular group

For two holomorphic functions `F`, `G` on the upper half plane that decay at `i∞`, the area integral
of `F' conj(G')` over the standard fundamental domain is a boundary integral of `conj(G) dF`.

## Main results

* `ComplementaryLemmas.Haberland.green`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The slope of the lines of constant height above the unit circle. -/
def arcSlope (x : ℝ) : ℂ := 1 + ((-x / √(1 - x ^ 2) : ℝ) : ℂ) * I

/-- The derivative of `arcPoint x t` in the abscissa. -/
theorem hasDerivAt_arcPoint_left {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    HasDerivAt (fun x ↦ arcPoint x t) (arcSlope x) x := by
  have h0 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2) + t) (-x / √(1 - x ^ 2)) x := by
    have h2 := (((hasDerivAt_pow 2 x).const_sub 1).sqrt h0).add_const t
    refine h2.congr_deriv ?_
    have h3 : √(1 - x ^ 2) ≠ 0 := by linarith [half_le_sqrt hx]
    field_simp
    norm_num
  exact (hasDerivAt_id x).ofReal_comp.add (h1.ofReal_comp.mul_const I)

/-- The derivative of `arcPoint x t` in the height. -/
theorem hasDerivAt_arcPoint_right (x t : ℝ) : HasDerivAt (fun t ↦ arcPoint x t) I t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ √(1 - x ^ 2) + t) 1 t := (hasDerivAt_id t).const_add _
  exact ((h1.ofReal_comp.mul_const I).const_add (x : ℂ)).congr_deriv (by simp)

/-- The slope depends continuously on the abscissa. -/
theorem continuousOn_arcSlope : ContinuousOn arcSlope (Icc (-(1 / 2)) (1 / 2)) := by
  unfold arcSlope
  refine continuousOn_const.add (ContinuousOn.mul ?_ continuousOn_const)
  refine continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro x hx
  linarith [half_le_sqrt hx]

/-- The derivative of `F' conj(G)` along a curve. -/
theorem hasDerivAt_mul_conj {F G : ℂ → ℂ} (hF : IsDecaying F) (hG : IsDecaying G) {c : ℝ → ℂ}
    {c' : ℂ} {x : ℝ} (hc : HasDerivAt c c' x) (hx : 0 < (c x).im) :
    HasDerivAt (fun x ↦ deriv F (c x) * conj (G (c x)))
      (c' * (deriv (deriv F) (c x) * conj (G (c x))) +
        conj c' * (deriv F (c x) * conj (deriv G (c x)))) x := by
  have h1 := (hF.deriv.differentiableAt hx).hasDerivAt.scomp x hc
  have h2 := HasDerivAt.star ((hG.differentiableAt hx).hasDerivAt.scomp x hc)
  refine (h1.mul h2).congr_deriv ?_
  simp only [smul_eq_mul, star_def, map_mul, comp_apply]
  ring

/-- **Green's formula on the fundamental domain.**  For holomorphic functions `F` and `G` on the
upper half plane that decay at `i∞`, the integral of `F' conj(G')` over the half strip of
`ComplementaryLemmas.Haberland.arcPoint` is, up to the factor `2i`, the integral of `conj(G) dF` along the
boundary. -/
theorem green {F G : ℂ → ℂ} (hF : IsDecaying F) (hG : IsDecaying G) :
    2 * I * ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
        deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2)) =
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        arcSlope x * (deriv F (arcPoint x 0) * conj (G (arcPoint x 0)))) +
      I * ((∫ t in Ioi (0 : ℝ), deriv F (arcPoint (1 / 2) t) * conj (G (arcPoint (1 / 2) t))) -
        ∫ t in Ioi (0 : ℝ),
          deriv F (arcPoint (-(1 / 2)) t) * conj (G (arcPoint (-(1 / 2)) t))) := by
  set S : Set (ℝ × ℝ) := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ) with hS
  set W : ℝ → ℝ → ℂ := fun x t ↦ deriv F (arcPoint x t) * conj (G (arcPoint x t)) with hW
  -- the derivative of `W` in the abscissa and in the height
  set a : ℝ × ℝ → ℂ := fun p ↦
    arcSlope p.1 * (deriv (deriv F) (arcPoint p.1 p.2) * conj (G (arcPoint p.1 p.2))) +
      conj (arcSlope p.1) * (deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2))) with ha
  set b : ℝ × ℝ → ℂ := fun p ↦
    -(arcSlope p.1 * (deriv (deriv F) (arcPoint p.1 p.2) * conj (G (arcPoint p.1 p.2)))) +
      arcSlope p.1 * (deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2))) with hb
  have hmeas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ici
  have i1 : IntegrableOn (fun p : ℝ × ℝ ↦ arcSlope p.1 *
      (deriv (deriv F) (arcPoint p.1 p.2) * conj (G (arcPoint p.1 p.2)))) S :=
    integrableOn_strip hF.deriv.deriv hG continuousOn_arcSlope
  have i2 : IntegrableOn (fun p : ℝ × ℝ ↦ conj (arcSlope p.1) *
      (deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2)))) S :=
    integrableOn_strip hF.deriv hG.deriv (continuous_conj.comp_continuousOn continuousOn_arcSlope)
  have i3 : IntegrableOn (fun p : ℝ × ℝ ↦ arcSlope p.1 *
      (deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2)))) S :=
    integrableOn_strip hF.deriv hG.deriv continuousOn_arcSlope
  have ia : IntegrableOn a S := i1.add i2
  have ib : IntegrableOn b S := i1.neg.add i3
  have hsum : 2 * I * ∫ p in S, deriv F (arcPoint p.1 p.2) * conj (deriv G (arcPoint p.1 p.2)) =
      I * ((∫ p in S, a p) + ∫ p in S, b p) := by
    rw [← integral_add ia ib, mul_comm 2 I, mul_assoc, ← integral_const_mul]
    congr 2
    ext1 p
    have h1 : arcSlope p.1 + conj (arcSlope p.1) = 2 := by
      rw [add_conj]
      simp [arcSlope]
    simp only [ha, hb]
    linear_combination (-1 : ℂ) * (deriv F (arcPoint p.1 p.2) *
      conj (deriv G (arcPoint p.1 p.2))) * h1
  -- the integral of `a` over the half strip comes from the two vertical sides
  have hint_a : ∫ p in S, a p = (∫ t in Ioi (0 : ℝ), W (1 / 2) t) -
      ∫ t in Ioi (0 : ℝ), W (-(1 / 2)) t := by
    have hswap : ∫ p in S, a p =
        ∫ t in Ici (0 : ℝ), ∫ x in Icc (-(1 / 2) : ℝ) (1 / 2), a (x, t) := by
      rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict]
      refine (integral_prod_symm a ?_)
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hswap, integral_Ici_eq_integral_Ioi, ← integral_sub]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (mem_Ioi.1 ht).le
      have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
      change ∫ x in Icc (-(1 / 2) : ℝ) (1 / 2), a (x, t) = W (1 / 2) t - W (-(1 / 2)) t
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ W x t) (fun x hx ↦ ?_) ?_
      · rw [uIcc_of_le hle] at hx
        exact hasDerivAt_mul_conj hF hG (hasDerivAt_arcPoint_left hx t) (arcPoint_im_pos hx ht0)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hle]
        have hmaps : MapsTo (fun x : ℝ ↦ (x, t)) (Icc (-(1 / 2)) (1 / 2)) S := fun x hx ↦ ⟨hx, ht0⟩
        exact (continuousOn_arcSlope.mul ((continuousOn_mul_conj hF.deriv.deriv hG).comp
          (by fun_prop) hmaps)).add ((continuous_conj.comp_continuousOn continuousOn_arcSlope).mul
            ((continuousOn_mul_conj hF.deriv hG.deriv).comp (by fun_prop) hmaps))
    · exact integrableOn_vertical hF.deriv hG (by norm_num)
    · exact integrableOn_vertical hF.deriv hG (by norm_num)
  -- the integral of `b` over the half strip comes from the arc
  have hint_b : I * ∫ p in S, b p = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcSlope x * W x 0 := by
    have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
    have hprod : ∫ p in S, b p =
        ∫ x in Icc (-(1 / 2) : ℝ) (1 / 2), ∫ t in Ici (0 : ℝ), b (x, t) := by
      rw [hS, Measure.volume_eq_prod]
      exact setIntegral_prod b (by rwa [← Measure.volume_eq_prod])
    rw [hprod, ← integral_const_mul, intervalIntegral.integral_of_le hle,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    change I * ∫ t in Ici (0 : ℝ), b (x, t) = arcSlope x * W x 0
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    have h1 : ∫ t in Ioi (0 : ℝ), I * b (x, t) = 0 - -(arcSlope x * W x 0) := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t ↦ -(arcSlope x * W x t))
        (fun t ht ↦ ?_) ?_ ?_
      · refine ((hasDerivAt_mul_conj hF hG (hasDerivAt_arcPoint_right x t)
          (arcPoint_im_pos hx ht)).const_mul (arcSlope x)).neg.congr_deriv ?_
        simp only [hb, conj_I]
        ring
      · exact (((integrableOn_vertical hF.deriv.deriv hG hx).const_mul (arcSlope x)).neg.add
          ((integrableOn_vertical hF.deriv hG.deriv hx).const_mul (arcSlope x))).const_mul I
      · simpa using ((tendsto_mul_conj hF.deriv hG hx).const_mul (arcSlope x)).neg
    rw [h1]
    ring
  rw [hsum, mul_add, hint_a, hint_b, add_comm]

end ComplementaryLemmas.Haberland
