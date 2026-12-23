import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The limit of a `(G, M)`-family in rank one

For a Levi subgroup `M` of corank one the set `𝒫(M)` has two elements, and the limit attached to a
`(G, M)`-family is a difference of two derivatives.

## Main result

* `ComplementaryLemmas.gmFamilyValue_rankOne`: the limit as a difference of derivatives.
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace ComplementaryLemmas

/-- The polynomial `θ_P` in rank one. -/
theorem thetaPolynomial_rankOne {a : ℝ} (ha : |a| = 1) (ν : ℝ →L[ℝ] ℝ) :
    (volume : Measure ℝ).thetaPolynomial (fun _ : Fin 1 => a)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) =
      a * (Complex.I * ν 1) := by
  have hv : volume (parallelepiped fun _ : Fin 1 => a) = 1 := by
    rw [parallelepiped_eq_sum_segment, Fin.sum_univ_one, segment_eq_uIcc, Real.volume_interval,
      sub_zero, ha, ENNReal.ofReal_one]
  rw [Measure.thetaPolynomial, hv, Fin.prod_univ_one]
  have h : ν a = a * ν 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp [h]
  ring

/-- **The limit in rank one**: for a family whose members are functions of `iν(1)` with the same
value at `0`, the limit at `0` is the difference of their derivatives. -/
theorem gmFamilyValue_rankOne {Δ : Bool → Fin 1 → ℝ} (h1 : Δ true = fun _ => 1)
    (h2 : Δ false = fun _ => -1) {g : Bool → ℂ → ℂ} (hg : ∀ b, DifferentiableAt ℂ (g b) 0)
    (h0 : g true 0 = g false 0) :
    TraceFormula.gmFamilyValue volume LinearMap.id Δ
      (fun b (ν : ℝ →L[ℝ] ℝ) => g b (Complex.I * ν 1)) 0 =
      deriv (g true) 0 - deriv (g false) 0 := by
  have ht (ν : ℝ →L[ℝ] ℝ) : (volume : Measure ℝ).thetaPolynomial (Δ true)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) =
      Complex.I * ν 1 := by
    rw [h1, thetaPolynomial_rankOne abs_one, Complex.ofReal_one, one_mul]
  have hf (ν : ℝ →L[ℝ] ℝ) : (volume : Measure ℝ).thetaPolynomial (Δ false)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) =
      -(Complex.I * ν 1) := by
    rw [h2, thetaPolynomial_rankOne (by simp), Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
  have hset : {ν : ℝ →L[ℝ] ℝ | ∀ p, (volume : Measure ℝ).thetaPolynomial (Δ p)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) ≠ 0} =
      {ν | ν 1 ≠ 0} := by
    ext ν
    rw [Set.mem_ofPred_eq, Bool.forall_bool, ht, hf]
    simp
  have hcl : (0 : ℝ →L[ℝ] ℝ) ∈ closure {ν : ℝ →L[ℝ] ℝ | ν 1 ≠ 0} := by
    refine Metric.mem_closure_iff.2 fun ε hε =>
      ⟨(ε / 2) • ContinuousLinearMap.id ℝ ℝ, by simp [hε.ne'], ?_⟩
    rw [dist_zero_left, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [TraceFormula.gmFamilyValue, hset]
  refine Tendsto.limUnder_eq ?_
  have hd : HasDerivAt (fun z => g true z - g false z) (deriv (g true) 0 - deriv (g false) 0) 0 :=
    (hg true).hasDerivAt.sub (hg false).hasDerivAt
  have hI : Tendsto (fun ν : ℝ →L[ℝ] ℝ => Complex.I * ν 1) (𝓝[{ν | ν 1 ≠ 0}] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ν hν => by
      simpa using hν⟩
    have hc : Continuous fun ν : ℝ →L[ℝ] ℝ => Complex.I * ν 1 := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ((hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hI).congr fun ν => ?_
  simp only [Function.comp_apply, zero_add, h0, sub_self, sub_zero, Fintype.sum_bool, ht, hf,
    smul_eq_mul]
  ring

/-- The logarithmic derivative of a quotient of Euler factors `1 - p ^ a`. -/
theorem hasDerivAt_eulerQuotient {p : ℕ} (hp : p ≠ 0) {a b : ℂ} (ε δ : ℂ) (ha : (p : ℂ) ^ a ≠ 1)
    (hb : (p : ℂ) ^ b ≠ 1) :
    HasDerivAt (fun w => ((1 - (p : ℂ) ^ a)⁻¹ * (1 - (p : ℂ) ^ b))⁻¹ *
        ((1 - (p : ℂ) ^ (a + ε * w))⁻¹ * (1 - (p : ℂ) ^ (b + δ * w))))
      (Complex.log p * (ε * ((p : ℂ) ^ a / (1 - (p : ℂ) ^ a)) -
        δ * ((p : ℂ) ^ b / (1 - (p : ℂ) ^ b)))) 0 := by
  have hp' : (p : ℂ) ≠ 0 := mod_cast hp
  have ha' : 1 - (p : ℂ) ^ a ≠ 0 := sub_ne_zero.2 ha.symm
  have hb' : 1 - (p : ℂ) ^ b ≠ 0 := sub_ne_zero.2 hb.symm
  have h (a ε : ℂ) : HasDerivAt (fun w => 1 - (p : ℂ) ^ (a + ε * w))
      (-((p : ℂ) ^ a * Complex.log p * ε)) 0 := by
    have h1 : HasDerivAt (fun w => a + ε * w) ε 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ε).const_add a
    have h2 := h1.const_cpow (c := (p : ℂ)) (Or.inl hp')
    rw [mul_zero, add_zero] at h2
    exact h2.const_sub 1
  have h1 := ((h a ε).inv (by simpa using ha')).mul (h b δ)
  refine (h1.const_mul ((1 - (p : ℂ) ^ a)⁻¹ * (1 - (p : ℂ) ^ b))⁻¹).congr_deriv ?_
  simp only [Pi.inv_apply, mul_zero, add_zero]
  field_simp
  ring

end ComplementaryLemmas
