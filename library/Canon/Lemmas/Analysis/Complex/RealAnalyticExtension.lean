/-
Real analytic functions extend to holomorphic functions.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Holomorphic extensions

Near a point, a real analytic function on a finite dimensional space is a holomorphic function of
the coordinates, at real points.

## Main results

* `AnalyticAt.exists_complexExtension`: the extension.
-/

open Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

/-- **The holomorphic extension** of a real analytic function, in coordinates. -/
theorem AnalyticAt.exists_complexExtension {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (b : Basis ι ℝ E) {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ x in 𝓝 x₀, F (fun i => (b.repr (x - x₀) i : ℂ)) = f x := by
  obtain ⟨p, r, hp⟩ := hf
  let P : FormalMultilinearSeries ℂ (ι → ℂ) ℂ := fun m => ∑ i : Fin m → ι,
    (p m (b ∘ i) : ℂ) • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
      fun k => ContinuousLinearMap.proj (i k)
  have hP (m : ℕ) (y : E) : P m (fun _ i => (b.repr y i : ℂ)) = (p m fun _ => y : ℝ) := by
    have h1 : (p m fun _ => y) = p m fun _ => ∑ i, b.repr y i • b i := by rw [b.sum_repr]
    rw [h1, (p m).map_sum (fun _ i => b.repr y i • b i)]
    simp [P, ContinuousMultilinearMap.map_smul_univ, Function.comp_def, mul_comm]
  have hr : 0 < P.radius := by
    obtain ⟨r', h0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
    obtain ⟨C, hC, h⟩ := p.norm_mul_pow_le_of_lt_radius (hr'.trans_le hp.r_le)
    set K : ℝ≥0 := ∑ i, ‖b i‖₊ + 1
    have hK : 0 < K := by positivity
    have hK' : ∑ i, ‖b i‖ ≤ K := by
      push_cast [K]
      exact le_add_of_nonneg_right zero_le_one
    have hPm (m : ℕ) : ‖P m‖ ≤ ‖p m‖ * (K : ℝ) ^ m := by
      calc ‖P m‖ ≤ ∑ i : Fin m → ι, ‖p m‖ * ∏ k, ‖b (i k)‖ := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [norm_smul, Complex.norm_real]
            refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((p m).le_opNorm _)
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
            refine Finset.prod_le_one (fun k _ => norm_nonneg _) fun k _ => ?_
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
              simpa using norm_le_pi_norm z (i k)
        _ = ‖p m‖ * (∑ i, ‖b i‖) ^ m := by rw [Fintype.sum_pow, Finset.mul_sum]
        _ ≤ ‖p m‖ * (K : ℝ) ^ m := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) hK' m) (norm_nonneg _)
    refine lt_of_lt_of_le ?_ (P.le_radius_of_bound C (r := r' / K) fun m => ?_)
    · exact_mod_cast div_pos (by exact_mod_cast h0) hK
    · refine le_trans ?_ (h m)
      refine (mul_le_mul_of_nonneg_right (hPm m) (by positivity)).trans_eq ?_
      rw [NNReal.coe_div, div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hPs := P.hasFPowerSeriesOnBall hr
  refine ⟨P.sum, hPs.analyticAt, ?_⟩
  have hc : Tendsto (fun x => fun i => (b.repr (x - x₀) i : ℂ)) (𝓝 x₀) (𝓝 0) := by
    have := b.finiteDimensional_of_finite
    have h1 : Continuous fun x => fun i => (b.repr (x - x₀) i : ℂ) := continuous_pi fun i =>
      Complex.continuous_ofReal.comp ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
        (continuous_sub_right x₀))
    refine (h1.tendsto x₀).trans_eq (congrArg 𝓝 (funext fun i => ?_))
    simp
  filter_upwards [hc (Metric.eball_mem_nhds 0 hr), Metric.eball_mem_nhds x₀ hp.r_pos] with x h1 h2
  have h3 := hPs.hasSum h1
  have h4 := hp.hasSum_sub h2
  simp only [hP] at h3
  rw [zero_add] at h3
  exact h3.unique (Complex.ofRealCLM.hasSum h4)
