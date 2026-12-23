/-
The gradient inequality for real analytic functions.
-/
import Canon.Lemmas.Analysis.Complex.RealAnalyticExtension
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.CurveSelection

/-!
# The gradient inequality for real analytic functions

Near a zero a real analytic function of finitely many variables is small against its derivative.
This is known for holomorphic functions, and real analytic functions extend to holomorphic ones.

## Main results

* `AnalyticAt.isLittleO_fderiv`: the inequality.
-/

open Asymptotics Filter Module
open scoped Topology

/-- **The gradient inequality**: near a zero a real analytic function is small against its
derivative. -/
theorem AnalyticAt.isLittleO_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) (h0 : f x₀ = 0) :
    f =o[𝓝 x₀] fderiv ℝ f := by
  set b := finBasis ℝ E
  obtain ⟨F, hF, hFf⟩ := hf.exists_complexExtension b
  -- the coordinates
  set L : E →L[ℝ] (Fin (finrank ℝ E) → ℂ) :=
    .pi fun i => Complex.ofRealCLM ∘L (b.coord i).toContinuousLinearMap
  have hL (i) : L (b i) = Pi.single i 1 := by
    ext j
    simp only [L, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Complex.ofRealCLM_apply, Pi.single_apply, eq_comm (a := i)]
    split_ifs <;> simp
  have hFf' : ∀ᶠ x in 𝓝 x₀, F (L (x - x₀)) = f x := hFf
  have hc : Tendsto (fun x => L (x - x₀)) (𝓝 x₀) (𝓝 0) :=
    (L.continuous.comp (continuous_sub_right x₀)).tendsto' x₀ 0 (by simp)
  have hF0 : F 0 = 0 := by
    have h1 := hFf'.self_of_nhds
    rw [sub_self, map_zero] at h1
    rw [h1, h0, Complex.ofReal_zero]
  have h1 := (FurtherNotions.VanishingCycles.isLittleO_fderiv hF hF0).comp_tendsto hc
  refine IsLittleO.trans_isBigO (g := fun x => fderiv ℂ F (L (x - x₀))) ?_ ?_
  · have h2 : (fun x => ‖F (L (x - x₀))‖) =ᶠ[𝓝 x₀] fun x => ‖f x‖ :=
      hFf'.mono fun x hx => by simp only [hx, Complex.norm_real]
    exact (h1.norm_left.congr' h2 .rfl).of_norm_left
  · refine .of_bound (∑ i, ‖b i‖) ?_
    filter_upwards [hFf'.eventually_nhds, hc.eventually hF.eventually_analyticAt] with x h2 h3
    set D := fderiv ℂ F (L (x - x₀))
    have h4 : HasFDerivAt (fun y => (f y : ℂ)) (D.restrictScalars ℝ ∘L L) x :=
      ((h3.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))).congr_of_eventuallyEq
          (h2.mono fun y hy => hy.symm)
    have h5 : HasFDerivAt f (Complex.reCLM ∘L D.restrictScalars ℝ ∘L L) x :=
      Complex.reCLM.hasFDerivAt.comp x h4
    have h6 (v : E) : D (L v) = (fderiv ℝ f x v : ℝ) := by
      rw [h5.fderiv]
      exact congrArg (fun A : E →L[ℝ] ℂ => A v)
        (h4.unique (Complex.ofRealCLM.hasFDerivAt.comp x h5))
    refine D.opNorm_le_bound (by positivity) fun z => ?_
    calc ‖D z‖ = ‖∑ i, z i • D (L (b i))‖ := by
          simp_rw [hL, ← map_smul, ← map_sum]
          congr 2
          exact pi_eq_sum_univ' z
      _ ≤ ∑ i, ‖z i‖ * (‖fderiv ℝ f x‖ * ‖b i‖) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_smul, h6, Complex.norm_real]
          gcongr
          exact (fderiv ℝ f x).le_opNorm _
      _ ≤ ∑ i, ‖z‖ * (‖fderiv ℝ f x‖ * ‖b i‖) := by
          gcongr with i
          exact norm_le_pi_norm z i
      _ = (∑ i, ‖b i‖) * ‖fderiv ℝ f x‖ * ‖z‖ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
