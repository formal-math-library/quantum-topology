/-
The gradient inequality of Łojasiewicz and Simon.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Canon.Lemmas.Analysis.GradientInequality.Real
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic

/-!
# The gradient inequality of Łojasiewicz and Simon

Let `G` be the gradient of an analytic function `f` on a Banach space `X`, for the inner product of
a Hilbert space into which `X` is included.  If the derivative of `G` at a zero of it is
self-adjoint with compact resolvent, then the growth of `f` is there small against `G`.  The zeros
of the components of `G` orthogonal to the kernel of the derivative are a surface of finite
dimension, and on it the inequality is that of real analytic functions of finitely many variables.

## Main results

* `SpectralFlow.CompactResolvent.isLittleO_gradient`: the inequality.
-/

open Asymptotics Filter
open scoped RealInnerProductSpace Topology

namespace SpectralFlow.CompactResolvent

section Kernel

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The kernel has finite dimension. -/
theorem finiteDimensional_ker (h : CompactResolvent j T) : FiniteDimensional ℝ T.ker := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  set e := equivOfBijective hc
  set S : X →L[ℝ] X := (e.symm : 𝓗 →L[ℝ] X) ∘L (-c • j)
  have hS : IsCompactOperator S := (h.isCompactOperator.smul (-c)).clm_comp (e.symm : 𝓗 →L[ℝ] X)
  have h1 : ∀ a ∈ T.ker, S a = a := fun a ha => by
    have h2 : e a = -c • j a := by
      have h3 : T a = 0 := ha
      simp [e, h3]
    simp only [S, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    rw [← h2]
    exact e.symm_apply_apply a
  have h2 : ∀ a ∈ T.ker, (S : X →ₗ[ℝ] X) a ∈ T.ker := fun a ha => by
    rw [ContinuousLinearMap.coe_coe, h1 a ha]
    exact ha
  have h3 := IsCompactOperator.restrict' (f := (S : X →ₗ[ℝ] X)) hS h2
  have h4 : ⇑((S : X →ₗ[ℝ] X).restrict h2) = id := funext fun a => Subtype.ext (h1 a a.2)
  rw [h4] at h3
  exact .of_isCompactOperator_id h3

/-- The operator becomes bijective when the projection onto the kernel is added. -/
theorem bijective_add_starProjection (h : CompactResolvent j T)
    [(T.ker.map (j : X →ₗ[ℝ] 𝓗)).HasOrthogonalProjection] :
    Function.Bijective (T + (T.ker.map (j : X →ₗ[ℝ] 𝓗)).starProjection ∘L j) := by
  set K := T.ker.map (j : X →ₗ[ℝ] 𝓗)
  have hinj : Function.Injective (T + K.starProjection ∘L j) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : T a ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨b, hb, rfl⟩
      have h2 : T b = 0 := hb
      rw [ContinuousLinearMap.coe_coe, h.symm, h2, inner_zero_right]
    have h3 : T a = -K.starProjection (j a) := eq_neg_of_add_eq_zero_left ha
    have h4 : T a = 0 := by
      refine (Submodule.disjoint_def.1 K.orthogonal_disjoint) _ ?_ h1
      rw [h3]
      exact K.neg_mem (K.starProjection_apply_mem _)
    have h5 : K.starProjection (j a) = j a :=
      K.starProjection_eq_self_iff.2 ⟨a, h4, rfl⟩
    rw [h4, h5, zero_eq_neg] at h3
    exact h.injective (h3.trans (map_zero j).symm)
  obtain ⟨c, hc⟩ := h.exists_bijective
  have heq : T + K.starProjection ∘L j =
      (equivOfBijective hc : X →L[ℝ] 𝓗) + (K.starProjection ∘L j + c • j) := by
    ext a
    simp
  rw [heq] at hinj ⊢
  exact bijective_add_of_isCompactOperator _
    ((h.isCompactOperator.clm_comp K.starProjection).add (h.isCompactOperator.smul c)) hinj

end Kernel

/-- **The inequality of Łojasiewicz and Simon**: near a zero of its gradient, the growth of an
analytic function is small against the gradient, provided that the derivative of the gradient is
self-adjoint with compact resolvent. -/
theorem isLittleO_gradient {X H : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {j : X →L[ℝ] H} {f : X → ℝ} {G : X → H} {x₀ : X} (hf : AnalyticAt ℝ f x₀)
    (hG : AnalyticAt ℝ G x₀) (hfG : ∀ᶠ x in 𝓝 x₀, HasFDerivAt f (innerSL ℝ (G x) ∘L j) x)
    (h0 : G x₀ = 0) (hL : CompactResolvent j (fderiv ℝ G x₀)) :
    (fun x => f x - f x₀) =o[𝓝 x₀] G := by
  set T := fderiv ℝ G x₀
  have := hL.finiteDimensional_ker
  set K : Submodule ℝ H := T.ker.map (j : X →ₗ[ℝ] H)
  have : FiniteDimensional ℝ K := inferInstanceAs
    (FiniteDimensional ℝ (T.ker.map (j : X →ₗ[ℝ] H)))
  -- the chart in which the gradient has its values in `K`
  set e := equivOfBijective hL.bijective_add_starProjection
  set Φ : X → H := fun x => G x + K.starProjection (j (x - x₀))
  have hΦ0 : Φ x₀ = 0 := by simp [Φ, h0]
  have hΦ : ContDiffAt ℝ ⊤ Φ x₀ := by
    have h1 : ContDiffAt ℝ ⊤ G x₀ := hG.contDiffAt
    have h2 : ContDiff ℝ ⊤ fun x => K.starProjection (j (x - x₀)) :=
      K.starProjection.contDiff.comp (j.contDiff.comp (contDiff_id.sub contDiff_const))
    exact h1.add h2.contDiffAt
  have hΦ' : HasFDerivAt Φ (e : X →L[ℝ] H) x₀ :=
    hG.differentiableAt.hasFDerivAt.add (K.starProjection.hasFDerivAt.comp x₀
      (j.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)))
  set Ψ := hΦ.localInverse hΦ' (by simp)
  have hΨ : ContDiffAt ℝ ⊤ Ψ 0 := hΦ0 ▸ hΦ.to_localInverse hΦ' (by simp)
  have hΨ0 : Ψ 0 = x₀ := by
    rw [← hΦ0]
    exact hΦ.localInverse_apply_image hΦ' (by simp)
  have hΨΦ : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x :=
    (hΦ.hasStrictFDerivAt' hΦ' (by simp)).eventually_left_inverse
  -- the point of the surface below a point
  set k : X → K := fun x => K.orthogonalProjectionOnto (j (x - x₀))
  have hk : Tendsto k (𝓝 x₀) (𝓝 0) :=
    ((K.orthogonalProjectionOnto ∘L j).continuous.comp (continuous_sub_right x₀)).tendsto' x₀ 0
      (by simp)
  have hk' : Tendsto (fun x => (k x : H)) (𝓝 x₀) (𝓝 0) :=
    (continuous_subtype_val.tendsto' (0 : K) 0 rfl).comp hk
  have hy : Tendsto (fun x => Ψ (k x)) (𝓝 x₀) (𝓝 x₀) := by
    have h1 := hΨ.continuousAt.tendsto.comp hk'
    rwa [hΨ0] at h1
  have h1 : (fun x => x - Ψ (k x)) =O[𝓝 x₀] G := by
    have h2 : Tendsto (fun x => (Φ x, (k x : H))) (𝓝 x₀) (𝓝 (0, 0)) := by
      have h3 := hΦ.continuousAt.tendsto
      rw [hΦ0] at h3
      exact h3.prodMk_nhds hk'
    refine ((hΨ.hasStrictFDerivAt (by simp)).isBigO_sub.comp_tendsto h2).congr' ?_ ?_
    · exact hΨΦ.mono fun x hx => by simp [hx]
    · exact .of_forall fun x => add_sub_cancel_right (G x) (k x : H)
  have hxy : Tendsto (fun x => (x, Ψ (k x))) (𝓝 x₀) (𝓝 (x₀, x₀)) := tendsto_id.prodMk_nhds hy
  have h2 : (fun x => G (Ψ (k x))) =O[𝓝 x₀] G := by
    have h3 := ((hG.contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto hxy
    exact ((isBigO_refl G (𝓝 x₀)).sub (h3.trans h1)).congr_left fun x => sub_sub_cancel _ _
  have h3 : (fun x => f x - f (Ψ (k x))) =o[𝓝 x₀] G := by
    have h4 : HasStrictFDerivAt f (0 : X →L[ℝ] ℝ) x₀ :=
      (hf.contDiffAt (n := 1)).hasStrictFDerivAt' (by simpa [h0] using hfG.self_of_nhds) one_ne_zero
    exact ((h4.isLittleO.comp_tendsto hxy).congr_left fun x => by simp).trans_isBigO h1
  -- the inequality on the surface
  set g : K → ℝ := fun z => f (Ψ z) - f x₀
  have hg : AnalyticAt ℝ g 0 := by
    have h4 : ContDiffAt ℝ ⊤ (fun z : K => Ψ z) 0 :=
      hΨ.comp (0 : K) K.subtypeL.contDiff.contDiffAt
    have h5 : ContDiffAt ℝ ⊤ f (Ψ (0 : K)) := by
      rw [ZeroMemClass.coe_zero, hΨ0]
      exact hf.contDiffAt
    exact ((h5.comp (0 : K) h4).sub contDiffAt_const).analyticAt
  have hg0 : g 0 = 0 := by simp [g, hΨ0]
  have hg' : fderiv ℝ g =O[𝓝 0] fun z => G (Ψ z) := by
    have h4 : Tendsto (fun z : K => (z : H)) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto' _ _ rfl
    have h5 : Tendsto (fun z : K => Ψ z) (𝓝 0) (𝓝 x₀) := by
      have h6 := hΨ.continuousAt.tendsto.comp h4
      rwa [hΨ0] at h6
    have h6 : ContinuousAt (fderiv ℝ Ψ) 0 := hΨ.continuousAt_fderiv (by simp)
    refine .of_bound (‖j‖ * (‖fderiv ℝ Ψ 0‖ + 1)) ?_
    filter_upwards [h5.eventually hfG, h4.eventually (hΨ.eventually (by simp)),
      h4.eventually (h6.norm.eventually_le_const (lt_add_one _))] with z h7 h8 h9
    have h10 : HasFDerivAt g ((innerSL ℝ (G (Ψ z)) ∘L j) ∘L fderiv ℝ Ψ z ∘L K.subtypeL) z :=
      (h7.comp z ((h8.differentiableAt (by simp)).hasFDerivAt.comp z
        K.subtypeL.hasFDerivAt)).sub_const _
    rw [h10.fderiv]
    calc _ ≤ ‖innerSL ℝ (G (Ψ z))‖ * ‖j‖ * (‖fderiv ℝ Ψ z‖ * ‖K.subtypeL‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) (by positivity))
      _ ≤ ‖G (Ψ z)‖ * ‖j‖ * ((‖fderiv ℝ Ψ 0‖ + 1) * 1) := by
          rw [innerSL_apply_norm]
          gcongr
          exact K.norm_subtypeL_le
      _ = _ := by ring
  have h4 := ((hg.isLittleO_fderiv hg0).comp_tendsto hk).trans_isBigO
    ((hg'.comp_tendsto hk).trans h2)
  exact (h3.add h4).congr_left fun x => by simp [g]

end SpectralFlow.CompactResolvent
