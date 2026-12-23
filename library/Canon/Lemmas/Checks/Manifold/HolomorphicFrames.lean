/-
The operator `∂̄` on tensor valued forms in terms of holomorphic frames.
-/
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality

/-!
# `∂̄` in holomorphic frames

The `∂̄` of a holomorphic vector bundle is usually given in local holomorphic frames: a form of type
`(0, q)` with values in the bundle is `∑ i, η i ⊗ e i` with scalar forms `η i`, and its `∂̄` is
`∑ i, ∂̄(η i) ⊗ e i`.  For the tensor powers of the cotangent bundle the library takes the
components in the charts instead; here the usual formula is proved for it, for all frames.

## Main results

* `Checks.HolomorphicFrames.tensorDolbeault_eq_sum`: the formula in a holomorphic frame.
* `Checks.HolomorphicFrames.tensorDolbeault_zeroTensorForm_eq_zero_iff`: a smooth tensor field is
  killed by `∂̄` exactly when it is holomorphic.
-/

open Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.HolomorphicFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- `∂̄` of a scalar form at a point, in the chart at the point. -/
theorem dolbeault_eq {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (hη : η ∈ antilinearForms E X q) (x : X) :
    (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from dolbeault η x) =
      antilinearPart (_root_.extDeriv (formInChartB 𝓘(ℝ, E) x η) (extChartAt 𝓘(ℂ, E) x x)) := by
  rw [dolbeault_eq_antilinearPart hη.1 hη.2 x]
  change antilinearPart (extDerivWithin (formInChartB 𝓘(ℝ, E) x η) _ _) = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  rfl

/-- In the preferred chart at `x` a tensor field has the same value at `x` as on the manifold. -/
theorem tensorFieldInChart_center (ψ : X → CovariantTensor E r) (x : X) :
    tensorFieldInChart x ψ (extChartAt 𝓘(ℂ, E) x x) = ψ x := by
  refine ContinuousMultilinearMap.ext fun w => ?_
  rw [tensorFieldInChart_apply, extChartAt_to_inv x]
  simp only [chartDeriv_center]

/-- Let the tensor fields `e i` be complex differentiable at `x` in the chart at `x`, and let the
form `Φ` be `∑ i, η i ⊗ e i` near `x`.  Then `∂̄Φ` is `∑ i, ∂̄(η i) ⊗ e i` at `x`. -/
theorem tensorDolbeault_eq_sum
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}
    (hΦ : IsSmoothTensorForm Φ) {ι : Type*} [Fintype ι] {x : X} {e : ι → X → CovariantTensor E r}
    (he : ∀ i, DifferentiableAt ℂ (tensorFieldInChart x (e i)) (extChartAt 𝓘(ℂ, E) x x))
    {η : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (hη : ∀ i, η i ∈ antilinearForms E X q)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, Φ y v = ∑ i, η i y v • e i y) (v : Fin (q + 1) → E) :
    tensorDolbeault Φ hΦ x v = ∑ i, dolbeault (η i) x v • e i x := by
  let c := extChartAt 𝓘(ℂ, E) x x
  let P : E → E [⋀^Fin q]→L[ℝ] (ι → ℂ) := fun z =>
    ContinuousAlternatingMap.pi fun i => formInChartB 𝓘(ℝ, E) x (η i) z
  let S : E → (ι → ℂ) →L[ℂ] CovariantTensor E r := fun z =>
    ∑ i, (ContinuousLinearMap.proj i).smulRight (tensorFieldInChart x (e i) z)
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hS : DifferentiableAt ℂ S c := DifferentiableAt.fun_sum fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ (ι → ℂ) (CovariantTensor E r)
      (ContinuousLinearMap.proj i)).differentiableAt).comp c (he i)
  have hP : ∀ᶠ y in 𝓝 c, IsAntilinearForm (P y) := Filter.eventually_of_mem hn fun y hy v j =>
    funext fun i => isAntilinearForm_formInChartB (hη i).2 x hy v j
  have hd : DifferentiableAt ℝ P c := by
    classical
    have hF : ∀ i, DifferentiableAt ℝ (formInChartB 𝓘(ℝ, E) x (η i)) c := fun i =>
      (((hη i).1 x).contDiffAt hn).differentiableAt (by simp)
    have hsum : P = fun z => ∑ i, ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ (ι → ℂ)
        (Fin q) (ContinuousLinearMap.single ℝ (fun _ : ι => ℂ) i)
          (formInChartB 𝓘(ℝ, E) x (η i) z) := funext fun z =>
      ContinuousAlternatingMap.ext fun v => by
        simp [P, Finset.univ_sum_single]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ => (ContinuousLinearMap.differentiableAt _).comp c (hF i)
  have hSP : ∀ z (v : Fin q → E), S z (P z v) =
      ∑ i, formInChartB 𝓘(ℝ, E) x (η i) z v • tensorFieldInChart x (e i) z := fun z v => by
    simp [S, P]
  have hev : tensorFormInChart x Φ =ᶠ[𝓝 c] fun z =>
      ((S z).restrictScalars ℝ).compContinuousAlternatingMap (P z) := by
    have hx : ContinuousAt (extChartAt 𝓘(ℂ, E) x).symm c := continuousAt_extChartAt_symm x
    have hc : (extChartAt 𝓘(ℂ, E) x).symm c = x := extChartAt_to_inv x
    rw [ContinuousAt, hc] at hx
    filter_upwards [hx.eventually h] with z hz
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hSP z v) w).symm
    refine (DFunLike.congr_fun (hz _) _).trans ?_
    rw [sum_apply, sum_apply]
    rfl
  have hi : ∀ i, antilinearPart (_root_.extDeriv P c) v i = dolbeault (η i) x v := fun i => by
    have := antilinearPart_extDeriv_clm (S := fun _ : E => ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι => ℂ) i) (differentiableAt_const _) hP hd
    refine (DFunLike.congr_fun this v).symm.trans ?_
    exact (DFunLike.congr_fun (dolbeault_eq (hη i) x) v).symm
  change antilinearPart (_root_.extDeriv (tensorFormInChart x Φ) c) v = _
  rw [hev.extDeriv_eq, antilinearPart_extDeriv_clm hS hP hd]
  change S c (antilinearPart (_root_.extDeriv P c) v) = _
  have hSc : ∀ a : ι → ℂ, S c a = ∑ i, a i • e i x := fun a => by
    simp only [S, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (tensorFieldInChart_center (e i) x)
  rw [hSc]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • e i x) (hi i)

/-- The Cauchy–Riemann equations. -/
theorem differentiableAt_of_dbarAt_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : E → V} {z : E} (hf : DifferentiableAt ℝ f z) (h : dbarAt f z = 0) :
    DifferentiableAt ℂ f z := by
  refine (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (f' := dholAt f z)
    (ContinuousLinearMap.ext fun u => ?_)).differentiableAt
  have hu : (2 : ℂ)⁻¹ • (fderiv ℝ f z u + Complex.I • fderiv ℝ f z (Complex.I • u)) = 0 :=
    DFunLike.congr_fun h u
  rw [smul_eq_zero_iff_right (by norm_num)] at hu
  change (2 : ℂ)⁻¹ • (fderiv ℝ f z u - Complex.I • fderiv ℝ f z (Complex.I • u)) = fderiv ℝ f z u
  rw [← neg_eq_of_add_eq_zero_right hu, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- A smooth tensor field is killed by `∂̄` exactly when it is holomorphic in every chart. -/
theorem tensorDolbeault_zeroTensorForm_eq_zero_iff {ψ : X → CovariantTensor E r}
    (hψ : IsSmoothTensorForm (zeroTensorForm ψ)) :
    tensorDolbeault (zeroTensorForm ψ) hψ = 0 ↔
      ∀ a : X, DifferentiableOn ℂ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, E) a).target := by
  constructor
  · intro h a z hz
    have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz
    have hd : DifferentiableAt ℝ (tensorFieldInChart a ψ) z :=
      (ContinuousAlternatingMap.apply ℝ E (CovariantTensor E r)
        (0 : Fin 0 → E)).differentiableAt.comp z
          (((hψ.2 a).contDiffAt hn).differentiableAt (by simp))
    refine (differentiableAt_of_dbarAt_eq_zero hd ?_).differentiableWithinAt
    have h1 := tensorFormInChart_tensorDolbeault hψ hz
    have e : tensorFormInChart a (zeroTensorForm ψ) = fun z =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (tensorFieldInChart a ψ z) :=
      funext (tensorFormInChart_zeroTensorForm ψ a)
    rw [h, e, extDeriv_constOfIsEmpty, antilinearPart_ofSubsingleton] at h1
    refine ContinuousLinearMap.ext fun u => ?_
    refine (DFunLike.congr_fun h1 fun _ => u).symm.trans ?_
    exact ContinuousMultilinearMap.ext fun w => rfl
  · intro h
    rw [tensorDolbeault_zeroTensorForm]
    funext x
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    change dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, E) x x) (v 0) = 0
    rw [dbarAt_eq_zero ((h x).differentiableAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))]
    rfl

end Checks.HolomorphicFrames

end
