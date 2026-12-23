import Canon.Lemmas.Checks.ConnectionOneZero
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality

/-!
# Tensor valued forms and vector fields

A form with values in the covariant tensors of rank `r` and `r` vector fields give a scalar form.

* `Checks.TensorForms.isSmoothTensorForm_iff`: on a Hausdorff complex manifold of finite dimension
  a form with values in the covariant tensors is smooth of type `(0, q)` exactly when its
  contractions with smooth vector fields are smooth scalar forms of type `(0, q)`.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set Manifold Checks.SmoothFields Checks.ConnectionOneZero

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.TensorForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

/-- A family of tensor valued forms on a space of finite dimension is smooth when its values
are. -/
theorem contDiffAt_of_apply [FiniteDimensional ℂ E] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : Y → E [⋀^Fin q]→L[ℝ] CovariantTensor E r} {y : Y}
    (h : ∀ v w, ContDiffAt ℝ ∞ (fun y => F y v w) y) : ContDiffAt ℝ ∞ F y := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℂ E
  let val : (E [⋀^Fin q]→L[ℝ] CovariantTensor E r) →L[ℝ]
      ((Fin q → Fin (Module.finrank ℝ E)) × (Fin r → Fin (Module.finrank ℂ E))) → ℂ :=
    ContinuousLinearMap.pi fun l =>
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => E) ℂ
        fun i => c (l.2 i)).restrictScalars ℝ).comp
        (ContinuousAlternatingMap.apply ℝ E (CovariantTensor E r) fun i => b (l.1 i))
  have hinj : Function.Injective val := fun M N hMN =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => b) fun l =>
          ContinuousMultilinearMap.toMultilinearMap_injective
            (Module.Basis.ext_multilinear (fun _ => c) fun k => congrFun hMN (l, k))))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hF : F = fun y => LinearMap.toContinuousLinearMap L (val (F y)) :=
    funext fun y => (DFunLike.congr_fun hL (F y)).symm
  rw [hF]
  exact (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt.comp y
    (contDiffAt_pi.2 fun l => h _ _)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- A form with values in the covariant tensors contracted with vector fields. -/
def contract (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (Y : Fin r → X → E) : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℂ from
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => E) ℂ
      fun i => Y i x).restrictScalars ℝ).compContinuousAlternatingMap
      (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ x)

variable [IsManifold 𝓘(ℂ, E) ω X]
  {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}

/-- In a chart the contraction is that of the components. -/
theorem formInChartB_contract [IsManifold 𝓘(ℝ, E) ∞ X] (Y : Fin r → X → E) (a : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (v : Fin q → E) :
    formInChartB 𝓘(ℝ, E) a (contract Φ Y) z v =
      tensorFormInChart a Φ z v fun i => fieldInChart a (Y i) z := by
  have h := fun i => chartChangeDeriv_fieldInChart (Y i) hz
  show Φ _ _ (fun i => Y i ((extChartAt 𝓘(ℂ, E) a).symm z)) =
    Φ _ _ fun i => chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (fieldInChart a (Y i) z)
  simp only [h]

/-- **Forms with values in the tensor powers of the cotangent bundle, by vector fields.** -/
theorem isSmoothTensorForm_iff [FiniteDimensional ℂ E] [T2Space X] :
    IsSmoothTensorForm Φ ↔ ∀ Y : Fin r → X → E, (∀ i, IsSmoothField (Y i)) →
      contract Φ Y ∈ antilinearForms E X q := by
  refine ⟨fun h Y hY => ⟨fun a => ?_, fun x v j => ?_⟩,
    fun h => ⟨fun x v j => ?_, fun a z hz => ?_⟩⟩
  · let T : (Fin r → E) → CovariantTensor E r →L[ℂ] ℂ :=
      (ContinuousLinearMap.id ℂ (CovariantTensor E r)).flipMultilinear
    have hT : ContDiff ℝ ∞ T := ((ContinuousLinearMap.id ℂ
      (CovariantTensor E r)).flipMultilinear.contDiff (n := ∞)).restrict_scalars ℝ
    have hT' : ContDiffOn ℝ ∞ (fun z => (T fun i => fieldInChart a (Y i) z).restrictScalars ℝ)
        (extChartAt 𝓘(ℝ, E) a).target :=
      (ContinuousLinearMap.restrictScalarsL ℂ (CovariantTensor E r) ℂ ℝ ℝ).contDiff.comp_contDiffOn
        (hT.comp_contDiffOn (contDiffOn_pi.2 fun i => isSmoothField_iff.1 (hY i) a))
    refine (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (CovariantTensor E r) ℂ
      (Fin q)).contDiff.comp_contDiffOn hT').clm_apply (h.2 a)).congr fun z hz => ?_
    exact ContinuousAlternatingMap.ext fun v => formInChartB_contract Y a hz v
  · exact congrArg (fun S : CovariantTensor E r => S fun i => Y i x) (h.1 x v j)
  · refine ContinuousMultilinearMap.ext fun w => ?_
    choose Y hY hw using fun i => exists_field (mem_extChartAt_source (I := 𝓘(ℂ, E)) x)
      (F := fun _ => w i) contDiffOn_const
    have h1 : Φ x (Function.update v j (I • v j)) (fun i => Y i x) =
        -(I • Φ x v fun i => Y i x) := (h Y hY).2 x v j
    simp only [fun i => (hw i).self_of_nhds,
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℂ, E)) x)] at h1
    exact h1
  · refine (contDiffAt_of_apply fun v w => ?_).contDiffWithinAt
    choose Y hY hw using fun i => exists_field ((extChartAt 𝓘(ℂ, E) a).map_target hz)
      (F := fun _ => w i) contDiffOn_const
    have h1 : ContDiffAt ℝ ∞ (fun y => formInChartB 𝓘(ℝ, E) a (contract Φ Y) y v) z :=
      (ContinuousAlternatingMap.apply ℝ E ℂ v).contDiff.contDiffAt.comp z
        (((h Y hY).1 a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz,
      (continuousAt_extChartAt_symm'' (I := 𝓘(ℂ, E)) hz).eventually (Filter.eventually_all.2 hw)]
      with y hy hwy
    have hy' := (extChartAt 𝓘(ℂ, E) a).map_target hy
    have h2 : ∀ i, fieldInChart a (Y i) y = w i := fun i => by
      rw [fieldInChart, hwy i, tangentCoordChange_comp ⟨⟨hy', mem_extChartAt_source _⟩, hy'⟩,
        tangentCoordChange_self hy']
    rw [formInChartB_contract Y a hy]
    simp only [h2]

end Checks.TensorForms

end
