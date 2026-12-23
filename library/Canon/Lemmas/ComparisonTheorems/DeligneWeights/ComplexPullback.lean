/-
Pull-backs of holomorphic forms from `ℂ^d`.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.LogForm
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.OpenForms
import Canon.Lemmas.Manifold.DifferentialForm.PullbackAt

/-!
# Pull-backs of holomorphic forms

A form on `ℂ^d` with complex multilinear values is pulled back along a map from a real manifold to
`ℂ^d`; the result is a complex-valued form.

## Main definitions

* `ComparisonTheorems.DeligneWeights.complexPullback I f β`: the pull-back of `β` along `f`.

## Main results

* `ComparisonTheorems.DeligneWeights.complexPullback_comp`: the pull-back along the composition with a
  holomorphic map.
* `ComparisonTheorems.DeligneWeights.isSmoothFormAt_complexPullback`: pull-backs of holomorphic forms are
  smooth.
* `ComparisonTheorems.DeligneWeights.extDeriv_complexPullback`: the exterior derivative of a pull-back.
-/

open Filter Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {d d' k : ℕ}
  {f g : N → Fin d → ℂ} {x : N} {β γ : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ}

variable (I) in
/-- The **pull-back** of a form on `ℂ^d` with complex multilinear values along a map to `ℂ^d`. -/
def complexPullback (f : N → Fin d → ℂ) (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) (x : N) :
    TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ :=
  ((β (f x)).restrictScalars ℝ).compContinuousLinearMap (mfderiv I 𝓘(ℝ, Fin d → ℂ) f x)

/-- The pull-back of a form has on tangent vectors the value of the form on their images under the
derivative of the map. -/
theorem complexPullback_apply (v : Fin k → TangentSpace I x) :
    complexPullback I f β x v = β (f x) fun l => mfderiv I 𝓘(ℝ, Fin d → ℂ) f x (v l) :=
  rfl

/-- The pull-back at a point depends only on the map near this point and on the value of the form
at its image. -/
theorem complexPullback_congr (h : f =ᶠ[𝓝 x] g) (hβ : β (g x) = γ (g x)) :
    complexPullback I f β x = complexPullback I g γ x := by
  ext v
  rw [complexPullback_apply, complexPullback_apply, h.mfderiv_eq, h.self_of_nhds, hβ]

/-- The pull-back of a sum of forms is the sum of the pull-backs. -/
theorem complexPullback_add :
    complexPullback I f (β + γ) x = complexPullback I f β x + complexPullback I f γ x :=
  rfl

/-- The pull-back of a complex multiple of a form is the same multiple of the pull-back. -/
theorem complexPullback_smul (c : ℂ) :
    complexPullback I f (c • β) x = c • complexPullback I f β x :=
  rfl

/-- The derivative of the composition with a holomorphic map. -/
theorem mfderiv_comp_apply {φ : (Fin d → ℂ) → Fin d' → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, Fin d → ℂ) f x) (hφ : DifferentiableAt ℂ φ (f x))
    (v : TangentSpace I x) : mfderiv I 𝓘(ℝ, Fin d' → ℂ) (φ ∘ f) x v =
      fderiv ℂ φ (f x) (mfderiv I 𝓘(ℝ, Fin d → ℂ) f x v) := by
  have h := (hφ.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp x hf.hasMFDerivAt
  rw [h.mfderiv]
  rfl

/-- The pull-back along the composition with a holomorphic map. -/
theorem complexPullback_comp {φ : (Fin d → ℂ) → Fin d' → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, Fin d → ℂ) f x) (hφ : DifferentiableAt ℂ φ (f x))
    (β : (Fin d' → ℂ) → (Fin d' → ℂ) [⋀^Fin k]→L[ℂ] ℂ) :
    complexPullback I (φ ∘ f) β x =
      complexPullback I f (fun z => (β (φ z)).compContinuousLinearMap (fderiv ℂ φ z)) x := by
  ext v
  refine congrArg (β (φ (f x))) (funext fun l => ?_)
  exact mfderiv_comp_apply hf hφ (v l)

/-- A form on `ℂ^d` is determined by its pull-back along a submersion. -/
theorem eq_of_complexPullback_eq (hf : Function.Surjective (mfderiv I 𝓘(ℝ, Fin d → ℂ) f x))
    (h : complexPullback I f β x = complexPullback I f γ x) : β (f x) = γ (f x) := by
  ext v
  choose w hw using fun l => hf (v l)
  have h1 := DFunLike.congr_fun h w
  rw [complexPullback_apply, complexPullback_apply] at h1
  simpa only [hw] using h1

/-- The exterior derivative over the real numbers of a holomorphic form. -/
theorem extDeriv_restrictScalars {z : Fin d → ℂ} (hβ : DifferentiableAt ℂ β z) :
    _root_.extDeriv (fun y => (β y).restrictScalars ℝ) z =
      (_root_.extDeriv β z).restrictScalars ℝ := by
  have h : DifferentiableAt ℝ (fun y => (β y).restrictScalars ℝ) z :=
    (ContinuousAlternatingMap.restrictScalarsCLM (𝕜 := ℂ) ℝ (E := Fin d → ℂ) (F := ℂ)
      (ι := Fin k)).differentiableAt.comp z (hβ.restrictScalars ℝ)
  ext v
  refine (extDeriv_apply h v).trans (Eq.trans ?_ (extDeriv_apply hβ v).symm)
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have h1 : DifferentiableAt ℂ (fun y => β y (i.removeNth v)) z :=
    hβ.continuousAlternatingMap_apply_const _
  exact DFunLike.congr_fun (h1.fderiv_restrictScalars ℝ) (v i)

variable [IsManifold I ∞ N]

/-- The pull-back of a holomorphic form along a smooth map is smooth. -/
theorem isSmoothFormAt_complexPullback (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin d → ℂ) ∞ f y)
    (hβ : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℂ β z) :
    IsSmoothFormAt I (complexPullback I f β) x := by
  obtain ⟨V, hV, hVo, hx⟩ := eventually_nhds_iff.1 hβ
  have h1 : ContDiffAt ℝ ∞ (fun z => (β z).restrictScalars ℝ) (f x) :=
    (ContinuousAlternatingMap.restrictScalarsCLM (𝕜 := ℂ) ℝ (E := Fin d → ℂ) (F := ℂ)
      (ι := Fin k)).contDiff.contDiffAt.comp _
        (((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hVo fun z hz =>
          (hV z hz).differentiableWithinAt).contDiffAt (hVo.mem_nhds hx)).restrict_scalars ℝ)
  refine contDiffWithinAt_formInChart_pullback (η := fun z => (β z).restrictScalars ℝ) hf ?_
  exact (congrArg (ContDiffWithinAt ℝ ∞ · _ _)
    (formInChart_modelSpace 𝓘(ℝ, Fin d → ℂ) (V := ℂ) (k := k) _ _)).mpr h1.contDiffWithinAt

/-- **The exterior derivative of the pull-back** of a holomorphic form. -/
theorem extDeriv_complexPullback (hf : ContMDiffAt I 𝓘(ℝ, Fin d → ℂ) ∞ f x)
    (hβ : DifferentiableAt ℂ β (f x)) :
    extDeriv I (complexPullback I f β) x = complexPullback I f (_root_.extDeriv β) x := by
  have h1 : DifferentiableAt ℝ (fun z => (β z).restrictScalars ℝ) (f x) :=
    (ContinuousAlternatingMap.restrictScalarsCLM (𝕜 := ℂ) ℝ (E := Fin d → ℂ) (F := ℂ)
      (ι := Fin k)).differentiableAt.comp _ (hβ.restrictScalars ℝ)
  refine (extDeriv_pullback_apply_of_contMDiffAt (θ := fun z => (β z).restrictScalars ℝ) hf
    ((congrArg (DifferentiableWithinAt ℝ · _ _) (formInChart_modelSpace 𝓘(ℝ, Fin d → ℂ) (V := ℂ)
      (k := k) _ _)).mpr h1.differentiableWithinAt)).trans ?_
  have h2 := congrFun (extDeriv_self (V := ℂ) (k := k) fun z => (β z).restrictScalars ℝ) (f x)
  exact congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ => A.compContinuousLinearMap
    (mfderiv I 𝓘(ℝ, Fin d → ℂ) f x)) (h2.trans (extDeriv_restrictScalars hβ))

end ComparisonTheorems.DeligneWeights
