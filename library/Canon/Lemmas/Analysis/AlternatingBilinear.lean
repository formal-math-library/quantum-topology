/-
Smooth fields of alternating bilinear maps as differential forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Alternating bilinear maps as two-forms

An alternating bilinear map on a normed space is a two-form, linearly and continuously.  For a
differentiable field of such maps the exterior derivative on three vectors is the cyclic sum of
the derivatives.

## Main definitions

* `ContinuousLinearMap.toTwoForm`: half the alternation of a bilinear map.

## Main results

* `ContinuousLinearMap.toTwoForm_apply`: the values on an alternating map.
* `ContinuousLinearMap.isSmoothForm_toTwoForm`, `ContinuousLinearMap.extDeriv_toTwoForm`: fields.
-/

open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Half the alternation of a bilinear map, as a two-form. -/
def toTwoForm : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] X [⋀^Fin 2]→L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).comp
    (compL ℝ X (X →L[ℝ] ℝ) (X [⋀^Fin 1]→L[ℝ] ℝ)
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The two-form on two vectors. -/
theorem toTwoForm_apply_pair (b : X →L[ℝ] X →L[ℝ] ℝ) (u v : X) :
    toTwoForm b ![u, v] = 2⁻¹ * (b u v - b v u) := by
  simp [toTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth, Fin.succAbove]
  ring

/-- On an alternating map the two-form has its values. -/
theorem toTwoForm_apply {b : X →L[ℝ] X →L[ℝ] ℝ} (h : ∀ u v, b v u = -b u v) (u v : X) :
    toTwoForm b ![u, v] = b u v := by
  rw [toTwoForm_apply_pair, h u v]
  ring

/-- A smooth field gives a smooth form. -/
theorem isSmoothForm_toTwoForm {Φ : X → X →L[ℝ] X →L[ℝ] ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    Manifold.IsSmoothForm 𝓘(ℝ, X) (M := X) fun x => toTwoForm (X := X) (Φ x) :=
  (Manifold.isSmoothForm_self_iff _).2 ((toTwoForm (X := X)).contDiff.comp hΦ)

/-- **The exterior derivative of a field of alternating maps.** -/
theorem extDeriv_toTwoForm {Φ : X → X →L[ℝ] X →L[ℝ] ℝ} {x : X} (hΦ : DifferentiableAt ℝ Φ x)
    (h : ∀ y u v, Φ y v u = -Φ y u v) (u v w : X) :
    Manifold.extDeriv 𝓘(ℝ, X) (M := X) (fun y => toTwoForm (X := X) (Φ y)) x ![u, v, w] =
      fderiv ℝ Φ x u v w + fderiv ℝ Φ x v w u + fderiv ℝ Φ x w u v := by
  have hval : ∀ a b c, fderiv ℝ (fun y => toTwoForm (Φ y) ![a, b]) x c = fderiv ℝ Φ x c a b :=
    fun a b c => by
      rw [show (fun y => toTwoForm (Φ y) ![a, b]) =
        ((apply ℝ ℝ b).comp (apply ℝ (X →L[ℝ] ℝ) a)) ∘ Φ from
          funext fun y => toTwoForm_apply (h y) a b,
        (((apply ℝ ℝ b).comp (apply ℝ (X →L[ℝ] ℝ) a)).hasFDerivAt.comp x
          hΦ.hasFDerivAt).fderiv]
      rfl
  have hswap : ∀ c a b, fderiv ℝ Φ x c b a = -fderiv ℝ Φ x c a b := fun c a b => by
    rw [← hval b a c, ← hval a b c, show (fun y => toTwoForm (Φ y) ![b, a]) =
      fun y => -toTwoForm (Φ y) ![a, b] from funext fun y => by
        rw [toTwoForm_apply (h y), toTwoForm_apply (h y), h], fderiv_fun_neg]
    rfl
  rw [Manifold.extDeriv_self]
  refine (extDeriv_apply (((toTwoForm (X := X)).differentiableAt).comp x hΦ)
    ![u, v, w]).trans ?_
  have e0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := funext fun i => by fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := funext fun i => by fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := funext fun i => by fin_cases i <;> rfl
  rw [Fin.sum_univ_three]
  simp only [Function.comp_apply, e0, e1, e2, hval]
  simp [hswap v w u, pow_two]

end ContinuousLinearMap
