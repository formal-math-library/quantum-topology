/-
Symplectic forms on open parts of a vector space, and the product forms.
-/
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SubmersionDescent

/-!
# The product forms

## Main results

* `BareCurves.exists_symplecticForm_opens`: closed nondegenerate forms on open parts of a vector
  space.
* `BareCurves.exists_isProductForm`: the forms `c dp ∧ dθ + c' (dy₁ ∧ dx₁ + dy₂ ∧ dx₂)`.
-/

open ConifoldTransition.ResolvedConifoldTest (antisymm antisymm_apply)
open Manifold Set TopologicalSpace
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- **Closed nondegenerate forms on open parts of a vector space** are symplectic forms. -/
theorem exists_symplecticForm_opens {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens V} {β : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ z ∈ U, ContDiffAt ℝ ∞ β z ∧ _root_.extDeriv β z = 0)
    (hn : ∀ z ∈ U, ∀ v, (∀ w, β z ![v, w] = 0) → v = 0) :
    ∃ σ : SymplecticForm 𝓘(ℝ, V) U, ∀ (z : U) (v w : V), σ.toFun z ![v, w] = β z ![v, w] := by
  have hv : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Subtype.val : U → V) := contMDiff_subtype_val
  have hs (z : U) : ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, V) (z : V) β) (range 𝓘(ℝ, V))
      (extChartAt 𝓘(ℝ, V) (z : V) z) :=
    (hβ z z.2).1.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun (formInChart_modelSpace 𝓘(ℝ, V) (z : V) β)))
      (congrFun (formInChart_modelSpace 𝓘(ℝ, V) (z : V) β) _)
  have hpair (z : U) (v w : V) :
      pullback 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) β z ![v, w] = β z ![v, w] := by
    refine congrArg (β z) (funext fun i => ?_)
    have h := mfderiv_opens_subtype_val (I := 𝓘(ℝ, V)) U z
    fin_cases i
    · exact congrArg (fun L : V →L[ℝ] V => L v) h
    · exact congrArg (fun L : V →L[ℝ] V => L w) h
  have hc : Manifold.extDeriv 𝓘(ℝ, V) (pullback 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) β) = 0 := by
    funext z
    rw [extDeriv_pullback_apply (Filter.Eventually.of_forall fun y => hv y)
      ((hs z).differentiableWithinAt (by simp)), extDeriv_self]
    exact ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun (hβ z z.2).2 _
  obtain ⟨σ, hσ⟩ := exists_symplecticForm (isSmoothForm_of_forall_contDiffWithinAt fun z =>
    contDiffWithinAt_formInChart_pullback (Filter.Eventually.of_forall fun y => hv y) (hs z)) hc
      fun z v h => hn z z.2 v fun w => (hpair z v w).symm.trans (h w)
  exact ⟨σ, fun z v w => by rw [hσ]; exact hpair z v w⟩

/-- The area form of a coordinate. -/
private def planeForm (j : Fin 3) : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymm ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.reCLM.comp (.proj j))
    (Complex.imCLM.comp (.proj j)))

private theorem planeForm_apply (j : Fin 3) (v : Fin 2 → Fin 3 → ℂ) :
    planeForm j v = (conj (v 0 j) * v 1 j).im := by
  have h : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, planeForm, antisymm_apply]
  simp [Complex.mul_im]
  ring

/-- **The product forms exist.** -/
theorem exists_isProductForm {U : Opens (Fin 3 → ℂ)} (hU : ∀ z ∈ U, z 0 ≠ 0) {c c' : ℝ} (hc : 0 < c)
    (hc' : 0 < c') : ∃ σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U, IsProductForm c c' σ := by
  let f (w : ℂ) : ℝ := c / ‖w‖ ^ 2
  have hf (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ f w :=
    contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt (by simpa using hw)
  let β (z : Fin 3 → ℂ) : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    f (z 0) • planeForm 0 + c' • (planeForm 1 + planeForm 2)
  have hβ (z : Fin 3 → ℂ) (v w : Fin 3 → ℂ) : β z ![v, w] =
      c * ((conj (v 0) * w 0).im / ‖z 0‖ ^ 2) +
        c' * ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im) := by
    simp [β, f, planeForm_apply]
    ring
  have hfz (z : Fin 3 → ℂ) (hz : z ∈ U) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => f (z 0)) z :=
    ContDiffAt.comp (g := f) z (hf _ (hU z hz)) (contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt
  have hβz (z : Fin 3 → ℂ) (hz : z ∈ U) : ContDiffAt ℝ ∞ β z :=
    ((hfz z hz).smul contDiffAt_const).add contDiffAt_const
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_opens (β := β) (fun z hz => ⟨hβz z hz, by
    -- the form of the first coordinate is closed
    have h1 (u : Fin 2 → Fin 3 → ℂ) (w : Fin 3 → ℂ) :
        fderiv ℝ (fun y => β y u) z w = fderiv ℝ f (z 0) (w 0) * planeForm 0 u := by
      have h2 : HasFDerivAt (fun y : Fin 3 → ℂ => f (y 0))
          ((fderiv ℝ f (z 0)).comp (.proj 0)) z :=
        HasFDerivAt.comp (g := f) z ((hf _ (hU z hz)).differentiableAt (by simp)).hasFDerivAt
          (hasFDerivAt_apply (0 : Fin 3) z)
      have h3 := (h2.mul_const (planeForm 0 u)).add_const (c' * (planeForm 1 u + planeForm 2 u))
      refine (congrArg (fun L : (Fin 3 → ℂ) →L[ℝ] ℝ => L w) h3.fderiv).trans ?_
      simp [mul_comm]
    have h4 (a : ℂ) : fderiv ℝ f (z 0) a =
        a.re * fderiv ℝ f (z 0) 1 + a.im * fderiv ℝ f (z 0) Complex.I := by
      have h : a = a.re • (1 : ℂ) + a.im • Complex.I := by simp
      conv_lhs => rw [h]
      simp only [map_add, map_smul, smul_eq_mul]
    ext v
    rw [extDeriv_apply ((hβz z hz).differentiableAt (by simp))]
    simp only [h1, h4 (v _ 0), planeForm_apply, Fin.sum_univ_succ]
    simp [Fin.removeNth, Fin.succAbove, Complex.mul_im]
    ring⟩) fun z hz v hv => by
    have h0 (a : ℂ) : (conj a * (Complex.I * a)).im = ‖a‖ ^ 2 := by
      rw [mul_left_comm, Complex.conj_mul', Complex.I_mul_im]
      exact_mod_cast Complex.ofReal_re _
    have h1 (j : Fin 3) := (hβ z v _).symm.trans (hv (Pi.single j (Complex.I * v j)))
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    simp [h0, hc.ne', hc'.ne', hU z hz] at h2 h3 h4
    ext j
    fin_cases j
    exacts [h2, h3, h4]
  exact ⟨σ, hc, hc', fun z v w => (hσ z v w).trans (hβ z v w)⟩

end BareCurves
