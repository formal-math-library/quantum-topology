/-
Smooth functions on decorated Teichmüller space in the lengths of one ideal triangulation.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaSmooth

/-!
# Smooth functions in the lengths of one triangulation

A function on decorated Teichmüller space is called smooth when it is smooth in the lambda lengths
of every ideal triangulation.  The signed lengths of the edges of one triangulation are a global
chart, and it is enough to be smooth in that chart.

## Main results

* `Checks.SmoothFunctions.isSmooth_signedLength`: signed lengths are smooth functions.
* `Checks.SmoothFunctions.exists_lengthChart`: the lengths of one triangulation are a global
  chart, and the smooth functions are those that are smooth in it.
-/

open scoped ContDiff
open Teichmuller Teichmuller.DecoratedSpace

namespace Checks.SmoothFunctions

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}

/-- The signed length of an arc between punctures is a smooth function on decorated Teichmüller
space. -/
theorem isSmooth_signedLength (hS : Surface.IsPuncturedSurface j g n) (A : Set S) :
    IsSmooth fun x : DecoratedSpace j => (signedLength x A : ℂ) := by
  intro F E _ T
  obtain ⟨G, hG, eG⟩ := isSmooth_exp_signedLength hS A F E T
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  have hne : ∀ y ∈ {y : E → ℝ | ∀ k, 0 < y k}, Complex.reCLM (G y) ≠ 0 := fun y hy => by
    have hx : y = fun k =>
        Real.exp (signedLength (Ψ.symm fun i => ⟨y i, hy i⟩) (T.edgeSet k) / 2) :=
      funext fun k => by simpa using hΨ (Ψ.symm fun i => ⟨y i, hy i⟩) k
    rw [hx, ← eG, Complex.reCLM_apply, Complex.ofReal_re]
    exact (Real.exp_pos _).ne'
  refine ⟨fun y => ((2 * Real.log (Complex.reCLM (G y)) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul ((Complex.reCLM.contDiff.comp_contDiffOn hG).log hne)), fun x => ?_⟩
  simp only [← eG x, Complex.reCLM_apply, Complex.ofReal_re, Real.log_exp]
  push_cast
  ring

/-- The signed lengths of the edges of one ideal triangulation are a global chart of decorated
Teichmüller space, and a function is smooth exactly when it is smooth in this chart. -/
theorem exists_lengthChart (hS : Surface.IsPuncturedSurface j g n) {F E : Type} [Fintype E]
    (T : Surface.IdealTriangulation S F E) :
    ∃ Φ : DecoratedSpace j ≃ₜ (E → ℝ), (∀ x e, Φ x e = signedLength x (T.edgeSet e)) ∧
      ∀ f : DecoratedSpace j → ℂ, IsSmooth f ↔ ContDiff ℝ ∞ (f ∘ Φ.symm) := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  let Φ : DecoratedSpace j ≃ₜ (E → ℝ) := Ψ.trans (Homeomorph.piCongrRight fun _ =>
    Real.expOrderIso.toHomeomorph.symm.trans (Homeomorph.mulLeft₀ 2 two_ne_zero))
  have hΦ : ∀ x e, Φ x e = signedLength x (T.edgeSet e) := fun x e => by
    have h : Ψ x e = Real.expOrderIso (signedLength x (T.edgeSet e) / 2) :=
      Subtype.ext (by rw [hΨ, Real.coe_expOrderIso_apply])
    change 2 * Real.expOrderIso.symm (Ψ x e) = _
    rw [h, OrderIso.symm_apply_apply]
    ring
  refine ⟨Φ, hΦ, fun f => ⟨fun hf => ?_, fun hf F' E' _ T' => ?_⟩⟩
  · obtain ⟨G, hG, eG⟩ := hf F E T
    have e : f ∘ Φ.symm = fun u => G fun e => Real.exp (u e / 2) := funext fun u => by
      simp only [Function.comp_apply, eG, ← hΦ, Homeomorph.apply_symm_apply]
    rw [e]
    exact hG.comp_contDiff (contDiff_pi.2 fun e =>
      ((contDiff_apply ℝ ℝ e).div_const 2).exp) fun u e => Real.exp_pos _
  · choose G hG eG using fun e => isSmooth_signedLength hS (T.edgeSet e) F' E' T'
    refine ⟨fun y => (f ∘ Φ.symm) fun e => Complex.reCLM (G e y), hf.comp_contDiffOn
      (contDiffOn_pi.2 fun e => Complex.reCLM.contDiff.comp_contDiffOn (hG e)), fun x => ?_⟩
    simp only [← eG, Complex.reCLM_apply, Complex.ofReal_re, ← hΦ, Function.comp_apply]
    exact congrArg f (Φ.symm_apply_apply x).symm

end Checks.SmoothFunctions
