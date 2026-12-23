import Canon.AlgebraicTopology.InstantonFloer.Singular.Moduli
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.DotProduct

open scoped ContDiff ComplexOrder

open InstantonFloer

namespace InstantonFloerModuliSanity

noncomputable section

theorem cp2Connection_leibniz_of_section (f : (Fin 3 → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (s : {s : (Fin 3 → ℂ) → ℝ × (Fin 3 → ℂ) // ContDiffOn ℝ ∞ s {v | v ≠ 0}})
    (hs : ∀ w, (s.1 w).2 ∈ ℂ ∙ w) (v X : Fin 3 → ℂ) (hv : v ≠ 0) :
    cp2Connection ⟨f • s.1, hf.contDiffOn.smul s.2⟩ v X =
      fderiv ℝ f v X • s.1 v + f v • cp2Connection s v X := by
  have hU : {w : Fin 3 → ℂ | w ≠ 0} ∈ nhds v := isOpen_ne.mem_nhds hv
  have hsd : DifferentiableAt ℝ s.1 v :=
    (s.2.differentiableOn (by simp)).differentiableAt hU
  have hfd : DifferentiableAt ℝ f v := hf.differentiable (by simp) v
  have h1 : DifferentiableAt ℝ (fun w => (s.1 w).1) v := hsd.fst
  have h2 : DifferentiableAt ℝ (fun w => (s.1 w).2) v := hsd.snd
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hs v)
  have hvv : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have e1 : (fun w => ((f • s.1) w).1) = f * fun w => (s.1 w).1 := by
    funext w; simp [smul_eq_mul]
  have e2 : (fun w => ((f • s.1) w).2) = f • fun w => (s.1 w).2 := by
    funext w; simp
  simp only [cp2Connection]
  rw [e1, e2, fderiv_mul hfd h1, fderiv_smul hfd h2]
  refine Prod.ext ?_ ?_
  · simp [smul_eq_mul]
    ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Prod.smul_snd,
      Prod.snd_add]
    rw [← hc]
    simp only [dotProduct_add, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, smul_smul,
      ← add_smul]
    congr 1
    field_simp
    ring

theorem cp2Connection_not_leibniz_off_sections :
    ∃ (f : (Fin 3 → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f)
      (s : {s : (Fin 3 → ℂ) → ℝ × (Fin 3 → ℂ) // ContDiffOn ℝ ∞ s {v | v ≠ 0}})
      (v X : Fin 3 → ℂ), v ≠ 0 ∧ ¬ (∀ w, (s.1 w).2 ∈ ℂ ∙ w) ∧
      cp2Connection ⟨f • s.1, hf.contDiffOn.smul s.2⟩ v X ≠
        fderiv ℝ f v X • s.1 v + f v • cp2Connection s v X := by
  refine ⟨⇑(Complex.reCLM.comp (ContinuousLinearMap.proj 0 : (Fin 3 → ℂ) →L[ℝ] ℂ)),
    ContinuousLinearMap.contDiff _, ⟨fun _ => ((0 : ℝ), ![0, 1, 0]), contDiffOn_const⟩,
    ![1, 0, 0], ![1, 0, 0], ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ![1, 0, 0])
    have := congrFun ha 1
    simp at this
  · intro h
    have := congrArg (fun p => p.2 1) h
    simp [cp2Connection, ContinuousLinearMap.fderiv] at this

end

end InstantonFloerModuliSanity
