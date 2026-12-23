/-
First lemmas: neighbourhoods of a cross.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Neighbourhoods of a cross: first lemmas
-/

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

variable [RiemannSurface S]

/-- The derivative of a function along a closed curve is its differential at the velocity. -/
theorem mfderiv_apply_velocity {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {K : S → ℂ} {θ : ℝ}
    (hK : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) K (c (Circle.exp θ))) {d : ℂ}
    (hd : HasDerivAt (fun φ : ℝ => K (c (Circle.exp φ))) d θ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) K (c (Circle.exp θ)) : ℂ →L[ℝ] ℂ)
      (velocity c (Circle.exp θ)) = d := by
  have h1 := (hasFDerivAt_comp_chartAt_symm hK).comp_hasDerivAt θ (hasDerivAt_velocity hc θ)
  refine h1.unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ (c (Circle.exp θ))))] with φ hφ
  simp only [comp_apply, (chartAt ℂ (c (Circle.exp θ))).left_inv hφ]

end FloerAnalysis.Stab
