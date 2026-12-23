import Canon.Lemmas.FloerAnalysis.CLS.Basic.Basic

/-!
# Points beside a curve in an open part of a surface

* `FloerAnalysis.eventually_coe_sidePoint`: the points beside a curve are the same in an open part
  of the surface.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- The points beside a curve are the same in an open part of the surface. -/
theorem eventually_coe_sidePoint (U : TopologicalSpace.Opens S) (c : Circle → U) (θ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ((sidePoint c θ ε : U) : S) = sidePoint (fun z => (c z : S)) θ ε := by
  set p : U := c (Circle.exp θ)
  have hlim : Tendsto (fun ε : ℝ => chartAt ℂ (p : S) p +
      (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ))) (𝓝 0) (𝓝 (chartAt ℂ (p : S) p)) :=
    (by fun_prop : Continuous fun ε : ℝ => chartAt ℂ (p : S) p +
      (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ))).tendsto' 0 _ (by simp)
  filter_upwards [hlim.eventually
    (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq U (x := p))] with ε hε
  exact hε.symm

end FloerAnalysis
