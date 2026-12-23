/-
Curves and jumps in the punctured surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling

/-!
# Curves and jumps in the punctured surface

A closed curve that misses a point `o` is a closed curve of the surface without `o`, with the
same velocities, and a function jumps across it there as it does on the whole surface.

## Main results

* `FloerAnalysis.avoid`: the curve in the punctured surface.
* `FloerAnalysis.eventually_coe_sidePoint`: the points beside a curve in an open part.
* `FloerAnalysis.hasJump_coe_iff`, `FloerAnalysis.hasJump_avoid_iff`: the jumps agree.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {o : S}

/-- A closed curve that misses `o`, as a curve of the punctured surface. -/
def avoid (o : S) (c : Circle → S) (h : ∀ z, c z ≠ o) : Circle → puncture o :=
  fun z => ⟨c z, h z⟩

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

omit [RiemannSurface S] in
/-- A function jumps across a curve in an open part of the surface as on the whole surface. -/
theorem hasJump_coe_iff (U : TopologicalSpace.Opens S) (c : Circle → U) (f : S → ℤ) (θ : ℝ)
    (n : ℤ) : HasJump (fun q : U => f q) c θ n ↔ HasJump f (fun z => (c z : S)) θ n := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((sidePoint c θ ε : U) : S) = sidePoint (fun z => (c z : S)) θ ε :=
    (eventually_coe_sidePoint U c θ).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((sidePoint c θ (-ε) : U) : S) = sidePoint (fun z => (c z : S)) θ (-ε) :=
    ((continuous_neg.tendsto' 0 0 neg_zero).eventually
      (eventually_coe_sidePoint U c θ)).filter_mono nhdsWithin_le_nhds
  refine eventually_congr ?_
  filter_upwards [h1, h2] with ε e1 e2
  rw [e1, e2]

variable {c : Circle → S} (h : ∀ z, c z ≠ o)

/-- A continuously differentiable curve stays so in the punctured surface. -/
theorem contMDiff_avoid (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => avoid o c h (Circle.exp θ) :=
  fun x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := puncture o)
    (fun θ : ℝ => avoid o c h (Circle.exp θ)) univ x).1 (hc x)

/-- A function jumps across a curve in the punctured surface as on the whole surface. -/
theorem hasJump_avoid_iff (f : S → ℤ) (θ : ℝ) (n : ℤ) :
    HasJump (fun q : puncture o => f q) (avoid o c h) θ n ↔ HasJump f c θ n :=
  hasJump_coe_iff (puncture o) (avoid o c h) f θ n

end FloerAnalysis
