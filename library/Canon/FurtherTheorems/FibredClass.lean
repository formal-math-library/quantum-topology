/-
Real first cohomology classes of a 3-manifold represented by non-degenerate closed one-forms.
-/
import Canon.Manifold.DifferentialForm
import Canon.Manifold.PointsInward
import Canon.Manifold3.RealCoefficients
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Real fibred classes

A smooth bundle `f : N → S¹` pulls the angular form of the circle back to a closed one-form
without zeros.  A class of `H¹(N; ℝ)` that need not be integral is called fibred when it is
represented by such a form.

## Main definitions

* `FurtherTheorems.FibredClass.Represents η v`: the closed one-form `η` has the class `v`.
* `FurtherTheorems.FibredClass.IsFibred v`: a non-degenerate closed one-form has the class `v`.
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- The one-form `η` **represents** the class `v ∈ H¹(N; ℝ) = Hom(π₁(N, x₀), ℝ)`: it is smooth and
closed, and its integral along every smooth loop at the base point is the value of `v` on the class
of the loop. -/
def Represents (η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (v : RealFirstCohomology N x₀) : Prop :=
  Manifold.IsSmoothForm (𝓡∂ 3) η ∧ Manifold.extDeriv (𝓡∂ 3) η = 0 ∧
    ∀ (c : ℝ → N) (γ : Path x₀ x₀), ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ c → (∀ t : unitInterval, γ t = c t) →
      ∫ t in (0 : ℝ)..1, η (c t) ![mfderiv 𝓘(ℝ) (𝓡∂ 3) c t (1 : ℝ)] =
        v (.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- The one-form `η` is **non-degenerate**: it vanishes at no point of `N`, and its restriction to
the boundary of `N` vanishes at no point of the boundary. -/
def IsNondegenerate (η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  (∀ x, η x ≠ 0) ∧
    ∀ x ∈ (𝓡∂ 3).boundary N, ∃ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 3) x, η x ![w] ≠ 0

/-- The class `v ∈ H¹(N; ℝ)` of a smooth 3-manifold `N` is **fibred**: it is represented by a
non-degenerate closed one-form.

See more: afw-3-manifold-groups p.90
Convention: on a manifold with boundary a non-degenerate form has no zeros and its restriction to the boundary has none, as for the form of a bundle over the circle; otherwise the form `dx` on a ball would make the trivial class fibred. The manifold need not be compact, connected or orientable. -/
def IsFibred (v : RealFirstCohomology N x₀) : Prop :=
  ∃ η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ, Represents η v ∧ IsNondegenerate η

end FurtherTheorems.FibredClass
