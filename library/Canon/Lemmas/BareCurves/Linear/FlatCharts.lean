/-
The linearised equation of a holomorphic curve in holomorphic charts.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LinearisedEquation

/-!
# Holomorphic charts

## Main result

* `BareCurves.mfderiv_linearisedEquation_of_chart`: in a holomorphic chart the linearised equation
  is the Cauchy-Riemann equation for the coordinates of the field.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}

/-- In a holomorphic chart **the linearised equation** is the Cauchy-Riemann equation for the
coordinates of the field. -/
theorem mfderiv_linearisedEquation_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hJ : IsAlmostComplexStructure J)
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    {w : S → E} (hw : IsSmoothAlong u w) {p : S} {φ : X → F}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ (u p))
    (hφJ : ∀ᶠ x in 𝓝 (u p), ∀ v, (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x (J x v)) =
      Complex.I • (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x v))
    (a : EuclideanSpace ℝ (Fin 2)) :
    let f : S → F := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (u q) (w q)
    (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (u p) (linearisedEquation J u w p a)) =
      (show F from mfderiv (𝓡∂ 2) 𝓘(ℝ, F) f p a) +
        Complex.I • (show F from mfderiv (𝓡∂ 2) 𝓘(ℝ, F) f p (turn a)) :=
  FurtherProofs.OoguriVafa.mvfderiv_linearisedEquation
    (T := Complex.I • ContinuousLinearMap.id ℝ F) hJ hφ hφJ (hh p) hw a

end BareCurves
