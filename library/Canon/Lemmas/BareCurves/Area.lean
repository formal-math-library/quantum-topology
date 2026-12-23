/-
The area of bare maps, as a number and as a measure on the domain.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Manifold.Integral

/-!
# The area of a bare map

## Main definitions

* `BareCurves.area σ u`: the area of the bare map `u` for the form `σ`.
* `BareCurves.IsAreaMeasure σ u μ`: the area as a measure on the domain.
-/

open Manifold MeasureTheory SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} (u : BareMap L)

instance : MeasurableSpace u.carrier := borel _

instance : BorelSpace u.carrier := ⟨rfl⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] (σ : SymplecticForm 𝓘(ℝ, E) X)

/-- **The area** of the bare map `u` for the symplectic form `σ`: the integral of `u^*σ`. -/
def area : ℝ :=
  integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
    (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun)

/-- The measure `μ` on the domain of the bare map `u` is its **area**: the integrals of continuous
functions are those of their multiples of `u^*σ`. -/
def IsAreaMeasure (μ : Measure u.carrier) : Prop :=
  IsFiniteMeasure μ ∧ ∀ φ : u.carrier → ℝ, Continuous φ → ∫ p, φ p ∂μ =
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      fun p => φ p • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p

variable {u σ} in
/-- The total mass of the area measure is the area. -/
theorem IsAreaMeasure.real_univ {μ : Measure u.carrier} (h : IsAreaMeasure u σ μ) :
    μ.real Set.univ = area u σ := by
  simpa [area] using h.2 (fun _ => 1) continuous_const

end BareCurves
