/-
The derivative of a local diffeomorphism as a map of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame

/-!
# The derivative of a local diffeomorphism

Framed tori are carried by a local diffeomorphism through its derivative, read as a map of `ℂ^m`.

## Main definitions

* `FarFloer.Signs.pushDeriv`: the derivative at a point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {m : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]

/-- The derivative of the map at a point, as a map of `ℂ^m`. -/
def pushDeriv (Θ : OpenPartialHomeomorph X Y) (z : X) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) Θ z

end FarFloer.Signs

end
