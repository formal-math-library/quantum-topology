import Canon.Geometry.Manifold.Orientation
import Canon.Geometry.Manifold.Orientation.Sanity

open Manifold Manifold.OrientationSanity
open scoped Manifold

namespace HT.Witnesses.Geometry.Manifold.Orientation

/-- The `x`-axis `t ↦ t e₁` of the plane, cooriented by the `1`-form `dy`: a codimension-`1`
embedding with a nowhere-vanishing smooth normal form killing its tangent line. -/
noncomputable def xAxisDy : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) (axis 0) 1 :=
  axisForm 0 1 (by decide)

/-- The trivial line bundle `ℝ² → ℝ`, `(x, y) ↦ x`, with fibres (the vertical lines) oriented by
the `1`-form `dy`. -/
noncomputable def fstDy :
    VerticalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 1 :=
  projVertical 0 1 (by decide)

end HT.Witnesses.Geometry.Manifold.Orientation

