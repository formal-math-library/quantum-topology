/-
The fields of a frame of the tangent bundle are relative vector fields.
-/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Canon.EulerStructure.RelativeVectorField

/-!
# The fields of a frame as relative vector fields

On a manifold without boundary a relative vector field is a continuous vector field without
zeros.  The fields of a frame of the tangent bundle are of this kind
(`SmoothEulerStructure.isRelativeVectorField_frame`), so each of them has a smooth Euler
structure.
-/

open scoped Manifold ContDiff
open Set

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {ι : Type*}

/-- On a manifold without boundary every field of a frame of the tangent bundle is a relative
vector field: it is continuous and vanishes nowhere, and there is no condition at the
boundary. -/
theorem isRelativeVectorField_frame [BoundarylessManifold I M] {n : WithTop ℕ∞}
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E n e univ) (i : ι) :
    IsRelativeVectorField I (e i) := by
  refine ⟨continuousOn_univ.1 (he.contMDiffOn i).continuousOn,
    fun x => (he.linearIndependent (mem_univ x)).ne_zero i, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

end SmoothEulerStructure
