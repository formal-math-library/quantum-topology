/-
The mirror image of a link in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SphereRotation

/-!
# Mirror images in the 3-sphere

The mirror image of a link in the 3-sphere is its image under a reflection of the sphere.  The
3-sphere is the unit sphere of `ℝ⁴` and the reflection used here is that of the coordinate `x₂`;
it fixes the pole `(0, 0, 0, 1)` and on `ℝ³ = S³ ∖ {pole}` it is the reflection
`(x, y, z) ↦ (x, y, -z)` of `Knot.Link.mirror`, so that the two mirror images agree under
`Knot.Link.toSphere`.

## Main definitions

* `Knot.sphereMirrorMap`: the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of `ℝ⁴`.
* `Knot.Link.sphereMirror`: the mirror image of a link in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- The reflection of `ℝ⁴` in the hyperplane `x₂ = 0`:
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)`, a linear isometry. -/
def sphereMirrorMap : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The reflection of `ℝ⁴` changes the sign of the coordinate `x₂`. -/
theorem sphereMirrorMap_apply (x : EuclideanSpace ℝ (Fin 4)) :
    sphereMirrorMap x = !₂[x 0, x 1, -x 2, x 3] := by
  ext i
  fin_cases i <;> simp [sphereMirrorMap]

namespace Link

variable {n : ℕ}

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The mirror image of a link in the 3-sphere: each component is composed with the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the unit sphere of `ℝ⁴`.  Labels and parametrizations
of the components are kept.

See more: standard textbooks
Convention: the 3-sphere is the unit sphere of `ℝ⁴` and the reflection is the one in the hyperplane `x₂ = 0`; it fixes the pole `(0, 0, 0, 1)` and restricts on `ℝ³` to the reflection `(x, y, z) ↦ (x, y, -z)` of `Knot.Link.mirror`; the reflection of another coordinate gives an isotopic link. -/
def sphereMirror (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  L.rotate sphereMirrorMap

end Link

end Knot
