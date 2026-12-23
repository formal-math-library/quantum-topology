/-
Curvature of Lie-algebra-valued one-forms on a 3-manifold, and the flat fields of Chern–Simons
theory.
-/
import Canon.Geometry.Manifold.ChernSimons.Functional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Flat Chern–Simons fields, in components

Fix a basis `e` of a Lie algebra. A one-form on a 3-manifold with values in that algebra is then
a family of real one-forms, one for each basis vector, and this is how fields are represented.
The curvature `dA + ½ [A ∧ A]` takes the value `dA (v, w) + [A v, A w]` on a pair `v`, `w`; the
bracket is computed from the brackets of the basis vectors.

## Main definitions

* `ChernSimons.fieldCurvature`: the curvature of a field, component by component.
* `ChernSimons.IsFlatField`: the condition that a field be smooth with zero curvature.
-/

open scoped Manifold ContDiff Real

namespace ChernSimons

variable {ι : Type*} [Fintype ι] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Component `m`, in the basis `e`, of the curvature of `A` evaluated at `x` on the tangent
vectors `v` and `w`. It is the sum of `dA^m (v, w)` and the `m`-th coordinate of the bracket
`[A v, A w] = ∑ A^i(v) A^j(w) [e_i, e_j]`. -/
noncomputable def fieldCurvature
    (e : Module.Basis ι ℝ 𝔤) (A : (p : M) → TangentSpace (𝓡 3) p →L[ℝ] (ι → ℝ))
    (x : M) (v w : TangentSpace (𝓡 3) x) (m : ι) : ℝ :=
  dForm A x v w m +
    ∑ i, ∑ j, A x v i * A x w j * e.repr ⁅e i, e j⁆ m

/-- The field `A` is flat: it defines a smooth map on the total space of the tangent bundle, and
at each point its curvature is zero on any two tangent vectors. -/
def IsFlatField
    (e : Module.Basis ι ℝ 𝔤) (A : (p : M) → TangentSpace (𝓡 3) p →L[ℝ] (ι → ℝ)) : Prop :=
  ContMDiff (𝓡 3).tangent 𝓘(ℝ, ι → ℝ) ∞
      (fun ξ : TangentBundle (𝓡 3) M ↦ A ξ.proj ξ.snd) ∧
    ∀ (x : M) (v w : TangentSpace (𝓡 3) x), fieldCurvature e A x v w = 0

end ChernSimons
