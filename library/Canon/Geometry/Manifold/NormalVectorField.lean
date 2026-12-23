import Canon.Geometry.Manifold.QuotientNormalBundle
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Normal vector fields on a submanifold

For a submanifold `V` of a smooth manifold `M`, with inclusion `i : V → M`, a normal vector
field on `V` is a smooth section of the normal bundle `ν(V ↪ M) = i*(TM)/TV`. The total space
of the quotient bundle carries the smooth structure for which a map to it is smooth exactly
when it is, near each point, the class of a smooth vector field along `i`.

## Main definitions

* `Manifold.SmoothNormalVectorField I J i`: the normal vector fields on `V` in `M`.
-/

namespace Manifold

open Bundle Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- A normal vector field on a submanifold `V` of a smooth manifold `M`, with inclusion
`i : V → M`: a section of the normal bundle `ν(V ↪ M) = i*(TM)/TV`, that is, a smooth map `s`
from `V` to the total space of the normal bundle whose value `s x` lies in the fibre over `x`.
Smoothness is that of the quotient bundle: each point of `V` has a neighbourhood on which `s`
is the class of a vector field along `i` that is smooth as a map to the tangent bundle of `M`.

Convention: `V` may be any manifold with a map `i` to `M`, as for `Manifold.quotientNormalBundle`; in the standard definition `i` is the inclusion of a submanifold, and there the local smooth lifts are the smooth maps to the normal bundle with its smooth structure of a quotient bundle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.210.
See more: Robbin–Salamon, Introduction to Differential Topology, §4.3 -/
structure SmoothNormalVectorField [IsManifold J 1 M] (i : V → M) where
  /-- The value of the field at a point of `V`, a point of the total space of the normal
  bundle. -/
  toFun : V → quotientNormalBundle.Space J i (quotientNormalBundle I J i).1
  /-- The field is a smooth section: near each point it is the class of a smooth vector field
  along `i`, so that its value at `x` lies in the fibre over `x`. -/
  smooth' : ∀ x₀ : V, ∃ U ∈ 𝓝 x₀, ∃ w : ∀ x : V, TangentSpace J (i x),
    ContMDiffOn I J.tangent ∞ (fun x => (⟨i x, w x⟩ : TangentBundle J M)) U ∧
      ∀ x ∈ U, toFun x = quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x (w x)

end Manifold
