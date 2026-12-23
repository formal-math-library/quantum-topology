/-
Relative vector fields on manifolds and the homology relation between them (Turaev).
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Basic

/-!
# Relative vector fields and homologous vector fields

Let `M` be a `C¹` manifold modelled on `I : ModelWithCorners ℝ E H`; boundary and corners are
allowed.  A vector field on `M` is a function `u : (x : M) → TangentSpace I x`.

## Main definitions

* `SmoothEulerStructure.IsRelativeVectorField I u`: the field `u` is continuous, vanishes nowhere
  and points strictly out of `M` along the boundary.
* `SmoothEulerStructure.Homologous I u v`: for every point `x`, the fields `u` and `v` are
  homotopic, on the component of `x` with `x` removed, through fields without zeros that point
  strictly out of `M` along the boundary.

The classes of relative vector fields for this relation are the smooth Euler structures of
`Canon/EulerStructure/Smooth.lean`.

## Implementation notes

A tangent vector at `x` is, in Mathlib, its coordinate vector in the preferred chart at `x`; this
is how the condition at the boundary is written.  A homotopy is a family `F t` of fields indexed
by a real parameter, constrained only for `t ∈ [0, 1]` and only on the punctured component.
-/

open scoped Manifold Topology
open Set

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent vector at `x` with coordinates `v` in the preferred chart at `x` points strictly
out of the manifold: moving from the image of `x` in the chart against `v`, one stays for a while
in the interior of the model domain `Set.range I`.  At a point of the boundary this says that `v`
is transverse to the boundary and directed towards the outside; at an interior point it holds for
every `v`. -/
def IsOutward (x : M) (v : E) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I x x - t • v ∈ interior (range I)

variable [IsManifold I 1 M]

/-- A relative vector field on the manifold `M`: a continuous tangent vector field `u` without
zeros which, at every point of the boundary of `M`, is transverse to the boundary and directed
towards the outside.  On a manifold without boundary this is a continuous nowhere vanishing
vector field.

See more: turaev-surgery-formula-torsions-sw p.3
Convention: the field is a continuous section of the tangent bundle, no further smoothness is asked; compactness of `M` is not part of the predicate. -/
def IsRelativeVectorField (u : ∀ x : M, TangentSpace I x) : Prop :=
  Continuous (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ (∀ x, u x ≠ 0) ∧
    ∀ x ∈ I.boundary M, IsOutward I x (u x)

/-- Two vector fields `u` and `v` on `M` are homologous: for every point `x` of `M`, writing `M₀`
for the connected component of `x`, the restrictions of `u` and `v` to `M₀ ∖ {x}` are joined by a
homotopy `F t`, `0 ≤ t ≤ 1`, of vector fields on `M₀ ∖ {x}` which have no zeros there and which
are transverse to the boundary and directed towards the outside at the boundary points of
`M₀ ∖ {x}`.  The homotopy is continuous as a map from `[0, 1] × (M₀ ∖ {x})` to the tangent
bundle, with `F 0 = u` and `F 1 = v` on `M₀ ∖ {x}`.

See more: turaev-surgery-formula-torsions-sw p.3
Convention: the homotopy is asked for on the complement of every point `x` of every component, not only of one point in each component. -/
def Homologous (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ x : M, ∃ F : ℝ → ∀ y : M, TangentSpace I y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ (connectedComponent x \ {x})) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x},
      F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y))) ∧
    ∀ y ∈ connectedComponent x \ {x}, F 0 y = u y ∧ F 1 y = v y

end SmoothEulerStructure
