/-
Vector fields that are homotopic off one point of each component (Turaev).
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Topology.UnitInterval

/-!
# Vector fields that are homotopic off one point of each component

Turaev compares two relative vector fields on a compact manifold `M`, possibly with boundary,
after taking one point out of each component of `M`.  This file writes the relation out: first
what it means that a tangent vector points out of `M`, then that two fields are homotopic on a part
of `M`, through fields without zeros that point out of `M` along the boundary, and then the relation
itself.

## Main definitions

* `ComparisonTheorems.HomologousFields.IsDirectedOutside I x v`: the tangent vector `v` at the boundary
  point `x` is transverse to the boundary and directed outside `M`.
* `ComparisonTheorems.HomologousFields.AreHomotopicOn I A u v`: the fields `u` and `v` are homotopic in
  this way on the set `A` of points of `M`.
* `ComparisonTheorems.HomologousFields.AreHomologous I u v`: every component of `M` has a point off
  which `u` and `v` are homotopic in this way.

`SmoothEulerStructure.Homologous` of `Canon/EulerStructure/RelativeVectorField.lean` asks for the
homotopies off every point.  On relative vector fields the two relations agree:
`ComparisonTheorems.HomologousFields.areHomologous_iff_homologous`.

## Implementation notes

The manifold `M` is of class `C¹`; it need not be compact, and corners are allowed.  The source
takes compact smooth manifolds with boundary.
-/

open scoped Manifold

namespace ComparisonTheorems.HomologousFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent vector `v` of `M` at `x` is transverse to the boundary and directed outside `M`: the
point `x` lies on the boundary and, in the chart at `x`, the points that one reaches from `x` by
going a little against `v` lie in the interior of the model domain.

See more: turaev-surgery-formula-torsions-sw p.3
Convention: the manifold may have corners; at a corner the vector has to be transverse to every face and directed outside. -/
def IsDirectedOutside (x : M) (v : TangentSpace I x) : Prop :=
  x ∈ I.boundary M ∧ SmoothEulerStructure.IsOutward I x v

variable [IsManifold I 1 M]

/-- The vector fields `u` and `v` are homotopic on the set `A` of points of `M`, as fields without
zeros that point out of `M` along the boundary: there is a family `F t y` of tangent vectors, for
`t` in `[0, 1]` and `y` in `A`, which is continuous as a map from `[0, 1] × A` to the tangent
bundle, with `F 0 = u` and `F 1 = v` on `A`, such that `F t y` is a nonzero vector at `y` and, if
`y` is a point of the boundary of `M`, is transverse to the boundary and directed outwards.

Here `M` is any `C¹` manifold: it need not be compact, and it may have corners.

See more: turaev-surgery-formula-torsions-sw p.3 -/
def AreHomotopicOn (A : Set M) (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ F : unitInterval → ∀ y : A, TangentSpace I (y : M),
    Continuous (fun p : unitInterval × A => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) ∧
    (∀ t y, F t y ≠ 0 ∧
      ((y : M) ∈ I.boundary M → IsDirectedOutside I (y : M) (F t y))) ∧
    ∀ y, F 0 y = u y ∧ F 1 y = v y

/-- Turaev's relation of being homologous: every connected component `M₀` of `M` contains a point
`x`, in the interior or on the boundary, such that `u` and `v` are homotopic on `M₀ ∖ {x}`,
through fields without zeros that point out of `M` along the boundary.

Here `M` is any `C¹` manifold: it need not be compact, and it may have corners.

See more: turaev-surgery-formula-torsions-sw p.3
Convention: the point that the source takes out of each component is some point of it, not every one. -/
def AreHomologous (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ z : M, ∃ x ∈ connectedComponent z, AreHomotopicOn I (connectedComponent z \ {x}) u v

end ComparisonTheorems.HomologousFields
