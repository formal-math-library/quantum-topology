/-
The peripheral structure of a manifold with boundary.
-/
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Peripheral structure

Let `A` be a subset of a space `X` and let `x` be a base point of `X`.  A component of `A`, read
at one of its points `a`, gives the image of `π₁(A, a)` in `π₁(X, a)`; a path from `a` to `x`
carries this image to a subgroup of `π₁(X, x)`.  Another path, or another point of the same path
component of `A`, changes the subgroup by a conjugation, so every component of `A` determines a
conjugacy class of subgroups of `π₁(X, x)`.

The peripheral structure of a manifold with boundary is the set of the classes determined in
this way by the components of its boundary.  The boundary is the intrinsic one,
`TopManifold.boundary n X`, the set of the points of `X` that a chart sends to the bounding
hyperplane of the `n`-dimensional half-space.

## Main definitions

* `FundamentalGroup.peripheralSubgroupB A a γ`: the image of `π₁(A, a)` in `π₁(X, x)` along a path
  `γ` from `a` to `x`.
* `FundamentalGroup.peripheralClassesB A x`: the set of conjugacy classes of subgroups of
  `π₁(X, x)` determined by the components of a subset `A`.
* `FundamentalGroup.peripheralStructureB n X x`: the peripheral structure of `X` as an
  `n`-dimensional manifold with boundary.
-/

namespace FundamentalGroup

/-- The subgroup of `π₁(X, x)` carried by the subset `A`, read at the point `a` of `A` along the
path `γ` from `a` to `x`: the image of the map `π₁(A, a) → π₁(X, a)` induced by the inclusion,
transported to the base point `x` by the change of base point along `γ`. -/
noncomputable def peripheralSubgroupB {X : Type*} [TopologicalSpace X] (A : Set X) {x : X} (a : A)
    (γ : Path (a : X) x) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map ⟨((↑) : A → X), continuous_subtype_val⟩ a).range.map
    (fundamentalGroupMulEquivOfPath γ).toMonoidHom

/-- The conjugacy classes of subgroups of `π₁(X, x)` determined by the components of the subset
`A`: each class is the set of all conjugates `g K g⁻¹` of a subgroup
`K = peripheralSubgroupB A a γ`, for a point `a` of `A` and a path `γ` from `a` to `x`.  Points of
`A` that cannot be joined to `x` contribute nothing. -/
def peripheralClassesB {X : Type*} [TopologicalSpace X] (A : Set X) (x : X) :
    Set (Set (Subgroup (FundamentalGroup X x))) :=
  {S | ∃ (a : A) (γ : Path (a : X) x),
    S = {K | ∃ g : FundamentalGroup X x,
      K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom}}

/-- The *peripheral structure* of the space `X`, regarded as an `n`-dimensional manifold with
boundary, at the base point `x`: the set of conjugacy classes of subgroups of `π₁(X, x)`
determined by the components of the boundary `TopManifold.boundary n X`.

Every boundary point `a` that can be joined to `x` by a path `γ` gives one class, the set of all
conjugates of the image of the fundamental group of the boundary at `a`, read along `γ`.  The
class depends neither on `γ` nor on the choice of `a` in its path component of the boundary, and
a manifold without boundary has the empty peripheral structure.

See more: afw-3-manifold-groups p.22
Convention: the group `π₁(X, x)` is carried by the type, so the structure is the set of classes alone; it is defined for every space `X` and every dimension `n`, the source's case being a 3-manifold with incompressible boundary, where `n = 3`. -/
def peripheralStructureB (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X] (x : X) :
    Set (Set (Subgroup (FundamentalGroup X x))) :=
  peripheralClassesB (TopManifold.boundary n X) x

end FundamentalGroup
