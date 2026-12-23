import Canon.Jacobi.TangleSpace

/-!
# The kinds of the components of a skeleton

A skeleton is an oriented compact one-manifold, given by the set of its components and by which
of them are circles; the others are intervals.

## Main definitions

* `Jacobi.skeletonKinds`: the kind of each component, as a site of tangle diagrams. The space of
  the closed diagrams on the skeleton is `Jacobi.TangleSpace k (Jacobi.skeletonKinds closed)`.
-/

namespace Jacobi

/-- The kinds of the components of a skeleton: the component `x` is an oriented circle when
`closed x` holds, and an oriented interval, a component with two boundary points, otherwise. -/
def skeletonKinds {X : Type} (closed : X → Bool) : X → SiteKind :=
  fun x => cond (closed x) SiteKind.circle SiteKind.interval

end Jacobi
