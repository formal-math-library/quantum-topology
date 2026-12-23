/-
The Kuperberg invariant of a closed oriented 3-manifold, computed from a Heegaard diagram.
-/
import Canon.Kuperberg.Invariant

/-!
# The Kuperberg invariant of a closed oriented 3-manifold

Let `A` be a finite-dimensional involutive Hopf algebra over a field `k` whose dimension is not
zero in `k`. Kuperberg's rule turns a Heegaard diagram of a closed oriented 3-manifold `M` into
a scalar: an integral of `A` goes on every lower circle, an integral on `A` on every upper
circle, the antipode on the crossings of sign `-1`, and all is contracted. The scalar is the
Kuperberg invariant `Ku(M, A)`.

* `Heegaard.IsKuperbergInvariant k A o z`: the scalar `z` is a Kuperberg invariant of the
  manifold with the orientation `o` for the Hopf algebra `A`: some Heegaard diagram of the
  manifold gives `z`. It is the relation `Kuperberg.IsValue`.
-/

open scoped Manifold ContDiff

namespace Heegaard

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The scalar `z` is a **Kuperberg invariant** `Ku(M, A)` of the closed oriented 3-manifold
`M`, with the orientation `o`, for the finite-dimensional Hopf algebra `A` over the field `k`.
This means that `A` is involutive, that its dimension is not zero in `k`, that `M` is a closed
manifold of dimension three, and that Kuperberg's rule computes `z` from some Heegaard diagram
of `M`.

The rule takes an integral `Λ` in `A` and an integral `μ` on `A` with `μ Λ = 1`. The lower and
the upper circles of the diagram are oriented and each has a base point. A lower circle with
`n` crossings gets the iterated coproduct of `Λ` in the `n`-th tensor power of `A`, one tensor
factor for each crossing, in the order in which the circle meets its crossings from the base
point. The antipode is applied to the factor at every crossing of sign `-1`. On each upper
circle the factors at its crossings are multiplied in the order in which the circle meets them
from its base point, and `μ` is applied to the product. The scalar is the product of these
numbers over the upper circles, summed over the terms of the coproducts.

That the scalar does not depend on the diagram, on the orientations of the circles or on the
base points is Kuperberg's theorem. The definition does not assert it: it says that some
Heegaard diagram of `M` gives `z`. The field need not be algebraically closed. If `A` is not
involutive or its dimension is zero in `k`, or if `M` is not a closed manifold of dimension
three, no scalar is an invariant.

See more: standard textbooks
Convention: the invariant is given as the relation `Kuperberg.IsValue`, `z` is the scalar of some Heegaard diagram of `M`, computed with integrals normalised by `μ Λ = 1`, so that the 3-sphere has the invariant 1; that all diagrams of `M` give one scalar is the invariance theorem and is not part of the definition; the field is any field. -/
def IsKuperbergInvariant [FiniteDimensional k A] (o : Manifold.Orientation I M) (z : k) :
    Prop :=
  Kuperberg.IsValue k A o z

end Heegaard
