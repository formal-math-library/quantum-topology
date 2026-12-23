/-
The Stiefel–Whitney classes of a smooth manifold: those of its tangent bundle.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.AlgebraicTopology.StiefelWhitneyClass
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The Stiefel–Whitney classes of a manifold

The tangent bundle `τ(M)` of a smooth manifold `M` is a real vector bundle over `M`, of rank the
dimension of `M`.  The Stiefel–Whitney classes of `M` are those of `τ(M)`, and the total
Stiefel–Whitney class of `M` is their sum in the cohomology ring of `M` with coefficients `ℤ/2`.

The classes of a vector bundle are given by a relation, `Bundle.IsTotalStiefelWhitneyClass`,
since the theorem of Thom is not proved in this library; so are the classes of a manifold.

## Main definitions

* `Manifold.IsStiefelWhitneyClasses`: a family of classes of `H^i(M; ℤ/2)` and an element of
  the ring `H^*(M; ℤ/2)` are the Stiefel–Whitney classes `w_i(M)` and the total Stiefel–Whitney
  class `w(M)` of the manifold `M`.
-/

universe u w

open AlgebraicTopology

open scoped Manifold ContDiff DirectSum

namespace Manifold

/-- The family `w` of classes and the element `t` of the cohomology ring are the
**Stiefel–Whitney classes** and the **total Stiefel–Whitney class** of a smooth manifold `M`.

* For the integers `i ≥ 0`, the class `w i` is `w_i(M)`: the class `w_i(τ(M))` in `H^i(M; ℤ/2)`,
  the `i`-th Stiefel–Whitney class of the tangent bundle `τ(M)` of `M`, a real vector bundle
  over `M` whose rank is the dimension of `M`.  In other words, the formal series of the
  classes `w i` is the total Stiefel–Whitney class of `τ(M)`.
* The element `t` is `w(M)`: the total Stiefel–Whitney class `w(τ(M))` of the tangent bundle, as
  the finite sum of all the classes `w_i(τ(M))` in the cohomology ring `H^*(M; ℤ/2)` of `M` with
  coefficients `ℤ/2`.  The sum runs over the degrees `i` from `0` to the dimension of `M`; the
  classes of higher degree are zero.

At most one family and one element have this property.  The manifold is a smooth manifold of
Mathlib, modelled through `I` on a real vector space `E` of finite dimension; it may have a
boundary or corners and need not be compact.

See more: standard textbooks
Convention: a relation, as for `τ(M)` (entries p.2817: Thom's theorem is not proved here); `M` is a Mathlib smooth manifold modelled on a finite-dimensional `E` (boundary allowed, compactness not needed); `τ(M)` has rank `dim E`; `w(M)` is in the ring of p.1283, a sum over `i ≤ dim E`. -/
def IsStiefelWhitneyClasses {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) M) : Prop :=
  Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ E) E (TangentSpace I : M → Type u) w ∧
    t = (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) i (w i))

end Manifold
