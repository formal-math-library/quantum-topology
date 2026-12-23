import Canon.RingTheory.GradedCompletion
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Isomorphisms of filtered Lie algebras with completed graded Lie algebras

A graded Lie algebra has a completion by the degree: the formal sums `v₀ + v₁ + v₂ + ⋯` of
homogeneous elements, with the bracket extended to them term by term, filtered by the sums that
begin in degree `m`.

## Main definition

* `FurtherTheory.IsFilteredLieIso F ℳ e`: the bijection `e` is an isomorphism of filtered Lie
  algebras onto the completion of a graded Lie algebra.
-/

namespace FurtherTheory

/-- Let `M` be a Lie algebra with a filtration `F`, and let `L` be a graded Lie algebra with the
parts `ℳ d`.  A linear bijection `e` from `M` onto the completion `∏ ℳ d` of `L` by the degree is an
**isomorphism of filtered Lie algebras** if it respects the brackets and carries the filtration of
`M` onto that of the completion.  The bracket of two formal sums has in degree `d` the sum of the
brackets of their terms of degrees `i` and `j` with `i + j = d`, and the `m`-th step of the
filtration consists of the sums without terms of degree less than `m`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1
Convention: `F` and `ℳ` are any sequences of submodules; if `e` is an isomorphism, then `F` is a complete filtration, with `⁅F i, F j⁆ ≤ F (i + j)`, and the brackets of `ℳ i` and `ℳ j` lie in `ℳ (i + j)`. -/
structure IsFilteredLieIso {k M L : Type*} [CommRing k] [LieRing M] [LieAlgebra k M] [LieRing L]
    [LieAlgebra k L] (F : ℕ → Submodule k M) (ℳ : ℕ → Submodule k L)
    (e : M ≃ₗ[k] GradedCompletion.space ℳ) : Prop where
  map_lie : ∀ x y d, (e ⁅x, y⁆).1 d = ∑ q ∈ Finset.antidiagonal d, ⁅(e x).1 q.1, (e y).1 q.2⁆
  mem_iff : ∀ x m, x ∈ F m ↔ ∀ d < m, (e x).1 d = 0

end FurtherTheory
