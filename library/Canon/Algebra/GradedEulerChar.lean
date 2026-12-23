/-
The graded Euler characteristic of a family of modules with two gradings.
-/
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The graded Euler characteristic

A family of modules `H d s`, indexed by an integer degree `d` and by a second grading `s` with
values in an additive monoid `A`, has a graded Euler characteristic: the alternating sum, over
the degrees `d`, of the ranks of the `H d s`, kept apart for the different `s` as the coefficient
of `t ^ s` in the monoid algebra of `A` over the integers.  For `A = ℤ` it is a Laurent
polynomial; for `A` a group of tuples it is a Laurent polynomial in several variables.

## Main definitions

* `Module.gradedEulerChar`: the graded Euler characteristic of a family of modules.
-/

namespace Module

/-- The graded Euler characteristic of a family of modules `H d s` over a ring `k`, with `d` an
integer degree and `s` a grading in an additive monoid `A`: the sum over all pairs `(d, s)` of
`(-1) ^ d * rank (H d s) * t ^ s`, an element of the monoid algebra of `A` over `ℤ`, in which
`t ^ s` is the basis element `AddMonoidAlgebra.single s 1`.  The rank is `Module.finrank`: for a
finitely generated abelian group it is the rank, for a finite-dimensional vector space the
dimension.

See more: most-combinatorial-link-floer p.49
See more: ozsvath-szabo-knot-invariants p.2
Convention: the value is 0 when the rank of `H d s` is non-zero for infinitely many pairs `(d, s)`; a module that is not of finite rank counts with rank 0. -/
noncomputable def gradedEulerChar (k : Type*) [Semiring k] {A : Type*} (H : ℤ → A → Type*)
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)] : AddMonoidAlgebra ℤ A :=
  ∑ᶠ p : ℤ × A,
    AddMonoidAlgebra.single p.2 ((p.1.negOnePow : ℤ) * (Module.finrank k (H p.1 p.2) : ℤ))

end Module
