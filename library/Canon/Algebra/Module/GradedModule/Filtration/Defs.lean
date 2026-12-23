import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.Monotone.Defs

namespace GradedModule

/-- A filtration of a graded `R`-module `A = ⨁ A n`, graded by any index type `Γ`: for every
integer `p` and every degree `n` a submodule `piece p n` of `A n`, the part `F_p A ∩ A_n` of the
`p`-th term `F_p A` in degree `n`, increasing with `p`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.253.
See more: Rognes, Spectral Sequences, Definition 1.2.7
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.268.
See more: Rognes, Spectral Sequences, Definition 1.2.7
Convention: a graded submodule `F_p A` is given by its homogeneous parts `F_p A ∩ A_n`, one in each degree, and is their direct sum; the grading type `Γ` may be any type, abelian groups such as `ℤ` or `ℤ/4` being special cases, and the ring `R` may be any ring, not necessarily commutative; `mono` asks `F_p ⊆ F_q` for all `p ≤ q`, which for integers is the same as `F_p ⊆ F_{p+1}` for all `p`. -/
structure Filtration (R : Type*) [Ring R] {Γ : Type*} (A : Γ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] where
  /-- The part `F_p A ∩ A_n` of the `p`-th term in degree `n`. -/
  piece : ℤ → ∀ n, Submodule R (A n)
  /-- The terms increase: `F_p A ⊆ F_q A` whenever `p ≤ q`. -/
  mono : Monotone piece

end GradedModule
