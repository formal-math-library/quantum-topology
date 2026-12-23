/-
A direct sum with a single non-trivial summand.
-/
import Mathlib.Algebra.DirectSum.Module

/-!
# Direct sums with one non-trivial summand

A direct sum of modules all of whose summands but one are trivial is isomorphic to the remaining
summand (`DirectSum.nonempty_linearEquiv_of_subsingletonB`), the isomorphism being the projection
`DirectSum.component`.  This is how a group that is defined as a direct sum over an index set cut
out by equations is identified once the equations have been solved.
-/

open scoped DirectSum

namespace DirectSum

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- If all summands of a direct sum of modules other than the one of index `i₀` are trivial, the
projection to the summand of index `i₀` is bijective. -/
theorem component_bijective_of_subsingleton (i₀ : ι) (h : ∀ j, j ≠ i₀ → Subsingleton (M j)) :
    Function.Bijective (DirectSum.component R ι M i₀) := by
  constructor
  · intro x y hxy
    refine DFinsupp.ext fun j => ?_
    by_cases hj : j = i₀
    · subst hj
      exact hxy
    · exact (h j hj).elim _ _
  · intro y
    exact ⟨DirectSum.lof R ι M i₀ y, DirectSum.component.lof_self R i₀ y⟩

/-- A direct sum of modules all of whose summands but the one of index `i₀` are trivial is
isomorphic to the summand of index `i₀`. -/
theorem nonempty_linearEquiv_of_subsingletonB (i₀ : ι) (h : ∀ j, j ≠ i₀ → Subsingleton (M j)) :
    Nonempty ((⨁ i, M i) ≃ₗ[R] M i₀) :=
  ⟨LinearEquiv.ofBijective (DirectSum.component R ι M i₀)
    (component_bijective_of_subsingleton R M i₀ h)⟩

end DirectSum
