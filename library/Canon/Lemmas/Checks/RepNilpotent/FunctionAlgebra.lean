/-
Algebras of functions on a finite set.
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Algebras of functions on a finite set

A subalgebra of the functions on a finite set with values in a field contains every function that
takes equal values at any two points which the subalgebra does not separate.

* `Checks.RepNilpotent.mem_subalgebra`
-/

namespace Checks.RepNilpotent

variable {X k : Type*} [Finite X] [Field k]

/-- A subalgebra contains for each point a function that is `1` at this point and `0` at all points
that it separates from it. -/
theorem exists_indicator (A : Subalgebra k (X → k)) (x : X) :
    ∃ e ∈ A, e x = 1 ∧ ∀ y, (∃ a ∈ A, a x ≠ a y) → e y = 0 := by
  classical
  have := Fintype.ofFinite X
  have h : ∀ y : X, ∃ e ∈ A, e x = 1 ∧ ((∃ a ∈ A, a x ≠ a y) → e y = 0) := by
    intro y
    by_cases hy : ∃ a ∈ A, a x ≠ a y
    · obtain ⟨a, ha, hne⟩ := hy
      refine ⟨(a x - a y)⁻¹ • (a - algebraMap k _ (a y)),
        A.smul_mem (A.sub_mem ha (A.algebraMap_mem _)) _, ?_, fun _ => ?_⟩
      · simp [inv_mul_cancel₀ (sub_ne_zero.2 hne)]
      · simp
    · exact ⟨1, A.one_mem, rfl, fun h => absurd h hy⟩
  choose e he h₁ h₀ using h
  refine ⟨∏ y, e y, A.prod_mem fun y _ => he y, ?_, fun y hy => ?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun y _ => h₁ y
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (h₀ y hy)

/-- A function with equal values at any two points that a subalgebra does not separate lies in the
subalgebra. -/
theorem mem_subalgebra (A : Subalgebra k (X → k)) (f : X → k)
    (hf : ∀ x y, (∀ a ∈ A, a x = a y) → f x = f y) : f ∈ A := by
  classical
  have := Fintype.ofFinite X
  let s : Setoid X :=
    { r := fun x y => ∀ a ∈ A, a x = a y
      iseqv := ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm,
        fun h h' a ha => (h a ha).trans (h' a ha)⟩ }
  choose e he h₁ h₀ using exists_indicator A
  have hsum : f = ∑ q : Quotient s, f q.out • e q.out := by
    funext x
    have hx : s (Quotient.mk s x).out x := Quotient.mk_out x
    rw [Finset.sum_apply, Finset.sum_eq_single (Quotient.mk s x)]
    · rw [Pi.smul_apply, ← hx _ (he _), h₁, smul_eq_mul, mul_one, hf _ _ hx]
    · intro q _ hq
      have : ∃ a ∈ A, a q.out ≠ a x := by
        by_contra hcon
        push Not at hcon
        exact hq ((Quotient.out_eq q).symm.trans (Quotient.sound hcon))
      rw [Pi.smul_apply, h₀ _ _ this, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsum]
  exact A.sum_mem fun q _ => A.smul_mem (he _) _

end Checks.RepNilpotent
