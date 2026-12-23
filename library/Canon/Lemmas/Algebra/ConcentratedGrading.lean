/-
The grading of a ring, as a module over itself, that is concentrated in one degree.
-/
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The free graded module of rank one

For a ring `R` and an integer `d`, the module `R` with all of its elements in degree `d` is the
free graded `R`-module on one generator of degree `d`: `Submodule.concentrated R d` is the family
of its homogeneous parts, which is `R` in degree `d` and `0` in every other degree, and it is a
decomposition of `R`.
-/

open scoped DirectSum

namespace Submodule

variable (R : Type*) [Ring R] (d : ℤ)

/-- The homogeneous parts of `R`, as a module over itself, placed in degree `d`: the whole of
`R` in degree `d` and `0` in every other degree. -/
def concentrated (n : ℤ) : Submodule R R :=
  if n = d then ⊤ else ⊥

variable {R d}

/-- An element lies in the degree `n` part of the grading of `R` concentrated in degree `d` exactly
when `n = d` or the element is zero. -/
@[simp]
theorem mem_concentrated {n : ℤ} {x : R} : x ∈ concentrated R d n ↔ n = d ∨ x = 0 := by
  unfold concentrated
  split_ifs with h <;> simp [h]

/-- Every element has degree `d`. -/
theorem mem_concentrated_self (x : R) : x ∈ concentrated R d d :=
  mem_concentrated.mpr (Or.inl rfl)

variable (R d)

/-- The family `Submodule.concentrated R d` is a grading of the module `R`. -/
instance concentratedDecomposition : DirectSum.Decomposition (concentrated R d) :=
  DirectSum.Decomposition.ofAddHom (concentrated R d)
    ((DirectSum.of (fun n => concentrated R d n) d).comp
      ((AddMonoidHom.id R).codRestrict (concentrated R d d) fun x => mem_concentrated_self x))
    (by ext x; simp)
    (by
      ext n ⟨x, hx⟩ : 2
      rcases mem_concentrated.mp hx with rfl | rfl
      · simp
      · have h0 : (⟨0, hx⟩ : concentrated R d n) = 0 := rfl
        rw [h0, map_zero, map_zero])

/-- The module `R` is the internal direct sum of the family `Submodule.concentrated R d`. -/
theorem isInternal_concentrated : DirectSum.IsInternal (concentrated R d) :=
  DirectSum.Decomposition.isInternal _

end Submodule
