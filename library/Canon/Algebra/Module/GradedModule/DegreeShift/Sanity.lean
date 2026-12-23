import Canon.Algebra.Module.GradedModule.DegreeShift
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tests for `Submodule.degreeShift`

* `mem_degreeShift_add`: homogeneous of degree `j` in `W` is homogeneous of degree `j + l` in
  `W{l}`; `degreeShift_zero`, `degreeShift_degreeShift`: shifts compose by addition.
* `isInternal_degreeShift`: the shift of a grading is a grading of the same space.
* `sum_finrank_degreeShift`: the graded dimension of `W{l}` is `q ^ l` times that of `W`.
* Laurent polynomials graded by the exponent: `T³` has degree `5` in the shift by `2`, and not
  degree `1`.
-/

namespace Submodule.DegreeShiftSanity

open LaurentPolynomial

section General

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (𝒜 : ℤ → Submodule R M)

/-- A vector that is homogeneous of degree `j` in `W` is homogeneous of degree `j + l` in
`W{l}`. -/
theorem mem_degreeShift_add {x : M} {j : ℤ} (l : ℤ) (hx : x ∈ 𝒜 j) :
    x ∈ degreeShift 𝒜 l (j + l) := by
  change x ∈ 𝒜 (j + l - l)
  rwa [add_sub_cancel_right]

/-- The components of `W{l}` are those of `W`, moved up by `l`. -/
theorem degreeShift_add_right (l m : ℤ) : degreeShift 𝒜 l (m + l) = 𝒜 m :=
  congrArg 𝒜 (add_sub_cancel_right m l)

/-- Shifting by `0` does nothing. -/
theorem degreeShift_zero : degreeShift 𝒜 0 = 𝒜 :=
  funext fun m => congrArg 𝒜 (sub_zero m)

/-- Shifting by `l` and then by `l'` is shifting by `l + l'`. -/
theorem degreeShift_degreeShift (l l' : ℤ) :
    degreeShift (degreeShift 𝒜 l) l' = degreeShift 𝒜 (l + l') :=
  funext fun m => congrArg 𝒜 (by ring)

end General

section Grading

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (𝒜 : ℤ → Submodule R M)

/-- The shift of a grading of `W` is again a grading of `W`: if `W` is the direct sum of the
`𝒜 m`, it is the direct sum of the components of `W{l}`. -/
theorem isInternal_degreeShift (l : ℤ) (h : DirectSum.IsInternal 𝒜) :
    DirectSum.IsInternal (degreeShift 𝒜 l) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp (Equiv.subRight l).injective, ?_⟩
  rw [← h.2]
  exact (Equiv.subRight l).iSup_comp (g := 𝒜)

end Grading

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (𝒜 : ℤ → Submodule K V)

/-- The graded dimension `∑ₘ dim(Wₘ) qᵐ` of `W{l}` is `qˡ` times that of `W`, for a grading with
components in a finite set `s` of degrees. -/
theorem sum_finrank_degreeShift (l : ℤ) (s : Finset ℤ) :
    ∑ m ∈ s.map (addRightEmbedding l), (Module.finrank K (degreeShift 𝒜 l m) : ℤ[T;T⁻¹]) * T m =
      T l * ∑ m ∈ s, (Module.finrank K (𝒜 m) : ℤ[T;T⁻¹]) * T m := by
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [addRightEmbedding_apply, degreeShift_add_right, add_comm m l, T_add]
  ring

end Dimension

section Laurent

/-- In the Laurent polynomials over `ℚ`, graded by the exponent, `T³` is homogeneous of degree
`5` in the shift by `2`. -/
theorem T_three_mem_degreeShift :
    (T 3 : ℚ[T;T⁻¹]) ∈ degreeShift (fun m : ℤ => Submodule.span ℚ {(T m : ℚ[T;T⁻¹])}) 2 5 :=
  Submodule.subset_span rfl

/-- It is not homogeneous of degree `1` there: the shift by `2` raises degrees. -/
theorem T_three_notMem_degreeShift :
    (T 3 : ℚ[T;T⁻¹]) ∉ degreeShift (fun m : ℤ => Submodule.span ℚ {(T m : ℚ[T;T⁻¹])}) 2 1 := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have h3 := congrArg (fun p : ℚ[T;T⁻¹] => p.coeff 3) hc
  simp at h3

end Laurent

end Submodule.DegreeShiftSanity
