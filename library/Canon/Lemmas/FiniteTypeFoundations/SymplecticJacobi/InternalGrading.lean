/-
Symplectic Jacobi diagrams are graded by the internal degree.
-/
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Grading

/-!
# The grading of symplectic Jacobi diagrams by the internal degree

* `SymplecticJacobi.Space.isInternal_degreePart`: the space is the direct sum of its parts of
  internal degree `0, 1, 2, …`.
-/

namespace FiniteTypeFoundations.SymplecticJacobi.Space

/-- **The internal grading.**  The space of symplectic Jacobi diagrams is the direct sum of its parts
of internal degree `0, 1, 2, …`. -/
theorem isInternal_degreePart (H : Type) [AddCommGroup H] [Module ℚ H] :
    DirectSum.IsInternal (degreePart H) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_) ?_
  · have h : (⨆ j, ⨆ (_ : j ≠ i), degreePart H j) ≤ LinearMap.ker (degreeProj i) :=
      iSup₂_le fun j hj y hy => by rw [LinearMap.mem_ker, degreeProj_of_mem i hy, if_neg hj]
    rw [← (degreeProj_of_mem i hx).trans (if_pos rfl)]
    exact h hx'
  · have h : (⨆ k, degreePart H k).mkQ = 0 := hom_ext fun n m D c =>
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨m, D, c, rfl⟩))
    rw [← Submodule.ker_mkQ (⨆ k, degreePart H k), h, LinearMap.ker_zero]

end FiniteTypeFoundations.SymplecticJacobi.Space
