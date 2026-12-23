/-
The associated graded homology of filtered homotopy equivalent complexes.
-/
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology

/-!
# Associated graded homology and filtered homotopy equivalence

A filtered homotopy equivalence induces isomorphisms of the homology of every piece of the
associated graded complexes.

## Main results

* `FloerAnalysis.Grid.d_mem_grading`: the differential lowers the Maslov grading by one.
* `FloerAnalysis.Grid.nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent`: the invariance.
-/

namespace FloerAnalysis.Grid

open GridConcordance

/-- The differential of a filtered complex lowers the Maslov grading of chains by one. -/
theorem d_mem_grading (C : GridConcordance.FilteredComplex) (e : ℤ) :
    ∀ x ∈ C.grading e, C.d x ∈ C.grading (e - 1) :=
  C.gradedFiltered.d_grade e

/-- Filtered homotopy equivalent complexes have the same associated graded homology. -/
theorem nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {gA lA : ℤ → Submodule R A} {dA : A →ₗ[R] A} {gB lB : ℤ → Submodule R B} {dB : B →ₗ[R] B}
    (hdA : ∀ m, ∀ x ∈ gA m, dA x ∈ gA (m - 1)) (hdB : ∀ m, ∀ x ∈ gB m, dB x ∈ gB (m - 1))
    (h : FilteredHomotopyEquivalent gA lA dA gB lB dB) (e a : ℤ) :
    Nonempty (GradedPieceHomology gA lA dA e a ≃ₗ[R] GradedPieceHomology gB lB dB e a) := by
  obtain ⟨-, -, f, g, k, k', f1, g1, k1, k1', f2, g2, k2, k2', fd, gd, r, r'⟩ := h
  refine nonempty_gradedPieceHomology_equiv hdA hdB f g (-k) (-k') fd gd f1 g1 f2 g2
    (fun m x hx => neg_mem (k1 m x hx)) (fun s x hx => neg_mem (k2 s x hx))
    (fun m x hx => neg_mem (k1' m x hx)) (fun s x hx => neg_mem (k2' s x hx)) ?_ ?_ e a
  · rw [eq_sub_iff_add_eq] at r
    rw [← r, LinearMap.comp_neg, LinearMap.neg_comp]
    abel
  · rw [eq_sub_iff_add_eq] at r'
    rw [← r', LinearMap.comp_neg, LinearMap.neg_comp]
    abel

end FloerAnalysis.Grid
