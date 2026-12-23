import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Mathlib.Algebra.MonoidAlgebra.Grading

namespace GradedPolynomialExamples

open DirectSum AddMonoidAlgebra

/-- The `k`-th step of the canonical increasing filtration of `ℚ[t]`, graded by degree, is the
space of polynomials of degree at most `k`: a polynomial lies in it exactly when every exponent
that occurs in it with a nonzero coefficient is at most `k`.
Catalogue: qt-def-graded-vector-space. -/
theorem mem_canonicalIncreasingFiltration_grade (k : ℕ) (f : ℚ[ℕ]) :
    f ∈ canonicalIncreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) k ↔
      ∀ m ∈ f.coeff.support, m ≤ k := by
  show f ∈ ⨆ (i) (_ : i ≤ k), (grade ℚ i : Submodule ℚ ℚ[ℕ]) ↔ _
  constructor
  · intro hf m hm
    have hle : ⨆ (i) (_ : i ≤ k), (grade ℚ i : Submodule ℚ ℚ[ℕ]) ≤
        gradeBy ℚ (fun n : ℕ => decide (n ≤ k)) true :=
      iSup₂_le fun i hi a ha n hn => by
        have hni : n = i := ha n hn
        subst hni
        exact decide_eq_true hi
    exact of_decide_eq_true (hle hf m hm)
  · intro hf
    rw [← sum_coeff_single f, Finsupp.sum]
    exact Submodule.sum_mem _ fun m hm =>
      le_iSup₂_of_le (f := fun i (_ : i ≤ k) => (grade ℚ i : Submodule ℚ ℚ[ℕ])) m (hf m hm)
        le_rfl (single_mem_grade m (f.coeff m))

/-- The `k`-th step of the canonical decreasing filtration of `ℚ[t]`, graded by degree, is the
space `tᵏ ℚ[t]`: a polynomial lies in it exactly when every exponent that occurs in it with a
nonzero coefficient is at least `k`.
Catalogue: qt-def-graded-vector-space. -/
theorem mem_canonicalDecreasingFiltration_grade (k : ℕ) (f : ℚ[ℕ]) :
    f ∈ canonicalDecreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) k ↔
      ∀ m ∈ f.coeff.support, k ≤ m := by
  show f ∈ ⨆ (i) (_ : k ≤ i), (grade ℚ i : Submodule ℚ ℚ[ℕ]) ↔ _
  constructor
  · intro hf m hm
    have hle : ⨆ (i) (_ : k ≤ i), (grade ℚ i : Submodule ℚ ℚ[ℕ]) ≤
        gradeBy ℚ (fun n : ℕ => decide (k ≤ n)) true :=
      iSup₂_le fun i hi a ha n hn => by
        have hni : n = i := ha n hn
        subst hni
        exact decide_eq_true hi
    exact of_decide_eq_true (hle hf m hm)
  · intro hf
    rw [← sum_coeff_single f, Finsupp.sum]
    exact Submodule.sum_mem _ fun m hm =>
      le_iSup₂_of_le (f := fun i (_ : k ≤ i) => (grade ℚ i : Submodule ℚ ℚ[ℕ])) m (hf m hm)
        le_rfl (single_mem_grade m (f.coeff m))

/-- At `k = 1` the canonical increasing filtration of `ℚ[t]`, graded by degree, is neither its
first step nor the whole space: the monomial `t` lies in the step `⊕_{i ≤ 1} Aᵢ` but not in
`A₀`, and the monomial `t²` does not lie in the step `⊕_{i ≤ 1} Aᵢ`.
Catalogue: qt-def-graded-vector-space. -/
theorem canonicalIncreasingFiltration_grade_one :
    (single 1 1 : ℚ[ℕ]) ∈ canonicalIncreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 1 ∧
      (single 1 1 : ℚ[ℕ]) ∉ canonicalIncreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 0 ∧
      (single 2 1 : ℚ[ℕ]) ∉ canonicalIncreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 1 := by
  simp only [mem_canonicalIncreasingFiltration_grade, coeff_single,
    Finsupp.support_single _ one_ne_zero, Finset.mem_singleton, forall_eq]
  decide

/-- At `k = 1` the canonical decreasing filtration of `ℚ[t]`, graded by degree, is neither the
whole space nor its next step: the monomial `t` lies in `⊕_{i ≥ 1} Aᵢ = t ℚ[t]` but not in
`t² ℚ[t]`, and the constant `1` does not lie in `t ℚ[t]`.
Catalogue: qt-def-graded-vector-space. -/
theorem canonicalDecreasingFiltration_grade_one :
    (single 1 1 : ℚ[ℕ]) ∈ canonicalDecreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 1 ∧
      (single 1 1 : ℚ[ℕ]) ∉ canonicalDecreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 2 ∧
      (single 0 1 : ℚ[ℕ]) ∉ canonicalDecreasingFiltration (grade ℚ : ℕ → Submodule ℚ ℚ[ℕ]) 1 := by
  simp only [mem_canonicalDecreasingFiltration_grade, coeff_single,
    Finsupp.support_single _ one_ne_zero, Finset.mem_singleton, forall_eq]
  decide

end GradedPolynomialExamples
