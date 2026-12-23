import Canon.Algebra.Module.Elementary.Submodule
import Mathlib.RingTheory.Finiteness.Cardinality

namespace SpanWidening

/-- The set of basis vectors `Finsupp.single n 1` of `ℕ →₀ ℤ`, one for each `n : ℕ`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-submodule-generated-by-a-set-of-elements. -/
def basisVectors : Set (ℕ →₀ ℤ) :=
  Set.range fun n : ℕ => Finsupp.single n (1 : ℤ)

/-- The declaration at the instance: the span over `ℤ` of all basis vectors is the whole module.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-submodule-generated-by-a-set-of-elements. -/
theorem span_basisVectors_eq_top : Submodule.span ℤ basisVectors = ⊤ := by
  have h := (Finsupp.basisSingleOne : Module.Basis ℕ ℤ (ℕ →₀ ℤ)).span_eq
  rw [Finsupp.coe_basisSingleOne] at h
  exact h

/-- The source's assumption fails: the generating set is not finite.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-submodule-generated-by-a-set-of-elements. -/
theorem not_finite_basisVectors : ¬ basisVectors.Finite := by
  intro h
  have hinj : Function.Injective fun n : ℕ => Finsupp.single n (1 : ℤ) :=
    Finsupp.single_left_injective one_ne_zero
  exact Set.infinite_range_of_injective hinj h

/-- Nor can a finite list stand in for the set: no family `α : Fin k → ℕ →₀ ℤ` generates the same
submodule as the basis vectors.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-submodule-generated-by-a-set-of-elements. -/
theorem not_exists_fin_span_eq :
    ¬ ∃ (k : ℕ) (α : Fin k → ℕ →₀ ℤ),
      Submodule.span ℤ (Set.range α) = Submodule.span ℤ basisVectors := by
  rintro ⟨k, α, h⟩
  rw [span_basisVectors_eq_top] at h
  have hfin : Module.Finite ℤ (ℕ →₀ ℤ) :=
    ⟨⟨(Set.finite_range α).toFinset, by rw [Set.Finite.coe_toFinset, h]⟩⟩
  exact Module.not_finite_of_infinite_basis
    (Finsupp.basisSingleOne : Module.Basis ℕ ℤ (ℕ →₀ ℤ)) hfin

/-- The printed case back: for a finite list `α₁, α₂ = 4, 6` in `ℤ`, the element
`2 = (-1) • 4 + 1 • 6` lies in the submodule that the list generates.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-submodule-generated-by-a-set-of-elements. -/
theorem two_mem_span_four_six : (2 : ℤ) ∈ Submodule.span ℤ (Set.range ![(4 : ℤ), 6]) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨![-1, 1], by simp [Fin.sum_univ_two]⟩

end SpanWidening
