/-
The genus two spherical DAHA is an algebra of q-difference operators on symmetric polynomials.
-/
import Canon.DAHA.GenusTwo.Statements
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.Symmetric

/-!
# Existence of the genus two spherical DAHA
-/

noncomputable section

namespace GenusTwoDAHA

/-- The six operators are q-difference operators preserving the symmetric polynomials, and the
algebra they generate there consists of restrictions of q-difference operators.

Route: the rules of the Pieri recursion commute (`pieriThree_pieriTwo_comm`), so the eigenfamily
exists (`isPieriFamily_eigenPoly`) and spans the symmetric polynomials
(`symmetricPolynomials_le_span`); the operators are diagonal on it (`IsKnotOperator.eigen`, in
place of the generating functions of Appendix A), so they preserve the symmetric polynomials
(`knotOperator_mem`); restrictions of q-difference operators form an algebra, by induction on
generation. -/
theorem knotOperator_symmetricPolynomials_proved :
    (∀ l : Loop,
      knotOperator (qFourth ℚ) (tFourth ℚ) l ∈
        qDifferenceOperators (ParameterField ℚ) (qFourth ℚ ^ 2)) ∧
    (∀ l : Loop, ∀ h ∈ symmetricPolynomials (ParameterField ℚ),
      knotOperator (qFourth ℚ) (tFourth ℚ) l h ∈ symmetricPolynomials (ParameterField ℚ)) ∧
    ∀ a ∈ sphericalDAHA (qFourth ℚ) (tFourth ℚ),
      ∃ d ∈ qDifferenceOperators (ParameterField ℚ) (qFourth ℚ ^ 2),
        ∀ h : symmetricPolynomials (ParameterField ℚ),
          (a h : RatFun (ParameterField ℚ)) = d h := by
  have hmem : ∀ l : Loop,
      knotOperator (qFourth ℚ) (tFourth ℚ) l ∈
        qDifferenceOperators (ParameterField ℚ) (qFourth ℚ ^ 2) := by
    intro l
    cases l with
    | B k => exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    | A k =>
      exact sum_mem fun a _ => sum_mem fun b _ =>
        mul_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
  refine ⟨hmem, fun l h hh => knotOperator_mem isGeneric_parameters l hh, fun a ha => ?_⟩
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l, hl⟩ := hf
    exact ⟨_, hmem l, hl⟩
  | algebraMap r =>
    exact ⟨algebraMap _ _ r, Subalgebra.algebraMap_mem _ r,
      fun h => by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add f g _ _ hf hg =>
    obtain ⟨d, hd, hd'⟩ := hf
    obtain ⟨e, he, he'⟩ := hg
    exact ⟨d + e, add_mem hd he, fun h => by simp [hd' h, he' h]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨d, hd, hd'⟩ := hf
    obtain ⟨e, he, he'⟩ := hg
    exact ⟨d * e, mul_mem hd he, fun h => by simp [hd' (g h), he' h]⟩

end GenusTwoDAHA
