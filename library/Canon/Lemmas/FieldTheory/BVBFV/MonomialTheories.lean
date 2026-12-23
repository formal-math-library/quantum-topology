/-
BF-like theories with one monomial.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory
import Canon.FieldTheory.BVBFV.Interaction

/-!
# BF-like theories with one monomial

For a monomial that has no field `A^i` together with its `B_i` the classical master equation is
void.

## Main definitions

* `BVBFV.BFLikeTheory.source`: abelian BF theory with a source, the term `J A`.
* `BVBFV.BFLikeTheory.heisenberg`: BF theory of the Heisenberg algebra, the term `A⁰ A¹ B₂`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV.BFLikeTheory

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- Abelian BF theory with one component and the term `J A`, for a closed form `J`. -/
abbrev source (J : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ)
    (hJ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) J) (hd : Manifold.extDeriv (𝓡∂ (n + 1)) J = 0) :
    BFLikeTheory n M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := n
  coeff _ := J
  degree_eq _ := by simp [shiftedDegree]
  isSmooth _ := hJ
  closed _ := hd
  masterEquation w x q v :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        if_neg fun ⟨⟨_, _, h⟩, _⟩ => Sum.inl_ne_inr h

variable (n M) in
/-- BF theory of the Heisenberg algebra: three components and the term `A⁰ A¹ B₂`. -/
abbrev heisenberg : BFLikeTheory n M (1 : Fin 3 → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 3
  field _ := ![Sum.inl 0, Sum.inl 1, Sum.inr 2]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [Fin.sum_univ_three, shiftedDegree]; ring
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _
  masterEquation w x q v := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨⟨i, h, h'⟩, _⟩ => ?_
    revert h h'
    fin_cases a <;> fin_cases b <;> simp <;> omega

end BVBFV.BFLikeTheory
