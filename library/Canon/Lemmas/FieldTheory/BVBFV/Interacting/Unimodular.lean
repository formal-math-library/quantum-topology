/-
Unimodularity of BF theory.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

/-!
# Unimodularity of BF theory

* `BVBFV.isUnimodular_bf`: a short loop puts a trace of the adjoint representation.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **BF theory of a unimodular Lie algebra is unimodular.** -/
theorem isUnimodular_bf {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) :
    (Interaction.bf n M b).IsUnimodular := by
  have h₁ : ∀ y, ∑ i, b.repr ⁅y, b i⁆ i = 0 := fun y => by
    have := htr y
    rw [LinearMap.trace_eq_matrix_trace ℝ b] at this
    simpa [Matrix.trace, LinearMap.toMatrix_apply] using this
  have h₂ : ∀ y, ∑ i, b.repr ⁅b i, y⁆ i = 0 := fun y => by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h₁ y)
    rw [← lie_skew, map_neg]
    simp
  intro w x q v
  have hw : ∀ e : ℝ, wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) e⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v =
      if q = 0 then e else 0 := fun e => by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [wedgeValue_cons _ [] (d := 0) (N := 0) rfl rfl]
      simp [wedgeValue_nil]
    · rw [if_neg hq.ne', wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega)]
  show ∑ i : ι, ∑ t : ι × ι × ι, ∑ a : Fin 3, ∑ c : Fin 3,
    ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ c} → Fin w.length, _ = 0
  simp only [Interaction.coeffAt, Interaction.bf, constantForm, hw]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun a _ => ?_))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun c _ => ?_))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun σ _ => ?_))
  show ∑ i : ι, ∑ t : ι × ι × ι, _ = 0
  fin_cases a <;> fin_cases c <;>
    simp [Fintype.sum_prod_type, ite_and, Subtype.forall, Fin.forall_fin_succ, List.finRange,
      fieldDegree]
  all_goals
    intro _
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp [← Finset.mul_sum, h₁, h₂]

end BVBFV
