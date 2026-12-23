/-
The degrees of the functionals of one polynomial degree are bounded.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The degree of a functional of one polynomial degree

The words of `k` basis indices have finitely many degrees, so the nonzero functionals of
polynomial degree `k` live in finitely many cohomological degrees.

## Main results

* `BVTheory.IsOfDegree.eq_zero`: a functional whose degree is that of no word is zero.
* `BVTheory.exists_observableTerms_eq_bot`: above some degree there are no coefficients.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {d : ℤ}

/-- A functional with compact support whose degree cancels that of no word is zero. -/
theorem IsOfDegree.eq_zero {F : Functional E k} (hd : IsOfDegree F d) (hF : IsDistribution F)
    (hc : IsCompact (distSupport F)) (h : ∀ α : Fin k → Fin E.size, E.wordDegree α + d ≠ 0) :
    F = 0 :=
  hF.ext_testKernel ((observableTerms E k (∅ : Set M) d).zero_mem.1) hc
    (by simp [distSupport_zero]) fun t ht => hd t ht fun x α hα => absurd hα (h α)

variable (E k) in
/-- **The degrees of the coefficients of polynomial degree `k` are bounded above.** -/
theorem exists_observableTerms_eq_bot :
    ∃ N : ℤ, ∀ (U : Set M) (q : ℤ), N < q → observableTerms E k U q = ⊥ := by
  refine ⟨∑ α : Fin k → Fin E.size, |E.wordDegree α|, fun U q hq => ?_⟩
  refine (Submodule.eq_bot_iff _).2 fun F hF => hF.2.2.2.eq_zero hF.1
    hF.2.1.isCompact_distSupport fun α hα => ?_
  have h : |E.wordDegree α| ≤ ∑ β : Fin k → Fin E.size, |E.wordDegree β| :=
    Finset.single_le_sum (fun β _ => abs_nonneg (E.wordDegree β)) (Finset.mem_univ α)
  have h' := neg_le_abs (E.wordDegree α)
  omega

end BVTheory
