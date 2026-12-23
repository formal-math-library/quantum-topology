/-
The k-degree of the arrow polynomial, computed from the arrow numbers of the states.
-/
import Canon.Lemmas.Virtual.Arrow.LaurentLoopValue
import Canon.Virtual.ArrowPolynomial

/-!
# The `k`-degree of a state

Dye and Kauffman attach to a state of a virtual link diagram its arrow number, the sum of those of
its loops, and call it the `k`-degree of the summand of the state in the arrow polynomial.  Here the
`k`-degree is a weighted degree of polynomials in `K₁, K₂, …`, and the two agree.

* `Checks.StateDegree.kDegree_summand`: the `k`-degree of a summand is the arrow number of its
  state.
-/

open LaurentPolynomial Virtual

namespace Checks.StateDegree

/-- The value of a loop is a monomial of weight its arrow number. -/
theorem exists_loopValue_eq (n : ℕ) : ∃ m : ℕ+ →₀ ℕ,
    loopValue n = MvPolynomial.monomial m 1 ∧ Finsupp.weight (fun i : ℕ+ => (i : ℕ)) m = n := by
  unfold loopValue
  split_ifs with h
  · exact ⟨.single (⟨n, h⟩ : ℕ+) 1, rfl, (Finsupp.weight_single ..).trans (one_smul ℕ n)⟩
  · exact ⟨0, rfl, by simp; omega⟩

/-- The value of a state is a monomial of weight the sum of the arrow numbers of its loops. -/
theorem exists_stateValue_eq (X : OrientedDiagram) (s : X.State) : ∃ m : ℕ+ →₀ ℕ,
    X.stateValue s = MvPolynomial.monomial m 1 ∧ Finsupp.weight (fun i : ℕ+ => (i : ℕ)) m =
      ∑ d ∈ X.loopBases s, arrowNumber (X.cuspSides s d) := by
  choose m hm hw using exists_loopValue_eq
  refine ⟨∑ d ∈ X.loopBases s, m (arrowNumber (X.cuspSides s d)), ?_, by simp [hw]⟩
  simp only [OrientedDiagram.stateValue, hm, MvPolynomial.monomial_sum_one]

/-- The summand of a state in the arrow polynomial has as its `k`-degree the arrow number of the
state, the sum of the arrow numbers of its loops. -/
theorem kDegree_summand (X : OrientedDiagram) (s : X.State) :
    kDegree (MvPolynomial.C (T (X.stateExponent s) * delta ^ (X.numCircles s - 1)) *
      X.stateValue s) = ∑ d ∈ X.loopBases s, arrowNumber (X.cuspSides s d) := by
  obtain ⟨m, hm, hw⟩ := exists_stateValue_eq X s
  have h0 : (T (X.stateExponent s) * delta ^ (X.numCircles s - 1) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (isUnit_T (R := ℤ) _).ne_zero (pow_ne_zero _ Arrow.loopValue_coeff_ne_zero)
  rw [hm, MvPolynomial.C_mul_monomial, mul_one, kDegree, MvPolynomial.weightedTotalDegree,
    MvPolynomial.support_monomial, if_neg h0, Finset.sup_singleton, hw]

end Checks.StateDegree
