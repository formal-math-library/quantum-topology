import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.CoordinateBound
import Mathlib.Data.Int.Interval

/-!
# Bounds on the monomials of a Laurent polynomial in two variables

A Laurent polynomial in a variable `z` whose coefficients are Laurent polynomials with integer
coefficients in a variable `a` is written as the list of its monomials
(`Complexity.monomialCode`).  This file bounds the length of that word by a bound on the
exponents and a bound on the coefficients.

## Main definitions and results

* `Complexity.MonomialBounded N A p`: every monomial `a ^ i * z ^ j` of `p` has
  `|i|, |j| ≤ N`, and every coefficient has absolute value at most `A`.
* `Complexity.MonomialBounded.add`, `Complexity.MonomialBounded.list_sum`: sums.
* `Complexity.MonomialBounded.length_monomialCode_le`: the length of the list of monomials.
-/

namespace Complexity

open LaurentPolynomial

/-- Every monomial `a ^ i * z ^ j` of the Laurent polynomial `p` in `z` over the Laurent
polynomials in `a` has exponents of absolute value at most `N`, and every coefficient of `p`
has absolute value at most `A`. -/
def MonomialBounded (N A : ℕ) (p : LaurentPolynomial (LaurentPolynomial ℤ)) : Prop :=
  ∀ j i : ℤ, ((p.coeff j).coeff i).natAbs ≤ A ∧
    ((p.coeff j).coeff i ≠ 0 → j.natAbs ≤ N ∧ i.natAbs ≤ N)

namespace MonomialBounded

variable {N A A' : ℕ} {p q : LaurentPolynomial (LaurentPolynomial ℤ)}

/-- The zero polynomial has no monomial. -/
theorem zero (N : ℕ) : MonomialBounded N 0 0 := fun j i => by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  exact ⟨le_rfl, fun h => absurd rfl h⟩

/-- The bounds on the coefficients of a sum add up. -/
theorem add (hp : MonomialBounded N A p) (hq : MonomialBounded N A' q) :
    MonomialBounded N (A + A') (p + q) := fun j i => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]
  refine ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add (hp j i).1 (hq j i).1), fun h => ?_⟩
  by_cases h0 : (p.coeff j).coeff i = 0
  · rw [h0, zero_add] at h
    exact (hq j i).2 h
  · exact (hp j i).2 h0

/-- A bound on the coefficients may be made larger. -/
theorem mono (hp : MonomialBounded N A p) (hA : A ≤ A') : MonomialBounded N A' p :=
  fun j i => ⟨(hp j i).1.trans hA, (hp j i).2⟩

/-- The coefficients of a sum of polynomials with coefficients bounded by `A` are bounded by
`A` times the number of polynomials. -/
theorem list_sum {l : List (LaurentPolynomial (LaurentPolynomial ℤ))}
    (h : ∀ p ∈ l, MonomialBounded N A p) : MonomialBounded N (l.length * A) l.sum := by
  induction l with
  | nil =>
    rw [List.sum_nil, List.length_nil, zero_mul]
    exact zero N
  | cons p l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h p List.mem_cons_self).add (ih fun q hq => h q (List.mem_cons_of_mem p hq))

/-- The word that lists the monomials of a polynomial whose exponents and coefficients are
below `2 ^ e` in absolute value, the exponents being at most `N`, has at most
`3 * (2 * N + 1) ^ 2 * (e + 3)` letters: three integers for each monomial. -/
theorem length_monomialCode_le {e : ℕ} (hp : MonomialBounded N A p) (hN : N < 2 ^ e)
    (hA : A < 2 ^ e) : (monomialCode p).length ≤ 3 * (2 * N + 1) ^ 2 * (e + 3) := by
  have hcard : ∀ s : Finset ℤ, (∀ j ∈ s, j.natAbs ≤ N) → s.card ≤ 2 * N + 1 := by
    intro s hs
    have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N := fun j hj => by
      have := hs j hj
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have hj : ∀ j ∈ p.coeff.support, j.natAbs ≤ N := by
    intro j hj
    have hne : p.coeff j ≠ 0 := Finsupp.mem_support_iff.1 hj
    obtain ⟨i, hi⟩ : ∃ i, (p.coeff j).coeff i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LaurentPolynomial.ext fun i => by
        rw [hall i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
    exact ((hp j i).2 hi).1
  have hi : ∀ j, ∀ i ∈ (p.coeff j).coeff.support, i.natAbs ≤ N := fun j i hi =>
    ((hp j i).2 (Finsupp.mem_support_iff.1 hi)).2
  have hlen : (monomialList p).length ≤ (2 * N + 1) * ((2 * N + 1) * 3) := by
    rw [monomialList, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ ((2 * N + 1) * 3) fun x hx => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 3 fun y hy => ?_).trans ?_
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        rfl
      · rw [List.length_map, Finset.length_sort, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hcard _ (hi j))
    · rw [List.length_map, Finset.length_sort, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hcard _ hj)
  have hmem : ∀ z ∈ monomialList p, z.natAbs < 2 ^ e := by
    intro z hz
    simp only [monomialList, List.mem_flatMap, Finset.mem_sort, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    obtain ⟨j, hj', i, hi', h | h | h⟩ := hz
    · exact h ▸ (hj j hj').trans_lt hN
    · exact h ▸ (hi j i hi').trans_lt hN
    · exact h ▸ ((hp j i).1).trans_lt hA
  refine (length_intListCode_le _ hmem).trans ?_
  calc (monomialList p).length * (e + 3)
      ≤ (2 * N + 1) * ((2 * N + 1) * 3) * (e + 3) := Nat.mul_le_mul_right _ hlen
    _ = 3 * (2 * N + 1) ^ 2 * (e + 3) := by ring

end MonomialBounded

end Complexity
