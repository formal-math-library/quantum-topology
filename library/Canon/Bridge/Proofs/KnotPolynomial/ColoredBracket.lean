/-
Coloured brackets in the two parts of the library, for diagrams with the same brackets of cables.
-/
import Canon.Lemmas.Algebra.ChebyshevFamily
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Other.Proofs.KnotPolynomial.ColoredJones

/-!
# Coloured brackets in the two parts of the library

The other part of the library colours the components of an oriented code by integer polynomials and takes
Laurent polynomials in `A`; our multi-bracket takes polynomials over any ring and a unit `A`.
For a code `P` of ours, a code `E` of theirs and a bijection of the components, the two agree as
soon as the Kauffman brackets of all cables do (`LinkPoly.CableBracketsAgree`).

## Main results

* `LinkPoly.CableBracketsAgree.multiBracketAt_map`: our multi-bracket of integer colours is the
  value of their decorated bracket.
* `LinkPoly.CableBracketsAgree.multiBracketAt_chebyshev`: the case of Chebyshev colours, their
  coloured bracket.
* `LinkPoly.multiBracketAt_sum`: expansion of linear combinations of colours over all colourings.
* `LinkPoly.multiBracketAt_sum`: the multi-bracket of sums of colours, over all colourings.
-/

open Polynomial

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R] {P : PD} {E : Canon.LinkDiagram}
  {e : P.Component ≃ E.Component}

/-- The codes `P` and `E` have the same Kauffman bracket on all cables, the numbers of copies
being carried from one code to the other by the bijection `e` of their components. -/
def CableBracketsAgree (P : PD) (E : Canon.LinkDiagram) (e : P.Component ≃ E.Component) : Prop :=
  ∀ m : P.Component → ℕ, kauffmanBracket (P.cable m) = (E.cable (m ∘ e.symm)).kauffmanBracket

/-- Putting `A = T` changes no Laurent polynomial. -/
theorem eval₂_T_one_eq_self (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit f = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, eval₂_T, LaurentPolynomial.val_unit_T_zpow]
    simp

/-- Agreement of the brackets of cables, at any unit `A` of any commutative ring. -/
theorem CableBracketsAgree.bracketAt (h : CableBracketsAgree P E e) (A : Rˣ)
    (j : E.Component → ℕ) :
    bracketAt A (P.cable (j ∘ e)) =
      eval₂ (Int.castRingHom R) A (E.cable j).kauffmanBracket := by
  rw [← eval₂_kauffmanBracket, h, show (j ∘ e) ∘ e.symm = j from funext fun i => by simp]

/-- The multi-bracket at `A` of colours with integer coefficients is the value at `A` of their
decorated bracket. -/
theorem CableBracketsAgree.multiBracketAt_map (h : CableBracketsAgree P E e) (A : Rˣ)
    (q : E.Component → Polynomial ℤ) :
    multiBracketAt A P (fun i => (q (e i)).map (Int.castRingHom R)) =
      eval₂ (Int.castRingHom R) A (E.decoratedBracket q) := by
  rw [Canon.LinkDiagram.decoratedBracket, map_sum,
    ← multiBracketAt_of_subset A P _ (fun i => (q (e i)).support)
      fun i => Polynomial.support_map_subset _ _]
  refine Finset.sum_equiv (Equiv.arrowCongr e (Equiv.refl ℕ)) (fun m => ?_) fun m _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun hm i => by simpa using hm (e.symm i), fun hm i => by simpa using hm (e i)⟩
  · have hm : (Equiv.arrowCongr e (Equiv.refl ℕ) m) ∘ e = m := funext fun i => by simp
    rw [map_mul, ← h.bracketAt, hm, LaurentPolynomial.eval₂_C, map_prod,
      ← Equiv.prod_comp e fun i => Int.castRingHom R ((q i).coeff _)]
    simp only [Polynomial.coeff_map]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp

/-- The multi-bracket at `A` with Chebyshev colours is the value at `A` of their coloured
bracket. -/
theorem CableBracketsAgree.multiBracketAt_chebyshev (h : CableBracketsAgree P E e) (A : Rˣ)
    (c : E.Component → ℤ) :
    multiBracketAt A P (fun i => Chebyshev.S R (c (e i))) =
      eval₂ (Int.castRingHom R) A (E.coloredBracket c) := by
  rw [Canon.LinkDiagram.coloredBracket, ← h.multiBracketAt_map]
  simp only [Chebyshev.map_S]

/-- The multi-bracket expands a linear combination of colours on each component into the sum,
over all ways of choosing one term for each component, of the product of the coefficients times
the multi-bracket of the chosen colours. -/
theorem multiBracketAt_sum (A : Rˣ) (D : PD) {κ : Type*} (s : D.Component → Finset κ)
    (a : D.Component → κ → R) (q : D.Component → κ → R[X]) :
    multiBracketAt A D (fun i => ∑ k ∈ s i, Polynomial.C (a i k) * q i k) =
      ∑ f ∈ Fintype.piFinset s, (∏ i, a i (f i)) * multiBracketAt A D fun i => q i (f i) := by
  classical
  set S : D.Component → Finset ℕ := fun i => (s i).biUnion fun k => (q i k).support with hS
  have hq : ∀ f ∈ Fintype.piFinset s,
      ∑ m ∈ Fintype.piFinset S, (∏ i, (q i (f i)).coeff (m i)) * LinkPoly.bracketAt A (D.cable m) =
        multiBracketAt A D fun i => q i (f i) := fun f hf =>
    multiBracketAt_of_subset A D _ S fun i n hn =>
      Finset.mem_biUnion.2 ⟨f i, Fintype.mem_piFinset.1 hf i, hn⟩
  have hp : ∀ i, (∑ k ∈ s i, Polynomial.C (a i k) * q i k).support ⊆ S i := fun i n hn => by
    simp only [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hn
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact Finset.mem_biUnion.2 ⟨k, hk, Polynomial.mem_support_iff.2 (right_ne_zero_of_mul hne)⟩
  rw [← multiBracketAt_of_subset A D _ S hp,
    Finset.sum_congr rfl fun f hf => congrArg ((∏ i, a i (f i)) * ·) (hq f hf).symm]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.prod_univ_sum,
    Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  exact Finset.sum_comm

end LinkPoly
