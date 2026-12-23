import Canon.GroupTheory.Coxeter.SymmetricGroup.ReducedWord
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.RingTheory.NilHecke.Faithful
import Mathlib.GroupTheory.Coxeter.Length

/-!
# Tests for the chosen reduced word of a permutation

The chosen word of `w` has product `w` and is as short as a word for `w` can be; its number of
letters is the number of inversions of `w`, the length of `w` in Mathlib's Coxeter system of type
`A`.  It is the only possible one for `1`, for an elementary transposition and for `s₀ s₁`; the
longest permutation of three letters has two reduced words.  The choice does not matter for
products along families that satisfy the braid relations, which is what the source uses it for.
-/

namespace Equiv.Perm

variable (n : ℕ)

/-- The product of the elementary transpositions along the chosen word of `w` is `w`. -/
theorem prod_map_coxeterGen_reducedWord (w : Perm (Fin (n + 1))) :
    ((reducedWord n w).map (coxeterGen n)).prod = w :=
  (reducedWord_spec n w).2

/-- No word with product `w` has fewer letters than the chosen word of `w`. -/
theorem length_reducedWord_le (w : Perm (Fin (n + 1))) (l : List (Fin n))
    (hl : (l.map (coxeterGen n)).prod = w) : (reducedWord n w).length ≤ l.length := by
  rw [MvPolynomial.Schubert.length_reducedWord, ← hl]
  exact MvPolynomial.Schubert.coxeterLength_le n l

/-- The number of letters of the chosen word of `w` is the number of inversions of `w`. -/
theorem length_reducedWord_eq_card_inversions (w : Perm (Fin (n + 1))) :
    (reducedWord n w).length =
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ w p.2 < w p.1).card :=
  (MvPolynomial.Schubert.length_reducedWord n w).trans (MvPolynomial.Schubert.hLenInv n w)

/-- The chosen word of `w` is a reduced word with product `w` in Mathlib's Coxeter system of type
`A n` on the symmetric group, whose simple reflections are the elementary transpositions. -/
theorem exists_coxeterSystem_isReduced_reducedWord :
    ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Perm (Fin (n + 1))),
      (∀ i : Fin n, cs.simple i = coxeterGen n i) ∧
        ∀ w : Perm (Fin (n + 1)), cs.IsReduced (reducedWord n w) ∧
          cs.wordProd (reducedWord n w) = w := by
  have hs : (coxeterSystem n).simple = coxeterGen n := funext (coxeterSystem_simple n)
  have hprod (l : List (Fin n)) : (coxeterSystem n).wordProd l = (l.map (coxeterGen n)).prod := by
    rw [CoxeterSystem.wordProd, hs]
  refine ⟨coxeterSystem n, coxeterSystem_simple n, fun w => ⟨?_, ?_⟩⟩
  · rw [CoxeterSystem.IsReduced, hprod, prod_map_coxeterGen_reducedWord]
    obtain ⟨l, hl, hw⟩ := (coxeterSystem n).exists_isReduced w
    refine le_antisymm ?_ ?_
    · have h := (coxeterSystem n).length_wordProd_le (reducedWord n w)
      rwa [hprod, prod_map_coxeterGen_reducedWord] at h
    · have hlen : (coxeterSystem n).length w = l.length := by rw [hw]; exact hl
      rw [hlen]
      exact length_reducedWord_le n w l (by rw [← hprod, ← hw])
  · rw [hprod, prod_map_coxeterGen_reducedWord]

/-- The chosen word of the identity is the empty word. -/
theorem reducedWord_one_eq_nil : reducedWord n (1 : Perm (Fin (n + 1))) = [] :=
  List.eq_nil_of_length_eq_zero <| Nat.le_zero.mp <|
    length_reducedWord_le n 1 [] rfl

/-- The chosen word of the elementary transposition `sᵢ` is the one-letter word `i`. -/
theorem reducedWord_coxeterGen_eq_singleton (i : Fin n) :
    reducedWord n (coxeterGen n i) = [i] :=
  MvPolynomial.Schubert.reducedWord_coxeterGen n i

/-- For three letters, the chosen word of `s₀ s₁` is `0, 1`: there is no other word of two letters
with this product. -/
theorem reducedWord_two_zero_one :
    reducedWord 2 (coxeterGen 2 0 * coxeterGen 2 1) = [0, 1] := by
  have hlen := length_reducedWord_eq_card_inversions 2 (coxeterGen 2 0 * coxeterGen 2 1)
  have hcard : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧
      (coxeterGen 2 0 * coxeterGen 2 1) p.2 < (coxeterGen 2 0 * coxeterGen 2 1) p.1).card = 2 := by
    decide
  rw [hcard] at hlen
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hp := prod_map_coxeterGen_reducedWord 2 (coxeterGen 2 0 * coxeterGen 2 1)
  rw [hab] at hp ⊢
  clear hab
  revert hp
  revert a b
  decide

/-- For three letters, the chosen word of `s₁ s₀` is `1, 0`. -/
theorem reducedWord_two_one_zero :
    reducedWord 2 (coxeterGen 2 1 * coxeterGen 2 0) = [1, 0] := by
  have hlen := length_reducedWord_eq_card_inversions 2 (coxeterGen 2 1 * coxeterGen 2 0)
  have hcard : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧
      (coxeterGen 2 1 * coxeterGen 2 0) p.2 < (coxeterGen 2 1 * coxeterGen 2 0) p.1).card = 2 := by
    decide
  rw [hcard] at hlen
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hp := prod_map_coxeterGen_reducedWord 2 (coxeterGen 2 1 * coxeterGen 2 0)
  rw [hab] at hp ⊢
  clear hab
  revert hp
  revert a b
  decide

/-- The longest permutation of three letters has the two reduced words `0, 1, 0` and `1, 0, 1`,
and the chosen word is one of them. -/
theorem reducedWord_two_longest :
    ([0, 1, 0].map (coxeterGen 2)).prod = ([1, 0, 1].map (coxeterGen 2)).prod ∧
      (reducedWord 2 (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0) = [0, 1, 0] ∨
        reducedWord 2 (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0) = [1, 0, 1]) := by
  refine ⟨by decide, ?_⟩
  have hlen := length_reducedWord_eq_card_inversions 2
    (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0)
  have hcard : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      p.1 < p.2 ∧ (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0) p.2 <
        (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0) p.1).card = 3 := by decide
  rw [hcard] at hlen
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp hlen
  have hp := prod_map_coxeterGen_reducedWord 2 (coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0)
  rw [habc] at hp ⊢
  clear habc
  revert hp
  revert a b c
  decide

/-- A word with a repeated letter is not the chosen word of its product. -/
theorem reducedWord_prod_pair_ne (i : Fin n) :
    reducedWord n ([i, i].map (coxeterGen n)).prod ≠ [i, i] := by
  have h1 : ([i, i].map (coxeterGen n)).prod = 1 := by
    rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
      coxeterGen_eq_swap, swap_mul_self]
  rw [h1, reducedWord_one_eq_nil]
  exact (List.cons_ne_nil _ _).symm

/-- The choice of the reduced word does not matter: for elements `f i` of a monoid with zero that
commute at distance at least two and satisfy the braid relation at distance one, the product of
the `f i` along any reduced word is the product along the chosen word of the same permutation. -/
theorem prod_map_eq_prod_map_reducedWord {A : Type*} [MonoidWithZero A] {n : ℕ} (f : Fin n → A)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i * f j * f i = f j * f i * f j)
    (l : List (Fin n)) (hl : coxeterLength n (l.map (coxeterGen n)).prod = l.length) :
    (l.map f).prod = ((reducedWord n (l.map (coxeterGen n)).prod).map f).prod :=
  NilHeckeAlgebra.wordProd_eq_of_reduced f hcomm hbraid l.length l _ rfl
    ((MvPolynomial.Schubert.length_reducedWord n _).trans hl) hl
    (prod_map_coxeterGen_reducedWord n _).symm

end Equiv.Perm
