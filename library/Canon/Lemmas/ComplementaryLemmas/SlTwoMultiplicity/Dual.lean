import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Action
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Word

/-!
# Polynomials dual to permutations

For every permutation there is a polynomial that its divided differences take to `1`, while those of
all other permutations that are at least as long take it to `0`.  Up to a sign it is a Schubert
polynomial.
-/

noncomputable section

open Equiv MvPolynomial TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

/-- The two conventions for the sign of a divided difference, along a word. -/
theorem wordOp_eq {n : ℕ} (l : List (Fin n)) :
    wordOp (n + 1) (l.map Fin.val) = (-1 : ℤ) ^ l.length • (l.map (divDiff ℤ)).prod := by
  induction l with
  | nil => simp [wordOp]
  | cons j l ih =>
    have h : atIndex (dd (n + 1)) j = (-1 : ℤ) • divDiff ℤ j := by
      rw [atIndex, dif_pos (by simp), divDiff, neg_smul, one_smul, neg_neg]
      rfl
    rw [List.map_cons, wordOp, List.map_cons, List.prod_cons, ← wordOp, ih, h, List.map_cons,
      List.prod_cons, smul_mul_smul_comm, List.length_cons, pow_succ']

/-- A polynomial that the divided differences along the reduced words of one permutation take to
`1`, and those along all other reduced words that are at least as long to `0`. -/
theorem exists_dual_word {n : ℕ} (v : Perm (Fin (n + 1))) :
    ∃ f : MvPolynomial (Fin (n + 1)) ℤ, ∀ l : List (Fin n),
      Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length →
      Perm.coxeterLength n v ≤ l.length → wordOp (n + 1) (l.map Fin.val) f =
        if (l.map (Perm.coxeterGen n)).prod = v then 1 else 0 := by
  have h := Schubert.leaves ℤ n
  refine ⟨(-1 : ℤ) ^ Perm.coxeterLength n v • schubertPolynomial ℤ v, fun l hl hv => ?_⟩
  rw [wordOp_eq, h.stepWord (Schubert.hWordSpec n) h.genMul h.desc2 h.desc3, if_pos hl, map_smul,
    LinearMap.smul_apply, Schubert.divDiffOfPerm_schubertPolynomial_of_le ℤ n h.trans h.top
      (Schubert.hLenZero n) _ _ (hl ▸ hv)]
  by_cases hlv : v = (l.map (Perm.coxeterGen n)).prod
  · rw [if_pos hlv, if_pos hlv.symm, smul_smul, hlv, hl, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  · rw [if_neg hlv, if_neg (Ne.symm hlv), smul_zero, smul_zero]

/-- A polynomial dual to a permutation, for the divided differences along the words. -/
theorem exists_dual {m : ℕ} (v : Perm (Fin m)) : ∃ f : MvPolynomial (Fin m) ℤ, ∀ w : Perm (Fin m),
    (reducedWord m v).length ≤ (reducedWord m w).length →
      wordOp m (reducedWord m w) f = if w = v then 1 else 0 := by
  cases m with
  | zero => exact ⟨1, fun w _ => by rw [if_pos (Subsingleton.elim _ _)]; rfl⟩
  | succ n =>
    obtain ⟨f, hf⟩ := exists_dual_word v
    refine ⟨f, fun w hw => ?_⟩
    obtain ⟨l, h₁, h₂, h₃⟩ := reducedWord_spec n w
    obtain ⟨l', h₁', -, h₃'⟩ := reducedWord_spec n v
    rw [h₁, h₁', List.length_map, List.length_map, h₃'] at hw
    rw [h₁, hf l (h₂ ▸ h₃.symm) hw, h₂]

/-- A polynomial dual to a permutation, for the divided differences along the reversed words. -/
theorem exists_dual_reverse {m : ℕ} (v : Perm (Fin m)) :
    ∃ f : MvPolynomial (Fin m) ℤ, ∀ w : Perm (Fin m),
      (reducedWord m v).length ≤ (reducedWord m w).length →
        wordOp m (reducedWord m w).reverse f = if w = v then 1 else 0 := by
  cases m with
  | zero => exact ⟨1, fun w _ => by rw [if_pos (Subsingleton.elim _ _)]; rfl⟩
  | succ n =>
    obtain ⟨f, hf⟩ := exists_dual_word v⁻¹
    refine ⟨f, fun w hw => ?_⟩
    obtain ⟨l, h₁, h₂, h₃⟩ := reducedWord_spec n w
    obtain ⟨l', h₁', -, h₃'⟩ := reducedWord_spec n v
    rw [h₁, h₁', List.length_map, List.length_map, h₃'] at hw
    have h₄ : (l.reverse.map (Perm.coxeterGen n)).prod = w⁻¹ := by
      rw [← h₂, List.prod_inv_reverse, List.map_map, List.map_reverse]
      congr 2
    rw [h₁, ← List.map_reverse, hf l.reverse (by
        rw [h₄, Schubert.coxeterLength_inv, List.length_reverse, h₃])
      (by rwa [Schubert.coxeterLength_inv, List.length_reverse]), h₄]
    simp only [inv_inj]

end ComplementaryLemmas.SlTwoMultiplicity
