import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
import Canon.RingTheory.NilHecke.Schubert.Leaves

/-!
# The reduced words of permutations

The words of `TwoKacMoody.reducedWord` are reduced words.
-/

noncomputable section

open Equiv MvPolynomial TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

variable (n : ℕ)

/-- A permutation that exchanges the order of two neighbours is longer than the one in which they
are exchanged first. -/
theorem coxeterLength_mul_coxeterGen {w : Perm (Fin (n + 1))} {j : Fin n}
    (h : w j.succ < w j.castSucc) :
    Perm.coxeterLength n (w * Perm.coxeterGen n j) + 1 = Perm.coxeterLength n w := by
  rw [← Schubert.coxeterLength_inv n (w * _), ← Schubert.coxeterLength_inv n w, mul_inv_rev,
    Schubert.hLenInv n, Schubert.hLenInv n,
    show (Perm.coxeterGen n j)⁻¹ = Perm.coxeterGen n j from swap_inv _ _]
  exact Schubert.inversionCount_coxeterGen_mul_of_gt n j w⁻¹ (by rwa [inv_inv])

/-- The word of a permutation, found by exchanging the first descent again and again. -/
theorem reducedWordAux_spec (fuel : ℕ) (w : Perm (Fin (n + 1)))
    (hw : Perm.coxeterLength n w ≤ fuel) : ∃ l : List (Fin n),
      reducedWordAux (n + 1) fuel w = l.map Fin.val ∧
        (l.map (Perm.coxeterGen n)).prod = w ∧ l.length = Perm.coxeterLength n w := by
  induction fuel generalizing w with
  | zero =>
    have h := Nat.le_zero.1 hw
    exact ⟨[], rfl, (Schubert.hLenZero n w h).symm, h.symm⟩
  | succ fuel ih =>
    rw [reducedWordAux]
    cases hd : firstDescent (n + 1) w with
    | none =>
      have h1 : w = 1 := by
        by_contra hne
        obtain ⟨i, hi⟩ := Schubert.exists_descent n w⁻¹ (fun h => hne (inv_eq_one.1 h))
        rw [inv_inv] at hi
        rw [firstDescent, List.find?_eq_none] at hd
        refine hd i (List.mem_range.2 (by simp)) ?_
        rw [dif_pos (by simp)]
        exact decide_eq_true hi
      subst h1
      exact ⟨[], rfl, rfl, (Schubert.coxeterLength_one n).symm⟩
    | some j =>
      rw [firstDescent, List.find?_eq_some_iff_append] at hd
      obtain ⟨hj, -⟩ := hd
      split_ifs at hj with h
      have hlt := of_decide_eq_true hj
      have hjn : j < n := by omega
      have hl := coxeterLength_mul_coxeterGen n (w := w) (j := ⟨j, hjn⟩) hlt
      obtain ⟨l, h₁, h₂, h₃⟩ := ih (w * Perm.coxeterGen n ⟨j, hjn⟩) (by omega)
      refine ⟨l ++ [⟨j, hjn⟩], ?_, ?_, ?_⟩
      · simp only [dif_pos h, List.map_append, List.map_singleton, ← h₁]
        rfl
      · rw [List.map_append, List.prod_append, h₂, List.map_singleton, List.prod_singleton,
          mul_assoc, Schubert.gen_sq, mul_one]
      · rw [List.length_append, List.length_singleton, h₃, hl]

/-- The word of a permutation is a reduced word of it. -/
theorem reducedWord_spec (w : Perm (Fin (n + 1))) : ∃ l : List (Fin n),
    reducedWord (n + 1) w = l.map Fin.val ∧ (l.map (Perm.coxeterGen n)).prod = w ∧
      l.length = Perm.coxeterLength n w := by
  refine reducedWordAux_spec n _ w ?_
  rw [Schubert.hLenInv n, Schubert.inversionCount]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

end ComplementaryLemmas.SlTwoMultiplicity
