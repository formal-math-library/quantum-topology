import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.BlockRow

/-!
# Permutations of blocks

The permutation of places that brings `r` blocks of lengths `dᵢ` into another order has the sign
`(-1)^(∑ dᵢdⱼ)`, the sum over the pairs of blocks that change their order.
-/

open Finset

namespace ComplementaryLemmas

variable {r n : ℕ}

/-- The sign of a permutation by the number of pairs that change their order. -/
theorem sign_eq_pow (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1) ^ ∑ x, ∑ y, if x < y ∧ σ y < σ x then 1 else 0 := by
  rw [σ.sign_eq_prod_prod_Ioi, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun x _ => ?_
  rw [← prod_pow_eq_pow_sum, ← prod_subset (subset_univ (Ioi x)) fun y _ hy => ?_]
  · refine prod_congr rfl fun y hy => ?_
    have hxy := mem_Ioi.1 hy
    rcases lt_or_gt_of_ne (σ.injective.ne hxy.ne) with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt, hxy]
  · simp [mem_Ioi.not.1 hy]

/-- The permutation that brings blocks of lengths `dᵢ` into the order `τ`. -/
def permuteBlocks (d : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) (h : ∑ i, d i = n)
    (h' : ∑ j, d (τ j) = n) : Equiv.Perm (Fin n) :=
  (blocks d h).symm.trans ((Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) τ).symm.trans
    (blocks (fun j => d (τ j)) h'))

/-- The permutation of all places that brings blocks of lengths `dᵢ` into the order `τ`. -/
abbrev orderPerm (d : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (∑ i, d i)) :=
  permuteBlocks d τ rfl (Equiv.sum_comp τ d)

/-- The places of the `τ(j)`-th block become those of the `j`-th one. -/
theorem permuteBlocks_apply (d : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) (h : ∑ i, d i = n)
    (h' : ∑ j, d (τ j) = n) (j : Fin r) (a : Fin (d (τ j))) :
    permuteBlocks d τ h h' (blocks d h ⟨τ j, a⟩) = blocks (fun j => d (τ j)) h' ⟨j, a⟩ := by
  simp only [permuteBlocks, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ ((Equiv.symm_apply_eq _).2 rfl)

/-- **The sign of a permutation of blocks.** -/
theorem sign_permuteBlocks (d : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) (h : ∑ i, d i = n)
    (h' : ∑ j, d (τ j) = n) : Equiv.Perm.sign (permuteBlocks d τ h h') =
      (-1) ^ ∑ i, ∑ j, if i < j ∧ τ.symm j < τ.symm i then d i * d j else 0 := by
  have hs (F : Fin n → ℕ) : ∑ x, F x = ∑ j, ∑ a, F (blocks d h ⟨τ j, a⟩) := by
    rw [← (blocks d h).sum_comp, Fintype.sum_sigma, ← Equiv.sum_comp τ]
  have hlt (j j' : Fin r) (a : Fin (d (τ j))) (a' : Fin (d (τ j'))) :
      (blocks d h ⟨τ j, a⟩ < blocks d h ⟨τ j', a'⟩ ∧
        blocks (fun j => d (τ j)) h' ⟨j', a'⟩ < blocks (fun j => d (τ j)) h' ⟨j, a⟩) ↔
          τ j < τ j' ∧ j' < j := by
    have h₁ := finSigmaFinEquiv_lt_iff (s := d) ⟨τ j, a⟩ ⟨τ j', a'⟩
    have h₂ := finSigmaFinEquiv_lt_iff (s := fun j => d (τ j)) ⟨j', a'⟩ ⟨j, a⟩
    refine (and_congr h₁ h₂).trans ?_
    dsimp only
    constructor
    · rintro ⟨h | ⟨h, h'⟩, h₃ | ⟨h₃, h₄⟩⟩
      · exact ⟨h, h₃⟩
      · exact absurd h (by rw [h₃]; exact lt_irrefl _)
      · exact absurd h₃ (by rw [τ.injective h]; exact lt_irrefl _)
      · omega
    · exact fun h => ⟨Or.inl h.1, Or.inl h.2⟩
  rw [sign_eq_pow, hs]
  congr 1
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (Equiv.sum_comp τ fun i =>
    ∑ j, if i < j ∧ τ.symm j < τ.symm i then d i * d j else 0)
  rw [sum_congr rfl fun a _ => hs _, sum_comm]
  refine Eq.trans (sum_congr rfl fun j' _ => ?_) (Equiv.sum_comp τ fun i =>
    if τ j < i ∧ τ.symm i < τ.symm (τ j) then d (τ j) * d i else 0)
  simp only [permuteBlocks_apply, hlt, Equiv.symm_apply_apply]
  split_ifs <;> simp

end ComplementaryLemmas
