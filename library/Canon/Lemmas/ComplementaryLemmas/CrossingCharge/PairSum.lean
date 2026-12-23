/-
The charge of a permutation of a word.
-/
import Canon.Algebra.BigOperators.Fin.Lemmas
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.Tactic.Abel

/-!
# Charges of permutations of words

A biadditive pairing `c` on a commutative monoid gives the letters `a`, `b` of a word the charge
`c b a - c a b` when `b` is moved past `a`. The charge of a permutation of a word is the sum of the
charges of the pairs of letters whose order it changes. It adds up along composites of permutations
and does not see whether letters that move as a block are one letter or many.
-/

universe u v

namespace ComplementaryLemmas.CrossingCharge

section Order

variable {n : ℕ} {m : Fin n → ℕ}

/-- Letters of one block keep their order in the concatenated word. -/
theorem finSigma_lt_iff (i : Fin n) (s t : Fin (m i)) :
    finSigmaFinEquiv (n := m) ⟨i, s⟩ < finSigmaFinEquiv ⟨i, t⟩ ↔ s < t := by
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val, Nat.add_lt_add_iff_left, Fin.lt_def]

/-- Letters of an earlier block come first in the concatenated word. -/
theorem finSigma_lt {i j : Fin n} (h : i < j) (s : Fin (m i)) (t : Fin (m j)) :
    finSigmaFinEquiv (n := m) ⟨i, s⟩ < finSigmaFinEquiv ⟨j, t⟩ := by
  have hm := Finset.sum_le_sum_of_subset (f := Fin.extendByZero m) (Finset.range_subset_range.2 h)
  rw [Finset.sum_range_succ, Fin.extendByZero_val] at hm
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  omega

/-- The place of the letter `t` of the block `j` after a permutation of blocks and letters. -/
theorem blockSlotMap_apply (σ : Equiv.Perm (Fin n)) (τ : ∀ i, Equiv.Perm (Fin (m i))) (j : Fin n)
    (t : Fin (m (σ j))) :
    Equiv.Perm.blockSlotMap m σ τ (finCongr (Equiv.sum_comp σ m)
      (finSigmaFinEquiv (n := fun j => m (σ j)) ⟨j, t⟩)) = finSigmaFinEquiv ⟨σ j, τ (σ j) t⟩ := by
  simp [Equiv.Perm.blockSlotMap, Equiv.sigmaCongrLeft]

theorem sumLeft_natAdd (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ) (Fin.natAdd k i) = Fin.natAdd k (σ i) := by
  simp [Equiv.permCongr_apply]

theorem sumLeft_castAdd {k : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin k) :
    finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ) (Fin.castAdd n i) = Fin.castAdd n i := by
  simp [Equiv.permCongr_apply]

theorem sumRight_castAdd (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    finSumFinEquiv.permCongr (Equiv.sumCongr σ 1) (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  simp [Equiv.permCongr_apply]

theorem sumRight_natAdd {k : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin k) :
    finSumFinEquiv.permCongr (Equiv.sumCongr σ 1) (Fin.natAdd n i) = Fin.natAdd n i := by
  simp [Equiv.permCongr_apply]

end Order

variable {G : Type u} {B : Type v} [AddCommMonoid G] [AddCommGroup B] (c : G →+ G →+ B)

/-- The sum of the pairing `c` over the pairs of letters of a word in their order. -/
def pairSum {n : ℕ} (x : Fin n → G) : B :=
  ∑ i, ∑ j, if i < j then c (x i) (x j) else 0

/-- The pair sum of a concatenation of two words. -/
theorem pairSum_add {k n : ℕ} (x : Fin (k + n) → G) :
    pairSum c x = pairSum c (fun i => x (Fin.castAdd n i)) +
      pairSum c (fun i => x (Fin.natAdd k i)) +
        c (∑ i, x (Fin.castAdd n i)) (∑ i, x (Fin.natAdd k i)) := by
  have h₁ (i j : Fin k) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
  have h₂ (i j : Fin n) : Fin.natAdd k i < Fin.natAdd k j ↔ i < j := Nat.add_lt_add_iff_left
  have h₃ (i : Fin k) (j : Fin n) : ¬ Fin.natAdd k j < Fin.castAdd n i :=
    not_lt.2 (i.2.le.trans (Nat.le_add_right k j))
  have h₄ (i : Fin k) (j : Fin n) : Fin.castAdd n i < Fin.natAdd k j :=
    i.2.trans_le (Nat.le_add_right k j)
  simp only [pairSum, Fin.sum_univ_add, h₁, h₂, h₃, h₄, if_true, if_false, Finset.sum_const_zero,
    map_sum, AddMonoidHom.finsetSum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => c (x (Fin.castAdd n i)) (x (Fin.natAdd k j)))]
  abel

/-- The pair sum of a concatenation of words is the pair sum of the word of their sums and the pair
sums of the words. -/
theorem pairSum_blocks {n : ℕ} (m : Fin n → ℕ) (x : Fin (∑ i, m i) → G) :
    pairSum c x = pairSum c (fun i => ∑ t, x (finSigmaFinEquiv ⟨i, t⟩)) +
      ∑ i, pairSum c (fun t => x (finSigmaFinEquiv ⟨i, t⟩)) := by
  have e (i j : Fin n) : (∑ s, ∑ t, if finSigmaFinEquiv (n := m) ⟨i, s⟩ < finSigmaFinEquiv ⟨j, t⟩
      then c (x (finSigmaFinEquiv ⟨i, s⟩)) (x (finSigmaFinEquiv ⟨j, t⟩)) else 0) =
      (if i < j then c (∑ s, x (finSigmaFinEquiv ⟨i, s⟩)) (∑ t, x (finSigmaFinEquiv ⟨j, t⟩))
        else 0) + if i = j then pairSum c (fun t => x (finSigmaFinEquiv ⟨i, t⟩)) else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [finSigma_lt h, h, h.ne, if_true, if_false, add_zero, map_sum,
        AddMonoidHom.finsetSum_apply]
      exact Finset.sum_comm
    · simp [finSigma_lt_iff, pairSum]
    · simp [(finSigma_lt h _ _).not_gt, h.ne', h.not_gt]
  have e' : pairSum c x = ∑ i, ∑ j, ∑ s, ∑ t,
      if finSigmaFinEquiv (n := m) ⟨i, s⟩ < finSigmaFinEquiv ⟨j, t⟩
      then c (x (finSigmaFinEquiv ⟨i, s⟩)) (x (finSigmaFinEquiv ⟨j, t⟩)) else 0 := by
    simp only [pairSum, ← Equiv.sum_comp (finSigmaFinEquiv (n := m)), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e']
  simp only [e, Finset.sum_add_distrib]
  simp [pairSum]

/-- The *charge* of a permutation of a word: the sum of the charges `c b a - c a b` of the pairs of
letters `a`, `b` whose order it changes. -/
def charge {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → G) : B :=
  pairSum c (x ∘ σ) - pairSum c x

@[simp] theorem charge_one {n : ℕ} (x : Fin n → G) : charge c 1 x = 0 :=
  sub_self _

/-- The charges of permutations add up. -/
theorem charge_mul {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin n → G) :
    charge c (σ * σ') x = charge c σ x + charge c σ' (x ∘ σ) :=
  (sub_add_sub_cancel' _ _ _).symm

/-- Letters on the left that stay in place do not change the charge. -/
theorem charge_sum_left {k n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (k + n) → G) :
    charge c (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ)) x =
      charge c σ fun i => x (Fin.natAdd k i) := by
  have h : ∑ i, x (Fin.natAdd k (σ i)) = ∑ i, x (Fin.natAdd k i) :=
    Equiv.sum_comp σ fun i => x (Fin.natAdd k i)
  rw [charge, charge, pairSum_add c (x ∘ _), pairSum_add c x]
  simp only [Function.comp_apply, sumLeft_castAdd, sumLeft_natAdd, h]
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  rfl

/-- Letters on the right that stay in place do not change the charge. -/
theorem charge_sum_right {n k : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + k) → G) :
    charge c (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x =
      charge c σ fun i => x (Fin.castAdd k i) := by
  have h : ∑ i, x (Fin.castAdd k (σ i)) = ∑ i, x (Fin.castAdd k i) :=
    Equiv.sum_comp σ fun i => x (Fin.castAdd k i)
  rw [charge, charge, pairSum_add c (x ∘ _), pairSum_add c x]
  simp only [Function.comp_apply, sumRight_castAdd, sumRight_natAdd, h]
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  rfl

/-- The charge does not change along an equality of lengths. -/
theorem charge_finCongr {a b : ℕ} (h : a = b) (ρ : Equiv.Perm (Fin a)) (x : Fin b → G) :
    charge c ((finCongr h).permCongr ρ) x = charge c ρ (x ∘ finCongr h) := by
  subst h
  rfl

theorem pairSum_finCongr {a b : ℕ} (h : a = b) (x : Fin b → G) :
    pairSum c (x ∘ finCongr h) = pairSum c x := by
  subst h
  rfl

/-- The charge of a permutation of blocks that also permutes the letters of every block. -/
theorem charge_blockSlotMap {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (x : Fin (∑ i, m i) → G) :
    charge c (Equiv.Perm.blockSlotMap m σ τ) x =
      charge c σ (fun i => ∑ t, x (finSigmaFinEquiv ⟨i, t⟩)) +
        ∑ i, charge c (τ i) fun t => x (finSigmaFinEquiv ⟨i, t⟩) := by
  have h' (i : Fin n) : ∑ t, x (finSigmaFinEquiv ⟨i, τ i t⟩) = ∑ t, x (finSigmaFinEquiv ⟨i, t⟩) :=
    Equiv.sum_comp (τ i) fun t => x (finSigmaFinEquiv ⟨i, t⟩)
  rw [charge, ← pairSum_finCongr c (Equiv.sum_comp σ m), pairSum_blocks c (fun j => m (σ j)),
    pairSum_blocks c m x]
  simp only [Function.comp_apply, blockSlotMap_apply, h']
  rw [Equiv.sum_comp σ fun i => pairSum c fun t => x (finSigmaFinEquiv ⟨i, τ i t⟩)]
  simp only [charge, Finset.sum_sub_distrib, Function.comp_def]
  abel

end ComplementaryLemmas.CrossingCharge
