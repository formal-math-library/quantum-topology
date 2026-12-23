import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.BlockSign

/-!
# Blocks of blocks

The places of blocks of blocks stand in one row, in the lexicographic order.
-/

open Finset

namespace ComplementaryLemmas

variable {r : ℕ} {s : Fin r → ℕ} {M : Type*}

/-- The places of the blocks stand in the lexicographic order. -/
theorem finSigmaFinEquiv_lt_iff (p q : Σ i, Fin (s i)) :
    finSigmaFinEquiv p < finSigmaFinEquiv q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ (p.2 : ℕ) < q.2 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  dsimp only
  have ha := a.2
  have hb := b.2
  rcases lt_trichotomy i j with h | rfl | h
  · have := placesBefore_mono s h
    simp only [h, true_or, iff_true]
    omega
  · simp
  · have := placesBefore_mono s h
    simp only [h.not_gt, h.ne', false_and, or_false, iff_false]
    omega

/-- A sum over a row of blocks. -/
theorem sum_row [AddCommMonoid M] (f : ∀ i, Fin (s i) → M) :
    ∑ q : Fin (∑ i, s i), f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 =
      ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_sigma' f]
  exact finSigmaFinEquiv.symm.sum_comp fun p : Σ i, Fin (s i) => f p.1 p.2

/-- A sum over the places of a row of blocks before a given one. -/
theorem sum_row_lt [AddCommMonoid M] (f : ∀ i, Fin (s i) → M) (i : Fin r) (j : Fin (s i)) :
    (∑ q : Fin (∑ i, s i), if q < finSigmaFinEquiv ⟨i, j⟩ then
      f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 else 0) =
        (∑ i', if i' < i then ∑ j', f i' j' else 0) + ∑ j', if j' < j then f i j' else 0 := by
  let g (i' : Fin r) (j' : Fin (s i')) : M :=
    if i' < i ∨ i' = i ∧ (j' : ℕ) < j then f i' j' else 0
  have h (q : Fin (∑ i, s i)) : (if q < finSigmaFinEquiv ⟨i, j⟩ then
      f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 else 0) =
      g (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 := by
    have := finSigmaFinEquiv_lt_iff (finSigmaFinEquiv.symm q) ⟨i, j⟩
    rw [Equiv.apply_symm_apply] at this
    simp only [this, g]
  have h' (i' : Fin r) : ∑ j', g i' j' = (if i' < i then ∑ j', f i' j' else 0) +
      if i' = i then ∑ j' : Fin (s i'), if (j' : ℕ) < j then f i' j' else 0 else 0 := by
    rcases lt_trichotomy i' i with h | rfl | h
    · simp [g, h, h.ne]
    · simp [g]
    · simp [g, h.ne', h.not_gt]
  rw [sum_congr rfl fun q _ => h q, sum_row g, sum_congr rfl fun i' _ => h' i', sum_add_distrib,
    sum_ite_eq' univ i, if_pos (mem_univ i)]
  rfl

/-- The places of blocks of blocks are those of one row of blocks. -/
theorem finSigmaFinEquiv_row (d : ∀ i, Fin (s i) → ℕ) (q : Fin (∑ i, s i))
    (a : Fin (d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)) :
    (finSigmaFinEquiv (n := fun q => d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)
      ⟨q, a⟩ : ℕ) = finSigmaFinEquiv (n := fun i => ∑ j, d i j)
        ⟨(finSigmaFinEquiv.symm q).1, finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm q).2, a⟩⟩ := by
  rw [finSigmaFinEquiv_val, finSigmaFinEquiv_val, finSigmaFinEquiv_val, ← Nat.add_assoc]
  congr 1
  refine Eq.trans ?_ (sum_row_lt d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)
  rw [Sigma.eta, Equiv.apply_symm_apply]
  rfl

/-- The pairs of a row of blocks: those of different blocks, and those of one block. -/
theorem sum_sum_row_lt (d k : ∀ i, Fin (s i) → ℤ) :
    (∑ p : Fin (∑ i, s i), ∑ q, if p < q then
      d (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 *
        k (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 else 0) =
      (∑ i, ∑ i', if i < i' then (∑ j, d i j) * ∑ j, k i' j else 0) +
        ∑ i, ∑ j, ∑ j', if j < j' then d i j * k i j' else 0 := by
  have h (q : Fin (∑ i, s i)) : (∑ p : Fin (∑ i, s i), if p < q then
      d (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 *
        k (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 else 0) =
      (fun i j => ((∑ i', if i' < i then ∑ j', d i' j' else 0) +
        ∑ j', if j' < j then d i j' else 0) * k i j) (finSigmaFinEquiv.symm q).1
          (finSigmaFinEquiv.symm q).2 := by
    dsimp only
    rw [← sum_row_lt d, Sigma.eta, Equiv.apply_symm_apply, sum_mul]
    exact sum_congr rfl fun p _ => by rw [ite_mul, zero_mul]
  rw [sum_comm, sum_congr rfl fun q _ => h q, sum_row fun i j =>
    ((∑ i', if i' < i then ∑ j', d i' j' else 0) + ∑ j', if j' < j then d i j' else 0) * k i j]
  simp only [add_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm (f := fun i i' => if i < i' then (∑ j, d i j) * ∑ j, k i' j else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, sum_mul]
    exact sum_congr rfl fun i' _ => by rw [ite_mul, zero_mul]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (f := fun j j' => if j < j' then d i j * k i j' else 0)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j' _ => by rw [ite_mul, zero_mul]

end ComplementaryLemmas
