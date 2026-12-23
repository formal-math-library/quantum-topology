/-
Weighted sums of exponents dominated by a partition.
-/
import Canon.DAHA.TypeA.Macdonald

/-!
# Dominance

An exponent dominated by a partition pairs with decreasing weights at most as the partition does,
and for weights that drop wherever its rows drop only the partition itself attains the bound.

## Main results

* `DAHA.TypeA.sum_mul_le_of_isDominated`.
* `DAHA.TypeA.eq_partitionExponent_of_sum_eq`.
-/

noncomputable section

namespace DAHA.TypeA

/-- Summation by parts. -/
theorem sum_mul_eq_sum_prefix (w d : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), w j * d j =
      ∑ k ∈ Finset.range m, (w k - w (k + 1)) * ∑ j ∈ Finset.range (k + 1), d j +
        w m * ∑ j ∈ Finset.range (m + 1), d j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), ih,
      Finset.sum_range_succ (fun k => (w k - w (k + 1)) * ∑ j ∈ Finset.range (k + 1), d j) m,
      Finset.sum_range_succ d (m + 1)]
    ring

variable {n : ℕ} {a : Exponent n} {ν : YoungDiagram}

/-- The row lengths minus the entries of an exponent. -/
def dominanceDefect (ν : YoungDiagram) (a : Exponent n) (j : ℕ) : ℤ :=
  (ν.rowLen j : ℤ) - if h : j < n + 1 then a ⟨j, h⟩ else 0

/-- The prefixes of the defect of a dominated exponent are nonnegative, and the last is zero. -/
theorem sum_dominanceDefect (ha : IsDominated a ν) :
    (∀ k ≤ n + 1, 0 ≤ ∑ j ∈ Finset.range k, dominanceDefect ν a j) ∧
      ∑ j ∈ Finset.range (n + 1), dominanceDefect ν a j = 0 := by
  have hsum : ∀ k, ∀ hk : k ≤ n + 1, ∑ j ∈ Finset.range k, dominanceDefect ν a j =
      partialSum ν k - ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk), a j := by
    intro k hk
    rw [Finset.sum_map, Finset.sum_range, partialSum, Finset.sum_range,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dominanceDefect, dif_pos (lt_of_lt_of_le j.2 hk)]
    rfl
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum k hk, sub_nonneg]
    simpa using ha.1 (Finset.univ.map (Fin.castLEEmb hk))
  · rw [hsum _ le_rfl, ← ha.2, sub_eq_zero, Finset.sum_map]
    rfl

/-- The defect of the pairing is a sum over the prefixes. -/
theorem sub_sum_mul_eq (ha : IsDominated a ν) (w : ℕ → ℤ) :
    ∑ j : Fin (n + 1), w j * (ν.rowLen j : ℤ) - ∑ j : Fin (n + 1), w j * a j =
      ∑ k ∈ Finset.range n,
        (w k - w (k + 1)) * ∑ j ∈ Finset.range (k + 1), dominanceDefect ν a j := by
  have h := sum_mul_eq_sum_prefix w (dominanceDefect ν a) n
  rw [(sum_dominanceDefect ha).2, mul_zero, add_zero] at h
  rw [← h, Finset.sum_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dominanceDefect, dif_pos j.2, mul_sub]

/-- **A dominated exponent pairs at most as the partition** with decreasing weights. -/
theorem sum_mul_le_of_isDominated (ha : IsDominated a ν) (w : ℕ → ℤ)
    (hw : ∀ k < n, w (k + 1) ≤ w k) :
    ∑ j : Fin (n + 1), w j * a j ≤ ∑ j : Fin (n + 1), w j * (ν.rowLen j : ℤ) := by
  rw [← sub_nonneg, sub_sum_mul_eq ha]
  exact Finset.sum_nonneg fun k hk => by
    rw [Finset.mem_range] at hk
    exact mul_nonneg (sub_nonneg.2 (hw k hk)) ((sum_dominanceDefect ha).1 _ (by omega))

/-- **Equality only at the partition** when the weights drop wherever its rows do. -/
theorem eq_partitionExponent_of_sum_eq (ha : IsDominated a ν) (w : ℕ → ℤ)
    (hw : ∀ k < n, w (k + 1) ≤ w k)
    (hw' : ∀ k < n, ν.rowLen (k + 1) < ν.rowLen k → w (k + 1) < w k)
    (h : ∑ j : Fin (n + 1), w j * a j = ∑ j : Fin (n + 1), w j * (ν.rowLen j : ℤ)) :
    a = partitionExponent n ν := by
  classical
  obtain ⟨h1, h2⟩ := sum_dominanceDefect ha
  set d := dominanceDefect ν a with hd
  have hz := sub_sum_mul_eq ha w
  rw [h, sub_self] at hz
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => by
    rw [Finset.mem_range] at hk
    exact mul_nonneg (sub_nonneg.2 (hw k hk)) (h1 _ (by omega))).1 hz.symm
  -- a prefix with one more entry in place of its last one bounds that entry
  have hle : ∀ k j, k ≤ j → j ≤ n → (∑ i ∈ Finset.range k, d i) = 0 →
      ν.rowLen j = ν.rowLen k → 0 ≤ d j := by
    intro k j hkj hjn hk hrow
    have hlt : ∀ i : Fin k, (i : ℕ) < n + 1 := fun i => by omega
    have hnot : (⟨j, by omega⟩ : Fin (n + 1)) ∉
        Finset.univ.map (Fin.castLEEmb (show k ≤ n + 1 by omega)) := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg Fin.val hi
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
      omega
    have hS := ha.1 (Finset.cons _ _ hnot)
    rw [Finset.card_cons, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_cons,
      Finset.sum_map, partialSum, Finset.sum_range_succ] at hS
    have hsum : ∑ i ∈ Finset.range k, d i =
        ∑ i ∈ Finset.range k, (ν.rowLen i : ℤ) - ∑ i : Fin k, a ⟨i, hlt i⟩ := by
      rw [Finset.sum_range, Finset.sum_range, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hd, dominanceDefect, dif_pos (hlt i)]
    rw [hd, dominanceDefect, dif_pos (by omega), hrow]
    have e : ∀ i : Fin k, a (Fin.castLEEmb (show k ≤ n + 1 by omega) i) = a ⟨i, hlt i⟩ :=
      fun i => rfl
    simp only [e] at hS
    linarith
  have hpre : ∀ k ≤ n + 1, ∑ j ∈ Finset.range k, d j = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h0 := ih (by omega)
      -- the next drop of the rows, where the prefix vanishes
      have hex : ∃ l, k ≤ l ∧ (l = n ∨ l < n ∧ ν.rowLen (l + 1) < ν.rowLen l) :=
        ⟨n, by omega, Or.inl rfl⟩
      obtain ⟨hkl, hl⟩ := Nat.find_spec hex
      have hrow : ∀ j, k ≤ j → j ≤ Nat.find hex → ν.rowLen j = ν.rowLen k := by
        intro j hkj
        induction j, hkj using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ j hkj ihj =>
          intro hj
          have hmin : ¬ (k ≤ j ∧ (j = n ∨ j < n ∧ ν.rowLen (j + 1) < ν.rowLen j)) :=
            Nat.find_min hex (by omega)
          have := ν.rowLen_anti j (j + 1) (Nat.le_succ j)
          have := ihj (by omega)
          have hjn : j < n := by rcases hl with e | e <;> omega
          by_contra hne
          exact hmin ⟨hkj, Or.inr ⟨hjn, by omega⟩⟩
      have hend : ∑ j ∈ Finset.range (Nat.find hex + 1), d j = 0 := by
        rcases hl with e | ⟨hn, hdrop⟩
        · rw [e]; exact h2
        · exact (mul_eq_zero.1 (hterm _ (Finset.mem_range.2 hn))).resolve_left
            (sub_ne_zero.2 (hw' _ hn hdrop).ne')
      rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ Nat.find hex + 1 by omega), h0, zero_add]
        at hend
      have hnn : ∀ j ∈ Finset.Ico k (Nat.find hex + 1), 0 ≤ d j := fun j hj => by
        rw [Finset.mem_Ico] at hj
        refine hle k j hj.1 ?_ h0 (hrow j hj.1 (by omega))
        rcases hl with e | e <;> omega
      rw [Finset.sum_range_succ, h0, zero_add]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hend k (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  funext j
  have e1 := hpre j (by omega)
  have e2 := hpre (j + 1) (by omega)
  rw [Finset.sum_range_succ, e1, zero_add, hd, dominanceDefect, dif_pos j.2] at e2
  rw [partitionExponent]
  linear_combination -e2

end DAHA.TypeA
