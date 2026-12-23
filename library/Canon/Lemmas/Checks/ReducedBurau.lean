/-
The reduced Burau representation is irreducible.
-/
import Canon.Lemmas.Burau.Rep
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The reduced Burau representation is irreducible

Let `t` be an element of a field with `1 + t + ⋯ + t ^ (m - 1) ≠ 0`, for instance the variable of
the field of rational functions.  Then a subspace that the reduced Burau matrices of all braids on
`m` strands preserve is zero or everything.

See more: Birman–Brendle, *Braids: a survey*, p. 46.

## Main results

* `Checks.ReducedBurau.eq_bot_or_eq_top`.
-/

namespace Checks.ReducedBurau

open Burau LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The difference of the reduced matrix of a generator and the identity has one column, with the
entries `-t`, `-1 - t` and `-1`. -/
def column (t : K) (i : Fin n) : Fin n → K := fun k =>
  if k.val + 1 = i.val then -t else if k = i then -t - 1 else if k.val = i.val + 1 then -1 else 0

/-- A functional that vanishes on all these columns is zero. -/
theorem eq_zero_of_column {t : K} (ht : ∑ k ∈ Finset.range (n + 1), t ^ k ≠ 0)
    {f : (Fin n → K) →ₗ[K] K} (hf : ∀ i, f (column t i) = 0) : f = 0 := by
  set g : ℕ → K := fun k => if h : k < n then f (Pi.single ⟨k, h⟩ 1) else 0
  have hg (k : Fin n) : g k = f (Pi.single k 1) := dif_pos k.2
  have hn : g n = 0 := dif_neg (lt_irrefl n)
  have hstep : ∀ i < n, t * (if i = 0 then 0 else g (i - 1)) + (t + 1) * g i + g (i + 1) = 0 := by
    intro i hi
    have h : f (column t ⟨i, hi⟩) = ∑ k ∈ Finset.range n, ((if k + 1 = i then -t else 0) +
        (if k = i then -t - 1 else 0) + if k = i + 1 then -1 else 0) * g k := by
      rw [f.pi_apply_eq_sum_univ, Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg, smul_eq_mul]
      congr 1
      · simp only [column, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · exact congrArg f (funext fun j => by simp [Pi.single_apply, eq_comm])
    rw [hf] at h
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range, hi, if_true] at h
    have h1 : (if i + 1 < n then -1 * g (i + 1) else 0) = -g (i + 1) := by
      split_ifs with hi'
      · ring
      · rw [show i + 1 = n by omega, hn, neg_zero]
    rw [h1] at h
    rcases i with _ | i
    · simp at h ⊢
      linear_combination h
    · simp [Finset.sum_ite_eq', Nat.lt_of_succ_lt hi] at h ⊢
      linear_combination h
  have hall : ∀ i ≤ n, g i = (-1) ^ i * (∑ k ∈ Finset.range (i + 1), t ^ k) * g 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i with
      | 0 => simp
      | 1 =>
        have := hstep 0 (by omega)
        simp [Finset.sum_range_succ] at this ⊢
        linear_combination this
      | i + 2 =>
        have h := hstep (i + 1) (by omega)
        rw [if_neg i.succ_ne_zero, Nat.add_sub_cancel, ih i (by omega) (by omega),
          ih (i + 1) (by omega) (by omega)] at h
        simp only [Finset.sum_range_succ _ (i + 2), Finset.sum_range_succ _ (i + 1),
          pow_succ] at h ⊢
        linear_combination h
  have h0 : g 0 = 0 := by
    have h := hall n le_rfl
    rw [hn, eq_comm, mul_eq_zero, mul_eq_zero] at h
    exact h.resolve_left (not_or_intro (by simp) ht)
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  have h := hall k k.2.le
  rw [h0, mul_zero, hg] at h
  simpa using h

/-- **The reduced Burau representation is irreducible** where `1 + t + ⋯ + t ^ (m - 1)` is not
zero. -/
theorem eq_bot_or_eq_top {m : ℕ} (φ : LaurentPolynomial ℤ →+* K)
    (hφ : ∑ k ∈ Finset.range m, φ (T 1) ^ k ≠ 0) {W : Submodule K (Fin (m - 1) → K)}
    (hW : ∀ β : Braid.BraidGroup m, ∀ v ∈ W, ((reducedBurau m β).val.map φ).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  set t := φ (T 1)
  have ht : t ≠ 0 := ((isUnit_T (R := ℤ) 1).map φ).ne_zero
  have hmul (i : Fin (m - 1)) (v : Fin (m - 1) → K) :
      ((reducedBurau m (.σ i)).val.map φ).mulVec v = v + v i • column t i := by
    have h : (reducedBurau m (.σ i)).val.map φ = reducedMat t i := by
      rw [reducedBurau_σ_val, reducedGeneratorMatrix_eq_reducedMat]
      ext k l
      simp only [reducedMat, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp [t]
    rw [h]
    funext k
    rw [reducedMat_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, column]
    by_cases hk : k = i
    · rw [if_pos hk, if_neg (by omega), if_pos hk, if_neg (by omega), if_pos hk, hk]
      ring
    · rw [if_neg hk, if_neg hk, if_neg hk, mul_comm]
  have hcol (i : Fin (m - 1)) (v) (hv : v ∈ W) (hi : v i ≠ 0) : column t i ∈ W := by
    have h := W.sub_mem (hW (.σ i) v hv) hv
    rw [hmul, add_sub_cancel_left] at h
    exact (W.smul_mem_iff hi).1 h
  by_contra! h
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 h.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have hi' := hcol i v hv hi
  have hup : ∀ j, i.val ≤ j → ∀ h : j < m - 1, column t ⟨j, h⟩ ∈ W := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hi'
    | succ j _ ih => exact fun h => hcol _ _ (ih (by omega)) (by
        simp [column, show j + 1 + 1 ≠ j by omega])
  have hdown : ∀ d j, j + d = i.val → ∀ h : j < m - 1, column t ⟨j, h⟩ ∈ W := fun d => by
    induction d with
    | zero => exact fun j hj h => hup j (by omega) h
    | succ d ih =>
      exact fun j hj h => hcol _ _ (ih (j + 1) (by omega) (by omega)) (by simpa [column] using ht)
  have hall (j) : column t j ∈ W := (le_total i.val j.val).elim (fun h => hup j h j.2) fun h =>
    hdown (i - j) j (by omega) j.2
  obtain ⟨f, hf, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h.2)
  refine hf (eq_zero_of_column (t := t) ?_ fun j => hle (hall j))
  rwa [Nat.sub_add_cancel (by have := i.2; omega)]

end Checks.ReducedBurau
