/-
Points of the box in fundamental coordinates and as traceless diagonal matrices.
-/
import Canon.Bridge.Proofs.QuantumLie.LevelFoldingTypeA
import Canon.Lemmas.LieSuper.SlTrace.Series
import Canon.Lemmas.WRT.GaussianShift.CartanBox

/-!
# The coordinates of the box

A weight of `sl_(m+1)` with fundamental coordinates `z` is the traceless vector whose successive
differences are `z`. The point `ρ + ∑ a_j h_j` has the coordinates `t = a + 1 / 2`. In increasing
order of the entries a dominant weight `n` plus `ρ` is `ν + SlTrace.rhoVector` with `ν` increasing
by the reversed coordinates of `n`.

## Main results

* `MvPolynomial.cartanCombination_sub_succ_box`
* `MvPolynomial.eq_of_sum_eq_of_sub_succ_eq`, `MvPolynomial.exists_cartanCoordinates`
* `MvPolynomial.exists_increasing_of_sub_succ`
-/

noncomputable section

open Finset Matrix Canon.CartanDatum

namespace MvPolynomial

variable {m : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The vectors `h_j` are traceless. -/
theorem sum_cartanVector (j : Fin (m + 1 - 1)) : ∑ i : Fin (m + 1), cartanVector K i j = 0 := by
  have hj := j.isLt
  set f : ℕ → K := fun i =>
    if i ≤ j then 1 else if i = j + 1 then -((j : ℕ) + 1) else 0
  rw [show ∑ i : Fin (m + 1), cartanVector K i j = ∑ i ∈ range (m + 1), f i from
      Fin.sum_univ_eq_sum_range f _, ← sum_range_add_sum_Ico _ (show (j : ℕ) + 2 ≤ m + 1 by omega),
    sum_range_succ, sum_congr rfl fun i hi => show f i = 1 by
      have := mem_range.1 hi
      simp only [f, show i ≤ (j : ℕ) by omega, if_true],
    sum_eq_zero (s := Ico _ _) fun i hi => by
      have := (mem_Ico.1 hi).1
      simp only [f, show ¬ i ≤ (j : ℕ) by omega, show i ≠ (j : ℕ) + 1 by omega, if_false],
    sum_const, card_range, nsmul_eq_mul, mul_one, add_zero]
  simp [f]

omit [CharZero K] in
/-- A combination of the vectors `h_j` is traceless. -/
theorem sum_cartanCombination (t : Fin (m + 1 - 1) → K) :
    ∑ i : Fin (m + 1), ∑ j, t j * cartanVector K i j = 0 := by
  rw [sum_comm]
  simp [← mul_sum, sum_cartanVector]

/-- **The successive differences at the point `t = a + 1 / 2`** are the fundamental coordinates of
`ρ + ∑ a_j h_j`. -/
theorem cartanCombination_sub_succ_box (a : Fin m → ℤ) (i : Fin m) :
    (∑ j : Fin m, ((a j : K) + 2⁻¹) * cartanVector K i.castSucc j) -
        ∑ j : Fin m, ((a j : K) + 2⁻¹) * cartanVector K i.succ j =
      ((((typeA m).weylVector + (typeA m).weightLattice.rootHom
        (Finsupp.equivFunOnFinite.symm (TypeA.boxMatrix m *ᵥ a))) i : ℤ) : K) := by
  have h := sum_cartanVector_mul_sub_succ (K := K) (n := m + 1) i fun j : Fin m => (a j : K) + 2⁻¹
  refine h.trans ?_
  rw [Pi.add_apply, TypeA.rootHom_boxMatrix_apply]
  show _ = (((1 : ℤ) + _ : ℤ) : K)
  by_cases h0 : (i : ℕ) = 0
  · rw [dif_pos h0, dif_neg (by omega)]
    push_cast
    rw [show ((i : ℕ) : K) = 0 by rw [h0, Nat.cast_zero]]
    ring
  · rw [dif_neg h0, dif_pos (Nat.pos_of_ne_zero h0)]
    push_cast
    ring

/-- Vectors with the same sum and the same successive differences are equal. -/
theorem eq_of_sum_eq_of_sub_succ_eq {μ ν : Fin (m + 1) → K} (hsum : ∑ i, μ i = ∑ i, ν i)
    (h : ∀ i : Fin m, μ i.castSucc - μ i.succ = ν i.castSucc - ν i.succ) : μ = ν := by
  have hc : ∀ i, μ i - ν i = μ 0 - ν 0 := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← ih]; linear_combination -(h i)
  have h0 : ((m + 1 : ℕ) : K) * (μ 0 - ν 0) = 0 := by
    rw [← sub_eq_zero.2 hsum, ← sum_sub_distrib, sum_congr rfl fun i _ => hc i, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_eq_zero, Nat.cast_eq_zero] at h0
  funext i
  exact sub_eq_zero.1 ((hc i).trans (h0.resolve_left (by omega)))

/-- **Every list of differences is that of one combination of the vectors `h_j`.** -/
theorem exists_cartanCoordinates (z : Fin m → K) :
    ∃ t : Fin m → K, ∀ i : Fin m, (∑ j : Fin m, t j * cartanVector K i.castSucc j) -
      ∑ j : Fin m, t j * cartanVector K i.succ j = z i := by
  set μ : Fin (m + 1) → K :=
    fun k => ∑ l : Fin m, if (k : ℕ) ≤ l then z l else 0 with hμ
  refine ⟨fun j : Fin m => ∑ k : Fin (m + 1), cartanDual K k j * μ k, fun i => ?_⟩
  have hval : ∀ l : Fin (m + 1),
      ∑ j : Fin m, (∑ k : Fin (m + 1), cartanDual K k j * μ k) * cartanVector K l j =
      μ l - (∑ k, μ k) / (m + 1 : ℕ) := fun l => by
    simp only [sum_mul]
    rw [sum_comm, sum_congr rfl fun k _ => show
      ∑ j : Fin m, cartanDual K (k : Fin (m + 1)) j * μ k * cartanVector K l j =
        μ k * ((if k = l then 1 else 0) - ((m + 1 : ℕ) : K)⁻¹) by
      rw [← sum_cartanDual_mul, mul_sum]
      exact sum_congr rfl fun j _ => by ring]
    simp [mul_sub, sum_sub_distrib, ← sum_mul, div_eq_mul_inv]
  rw [hval, hval, sub_sub_sub_cancel_right, hμ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro l _ hl
    have hl' : (l : ℕ) ≠ i := fun e => hl (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hl' with h | h
    · simp [show ¬ (i : ℕ) ≤ l by omega, show ¬ (i : ℕ) + 1 ≤ l by omega]
    · simp [show (i : ℕ) ≤ l by omega, show (i : ℕ) + 1 ≤ l by omega]
  · simp

/-- **A dominant weight plus `ρ` in increasing order**: for a traceless vector whose successive
differences are those of `n + ρ`, reversing the entries and taking `SlTrace.rhoVector` away gives
a traceless vector increasing by the reversed coordinates of `n`. -/
theorem exists_increasing_of_sub_succ {μ : Fin (m + 1) → ℂ} (hsum : ∑ i, μ i = 0) {w : Fin m → ℕ}
    (h : ∀ i : Fin m, μ i.castSucc - μ i.succ = (w i : ℂ) + 1) :
    ∃ ν : Fin (m + 1) → ℂ, (∀ i, μ i = ν i.rev + SlTrace.rhoVector (m + 1) i.rev) ∧ ∑ i, ν i = 0 ∧
      (∀ i : Fin m, ν i.succ - ν i.castSucc = w i.rev) ∧
        ∀ a b, a ≤ b → ∃ k : ℕ, ν b - ν a = k := by
  set ν : Fin (m + 1) → ℂ := fun i => μ i.rev - SlTrace.rhoVector (m + 1) i
  have hrho : ∑ i : Fin (m + 1), SlTrace.rhoVector (m + 1) i = (0 : ℂ) := by
    have hs : ∀ k : ℕ, ∑ i ∈ range k, ((i : ℂ)) = (k : ℂ) * ((k : ℂ) - 1) / 2 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
    simp only [SlTrace.rhoVector, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)), hs]
    push_cast
    ring
  have hstep : ∀ i : Fin m, ν i.succ - ν i.castSucc = w i.rev := fun i => by
    have h' := h i.rev
    simp only [ν, Fin.rev_succ, Fin.rev_castSucc, SlTrace.rhoVector, Fin.val_succ,
      Fin.val_castSucc]
    push_cast
    linear_combination h'
  refine ⟨ν, fun i => by simp [ν], ?_, hstep, ?_⟩
  · rw [show (∑ i, ν i) = (∑ i : Fin (m + 1), μ i.rev) - ∑ i, SlTrace.rhoVector (m + 1) i from
      sum_sub_distrib .., hrho, sub_zero]
    exact (Equiv.sum_comp Fin.revPerm μ).trans hsum
  · intro a b
    induction b using Fin.induction with
    | zero => intro hab; exact ⟨0, by rw [Fin.le_zero_iff.1 hab]; simp⟩
    | succ b ih =>
      intro hab
      rcases hab.lt_or_eq with hlt | rfl
      · obtain ⟨k, hk⟩ := ih (Fin.le_castSucc_iff.2 hlt)
        exact ⟨k + w b.rev, by push_cast; linear_combination hstep b + hk⟩
      · exact ⟨0, by simp⟩

end MvPolynomial

end
