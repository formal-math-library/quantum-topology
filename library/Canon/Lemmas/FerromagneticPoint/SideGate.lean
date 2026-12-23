/-
The error at a gate in the left side of a box.
-/
import Canon.Lemmas.FerromagneticPoint.BalancedGate
import Canon.Lemmas.FerromagneticPoint.ColumnSides
import Canon.Lemmas.FerromagneticPoint.LongBoxes

/-!
# A balanced gate in the side of a box

At a record scale a balanced gate in the left side of a box leaves open whether the upper part of
this side, together with the upper side, has the same sign as the lower part with the lower side.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_noiseMean_balancedGate_sides`: the error of the best guess.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- A box at any place tells no more than one at the origin, turned by a right angle. -/
theorem rectTells_of_column {L : ℕ} [NeZero L] {q ε : ℝ} {a b x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ + b = x₂)
    (hy : y₁ + a = y₂) (hx₂ : x₂ < L) (hy₂ : y₂ < L)
    (h : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ y₂) (box L x₁ x₂ y₁ y₁)
      (box L x₁ x₂ y₂ y₂) ε) : RectTells L q a b ε := by
  have h1 : ∀ v ∈ box L x₁ x₂ y₁ y₂, (v.1 - (x₁ : ZMod L)).val = v.1.val - x₁ ∧
      (v.2 - (y₁ : ZMod L)).val = v.2.val - y₁ := fun v hv => by
    rw [mem_box] at hv
    have h2 : ((x₁ : ZMod L)).val = x₁ := ZMod.val_natCast_of_lt (by omega)
    have h3 : ((y₁ : ZMod L)).val = y₁ := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(ZMod.val_sub ?_).trans (by rw [h2]), (ZMod.val_sub ?_).trans (by rw [h3])⟩
    · rw [h2]; exact hv.1.1
    · rw [h3]; exact hv.2.1
  have h4 := h.add (W' := box L 0 b 0 a) (A' := box L 0 b 0 0) (B' := box L 0 b a a)
    (-(x₁ : ZMod L), -(y₁ : ZMod L)) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · exact h4.swap (fun v hv => ⟨hv.2, hv.1⟩) (fun v hv => ⟨hv.2, hv.1⟩) fun v hv => ⟨hv.2, hv.1⟩
  all_goals
    have h5 := h1 v (by rw [mem_box] at hv ⊢; omega)
    rw [mem_box] at hv ⊢
    simp only [Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg, h5]
    omega

/-- **The error at a gate in the left side of a box**, at a record scale. -/
theorem exists_le_noiseMean_balancedGate_sides {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000))
    {K : ℕ} (hK : 2 ≤ K) {B C : ℝ} (hB : 1 ≤ B) (hBK : B < K ^ 2) (J : ℕ) (hJ : 128 ≤ K ^ J) :
    ∃ c > 0, ∃ k₀, ∀ k ≥ k₀, ∀ (L' N : ℕ) [NeZero L'] (ψ : ℕ → ℝ), K ^ (k + J) ≤ N →
      2 * N + 3 ≤ L' → ∀ n : ℕ → ZMod 2 → ℝ,
      (∀ j a, n j a = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C
        (typeSign a • ψ) j) →
      0 < n (k + J) 0 * n (k + J) 1 →
      (∀ j ≤ k + J, n j 0 * n j 1 ≤ B ^ (k + J - j) * (n (k + J) 0 * n (k + J) 1)) →
      ∀ (L : ℕ) [NeZero L] (x₁ x₂ y₁ y₂ j : ℕ) (Q : ZMod L × ZMod L × Fin 2 → ℝ),
        x₁ + N + 2 ≤ L → N ≤ j + 1 → j + N + 3 ≤ L → x₁ + K ^ k ≤ x₂ → x₂ ≤ x₁ + 16 * K ^ k →
        y₁ + 2 * K ^ k ≤ j → j + 2 * K ^ k + 1 ≤ y₂ → y₂ ≤ y₁ + 16 * K ^ k →
        0 < Q (gapBond L x₁ j) ∧ Q (gapBond L x₁ j) < 1 →
        (1 - Q (gapBond L x₁ j)) * n k 0 = Q (gapBond L x₁ j) * n k 1 →
        (∀ e ∈ rightDisc L x₁ j (K ^ k), Q e = p) →
        (∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), e ≠ gapBond L x₁ j →
          e ∉ rightDisc L x₁ j (K ^ k) → Q e = q) →
        (∀ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), Q e = 1 / 2) →
        c * noiseMean Q ((balancedGate L x₁ j p (radii K) C ψ k).indicator 1) ≤
          noiseMean Q fun t => (balancedGate L x₁ j p (radii K) C ψ k).indicator 1 t *
            setError (edgeFaces L) Q (box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁)
              (box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ x₂ y₂ y₂) t := by
  obtain ⟨p₁, hpp₁, hp₁⟩ := exists_between hpq
  obtain ⟨ε, hε, n₀, hrect⟩ :=
    exists_forall_not_rectTells hp hpp₁ (hp₁.trans hq) h hK (C := C) (zero_lt_one.trans_le hB) hBK
      (K ^ J)
  obtain ⟨c, hc, hside⟩ := exists_le_noiseMean_mul_setError_sides hp hpp₁ hp₁ hq
    (c := (2 * (B ^ J) ^ 2 * exp (2 * C))⁻¹) (by positivity) hε
  refine ⟨c, hc, max n₀ 1, ?_⟩
  intro k hk L' N _ ψ hN hL' n hn hn₀ hrec L _ x₁ x₂ y₁ y₂ j Q hi hj hj' hx hx' hy₁ hy₂ hyy hQ₀ hr
    hQd hQW hQout
  have hk0 : k ≠ 0 := by have := (le_max_right n₀ 1).trans hk; omega
  have hs : radii K k = K ^ k := if_neg hk0
  have hs' : radii K (k + J) = K ^ (k + J) := if_neg (by omega)
  have hKk : 1 ≤ K ^ k := Nat.one_le_pow _ _ (by omega)
  have hKJ : 128 * K ^ k ≤ K ^ (k + J) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hJ
  have hn' : ∀ j, n j 0 = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C ψ j ∧
      n j 1 = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C (-ψ) j := fun j => by
    rw [hn, hn]
    simp [typeSign]
  set g := gapBond L x₁ j with hg
  set P : ZMod L × ZMod L × Fin 2 → ℝ := fun e => if e = g then Q g else
    if e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) then p else 1 / 2 with hP
  have hmono : Monotone (radii K) := radii_mono (by omega)
  have hBJ : 0 < B ^ J := pow_pos (by linarith) J
  have h1 := le_noiseMean_balancedGate_box (L := L) (L' := L') (i := x₁) (j := j) (k := k)
    (n := k + J) (N := N) (q := p) (C := C) (s := radii K) (ψ := ψ) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (r := Q g) (P := P) ⟨hp, by linarith⟩ hQ₀ hmono rfl (Nat.le_add_right k J) (by omega)
    (by omega) hL' hi hj hj' hBJ (by rw [← (hn' _).1, ← (hn' _).2]; exact hn₀)
    (by
      have h2 := hrec k (Nat.le_add_right k J)
      rwa [Nat.add_sub_cancel_left, (hn' _).1, (hn' _).2, (hn' _).1, (hn' _).2] at h2)
    (by rw [← (hn' _).1, ← (hn' _).2]; exact hr) (by omega) (by omega) (by omega) fun e => rfl
  have hgL : x₁ < L ∧ j + 1 < L := by omega
  have hdisc : ∀ e ∈ rightDisc L x₁ j (K ^ k), e ≠ g := fun e he h =>
    gapBond_notMem_rightDisc hgL.1 _ (h ▸ he)
  have hdisc' : insert g (rightDisc L x₁ j (K ^ k)) ⊆ inside (edgeFaces L)
      (box L x₁ x₂ (j - K ^ k + 1) (j + 1 + K ^ k - 1)) := by
    rintro e (rfl | he)
    · exact gapBond_mem_inside hgL.1 hgL.2 (by omega) (by omega)
    · exact inside_mono (fun v hv => by rw [mem_box] at *; omega) he.1
  have hW : insert g (rightDisc L x₁ j (K ^ k)) ⊆ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) :=
    hdisc'.trans (inside_mono fun v hv => by rw [mem_box] at *; omega)
  have hval : ∀ m, m < L → ((m : ℕ) : ZMod L).val = m := fun m hm => ZMod.val_natCast_of_lt hm
  refine hside L x₁ x₂ y₁ y₂ (j - K ^ k) j (j + 1 + K ^ k) (insert g (rightDisc L x₁ j (K ^ k))) P Q
    ((balancedGate L x₁ j p (radii K) C ψ k).indicator 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (fun e => ?_) ?_ (fun e he he' => ?_)
    (fun e he => ?_) hdisc' ?_ (fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    (fun t t' ht => ?_) (fun t σ α β hα hβ => ?_) (fun ht => ?_) (fun ht => ?_) h1
  · simp only [hP]
    split_ifs
    exacts [hQ₀, ⟨hp, by linarith⟩, by norm_num]
  · rintro e (rfl | he)
    · exact (if_pos rfl).symm
    · exact (hQd e he).trans ((if_neg (hdisc e he)).trans (if_pos (hW (.inr he)))).symm
  · exact ⟨(if_neg fun h => he' (.inl h)).trans (if_pos he), hQW e he (fun h => he' (.inl h))
      fun h => he' (.inr h)⟩
  · exact ⟨(if_neg fun h => he (hW (.inl h))).trans (if_neg he), hQout e he⟩
  · rintro e (rfl | he)
    · have h2 := hval x₁ hgL.1
      have h3 := hval (j + 1) hgL.2
      have h4 := hval j (by omega)
      simp only [hg, inside, Set.mem_ofPred_eq, edgeFaces_gapBond, mem_box]
      omega
    · refine ⟨fun h => he.2 ?_, fun h => he.2 ?_⟩ <;>
      · obtain ⟨h2, h3⟩ := h
        rw [mem_box] at h2 h3
        simp only [inside, column, Set.mem_ofPred_eq]
        omega
  · simp only [Set.indicator, mem_balancedGate_congr (q := p) (C := C) (ψ := ψ) hmono (hs ▸ ht),
      Pi.one_apply]
  · have h2 := add_cut_mem_balancedGate (c := t) (σ := σ) (a := α) (b := β) (q := p) (C := C)
      (ψ := ψ) (k := k) hmono hgL.1 hgL.2 (by omega) fun v hv => ?_
    · simp only [Set.indicator, h2, Pi.one_apply]
    · rw [hs, mem_box] at hv
      split_ifs with h3
      · exact hα v (by rw [mem_box]; omega)
      · exact hβ v (by rw [mem_box]; omega)
  · refine hrect (k + J) (by omega) L' N ψ hN hL' (fun j => n j 0 * n j 1)
      (fun j => by rw [(hn' j).1, (hn' j).2]) hn₀ hrec L (j - K ^ k - y₁) (x₂ - x₁) (by omega)
      (by omega) ?_ (by omega) (rectTells_of_column (by omega) (by omega) (by omega) (by omega)
        ht.symm)
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · refine hrect (k + J) (by omega) L' N ψ hN hL' (fun j => n j 0 * n j 1)
      (fun j => by rw [(hn' j).1, (hn' j).2]) hn₀ hrec L (y₂ - (j + 1 + K ^ k)) (x₂ - x₁) (by omega)
      (by omega) ?_ (by omega) (rectTells_of_column (by omega) (by omega) (by omega) (by omega) ht)
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)

end AdditionalLemmas.RandomBond
