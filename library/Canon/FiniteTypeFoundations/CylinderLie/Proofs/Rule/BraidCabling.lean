/-
The doubled braid is the cable of the word.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandCable
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidDoubling

/-!
# The doubled braid is the cable of the word

A word of crossings in which the band that ends at the place `p` is a block of two is a word of
the braid with that strand doubled.  So a band going into a block of two passes a pure braid,
which becomes the doubled one.

## Main results

* `FiniteTypeFoundations.PureBraid.exists_word_doubled`: the word of the doubled braid.
* `FiniteTypeFoundations.PureBraid.exists_word_doubleAt`: for a pure braid, it is the cable.
-/

open Braid Braid.BraidGroup Braid.Combing
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- The sizes of `n` bands with a block of two at the place `q`. -/
private def twoAt (n q : ℕ) : List ℕ := (List.range n).map fun i => if i = q then 2 else 1

private theorem twoAt_zero (n : ℕ) : twoAt (n + 1) 0 = 2 :: List.replicate n 1 := by
  simp [twoAt, List.range_succ_eq_map, Function.comp_def]

private theorem twoAt_succ (n q : ℕ) : twoAt (n + 1) (q + 1) = 1 :: twoAt n q := by
  simp [twoAt, List.range_succ_eq_map, Function.comp_def]

private theorem twoAt_eq : ∀ l r : ℕ,
    twoAt (l + (r + 1)) l = List.replicate l 1 ++ 2 :: List.replicate r 1
  | 0, r => by rw [Nat.zero_add, twoAt_zero, List.replicate_zero, List.nil_append]
  | l + 1, r => by
    rw [show l + 1 + (r + 1) = l + (r + 1) + 1 by omega, twoAt_succ, twoAt_eq l r,
      List.replicate_succ, List.cons_append]

/-- A crossing carries the block along. -/
private theorem swapAt_twoAt : ∀ {k n q : ℕ}, k + 1 < n →
    swapAt k (twoAt n q) = twoAt n (natSwap k q)
  | 0, n + 2, q, _ => by
    rcases q with - | - | q
    · simp [twoAt_succ, twoAt_zero, natSwap, List.replicate_succ, swapAt]
    · simp [twoAt_succ, twoAt_zero, natSwap, List.replicate_succ, swapAt]
    · simp [twoAt_succ, natSwap, swapAt]
  | k + 1, n + 1, 0, h => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    have e : natSwap (k + 1) 0 = 0 := by simp [natSwap]
    rw [e, twoAt_zero]
    show 2 :: swapAt k (List.replicate (r + 2) 1) = _
    congr 1
    clear e
    induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      show 1 :: swapAt k (List.replicate (r' + 2) 1) = _
      rw [ih r' (by omega)]
      rfl
  | k + 1, n + 1, q + 1, h => by
    have e : natSwap (k + 1) (q + 1) = natSwap k q + 1 := by
      simp only [natSwap, Nat.add_right_cancel_iff]; split_ifs <;> rfl
    rw [e, twoAt_succ, twoAt_succ]
    show 1 :: swapAt k (twoAt n q) = _
    rw [swapAt_twoAt (by omega)]

/-- The crossings of one crossing with the block of two at the place `q` below it. -/
private theorem crossLift_twoAt (p : Bool) : ∀ {k n q : ℕ}, k + 1 < n →
    crossLift p k (twoAt n q) =
      if q = k then [(k + 1, p), (k, p)] else if q = k + 1 then [(k, p), (k + 1, p)]
      else if q < k then [(k + 1, p)] else [(k, p)]
  | 0, n + 2, q, _ => by
    rcases q with - | - | q
    · simp [twoAt_zero, List.replicate_succ, crossLift, blockWord, moveWord, shiftBy]
    · simp [twoAt_succ, twoAt_zero, crossLift, blockWord, moveWord, shiftBy, List.range_succ]
    · simp [twoAt_succ, crossLift, blockWord, moveWord, shiftBy]
  | k + 1, n + 1, 0, h => by
    rw [twoAt_zero]
    show shiftBy 2 (crossLift p k (List.replicate n 1)) = _
    have e : ∀ (k r : ℕ), k + 1 < r → crossLift p k (List.replicate r 1) = [(k, p)] := by
      intro k
      induction k with
      | zero =>
        intro r hr
        obtain ⟨r, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
        simp [List.replicate_succ, crossLift, blockWord, moveWord, shiftBy]
      | succ k ih =>
        intro r hr
        obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        show shiftBy 1 (crossLift p k (List.replicate r 1)) = _
        simp [ih r (by omega), shiftBy]
    rw [e k n (by omega)]
    simp [shiftBy]
  | k + 1, n + 1, q + 1, h => by
    rw [twoAt_succ]
    show shiftBy 1 (crossLift p k (twoAt n q)) = _
    rw [crossLift_twoAt p (by omega)]
    simp only [Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
    split_ifs <;> simp [shiftBy]

/-- The crossing of a letter. -/
private theorem mk_letter {m : ℕ} (i : Fin (m - 1)) (b : Bool) :
    BraidGroup.mk m (FreeGroup.mk [(i, b)]) = cond b (gen m i) (gen m i)⁻¹ := by
  rw [gen_of_lt i.isLt]
  cases b
  · exact (map_inv (BraidGroup.mk m) (FreeGroup.of i))
  · rfl

/-- One crossing with a strand doubled, as a word. -/
private theorem exists_word_letter {k : ℕ} (hk : k < n - 1) (s : Bool) (p : Fin n) :
    ∃ u : List (Fin (n + 1 - 1) × Bool),
      positions u = crossLift s k (twoAt n (natSwap k p)) ∧
      BraidGroup.mk (n + 1) (FreeGroup.mk u) = doubled p (cond s (gen n k) (gen n k)⁻¹) := by
  have h₀ : k < n + 1 - 1 := by omega
  have h₁ : k + 1 < n + 1 - 1 := by omega
  have hd : doubled p (cond s (gen n k) (gen n k)⁻¹) =
      cond s (doubledGen n k p) (doubledGen n k (natSwap k p))⁻¹ := by
    cases s
    · show doubled p (gen n k)⁻¹ = _
      rw [doubled_inv, doubled_gen hk, toPerm_gen hk, Combing.val_swap_apply]
      rfl
    · exact doubled_gen hk p
  rw [hd, crossLift_twoAt s (by omega)]
  have hp := p.isLt
  have pair : ∀ a b : Fin (n + 1 - 1), BraidGroup.mk (n + 1) (FreeGroup.mk [(a, s), (b, s)]) =
      cond s (gen (n + 1) a) (gen (n + 1) a)⁻¹ * cond s (gen (n + 1) b) (gen (n + 1) b)⁻¹ := by
    intro a b
    rw [← mk_letter, ← mk_letter, ← map_mul, FreeGroup.mul_mk]
    rfl
  rcases (by omega : (p : ℕ) = k ∨ (p : ℕ) = k + 1 ∨ (p : ℕ) < k ∨ k + 1 < (p : ℕ)) with
    e | e | e | e
  · refine ⟨[(⟨k + 1, h₁⟩, s), (⟨k, h₀⟩, s)], ?_, ?_⟩
    · simp [positions, e, natSwap]
    · simp only [pair, e, natSwap_left, doubledGen_left, doubledGen_right]
      cases s <;> simp [mul_inv_rev]
  · refine ⟨[(⟨k, h₀⟩, s), (⟨k + 1, h₁⟩, s)], ?_, ?_⟩
    · simp [positions, e, natSwap_right]
    · simp only [pair, e, natSwap_right, doubledGen_left, doubledGen_right]
      cases s <;> simp [mul_inv_rev]
  · refine ⟨[(⟨k + 1, h₁⟩, s)], ?_, ?_⟩
    · simp [positions, natSwap_of_ne (i := k) (p := p) (by omega) (by omega), e,
        show (p : ℕ) ≠ k by omega, show (p : ℕ) ≠ k + 1 by omega]
    · rw [mk_letter, natSwap_of_ne (i := k) (p := p) (by omega) (by omega), doubledGen_of_lt e]
  · refine ⟨[(⟨k, h₀⟩, s)], ?_, ?_⟩
    · simp [positions, natSwap_of_ne (i := k) (p := p) (by omega) (by omega),
        show ¬ (p : ℕ) < k by omega, show (p : ℕ) ≠ k by omega, show (p : ℕ) ≠ k + 1 by omega]
    · rw [mk_letter, natSwap_of_ne (i := k) (p := p) (by omega) (by omega), doubledGen_of_gt e]

/-- One word of crossings after another. -/
private theorem liftWord_append : ∀ (a b : List (ℕ × Bool)) (ks : List ℕ),
    liftWord (a ++ b) ks = liftWord a ks ++ liftWord b (permuteBy a ks)
  | [], _, _ => rfl
  | c :: a, b, ks => by
    show crossLift c.2 c.1 ks ++ liftWord (a ++ b) (swapAt c.1 ks) = _
    rw [liftWord_append a b, ← List.append_assoc]
    rfl

private theorem exists_word_doubled_aux : ∀ (v : List (Fin (n - 1) × Bool)) (p : Fin n),
    ∃ u : List (Fin (n + 1 - 1) × Bool),
      positions u = liftWord (positions v)
        (twoAt n ((toPerm n (BraidGroup.mk n (FreeGroup.mk v))).symm p)) ∧
      permuteBy (positions v)
        (twoAt n ((toPerm n (BraidGroup.mk n (FreeGroup.mk v))).symm p)) = twoAt n p ∧
      BraidGroup.mk (n + 1) (FreeGroup.mk u) = doubled p (BraidGroup.mk n (FreeGroup.mk v))
  | [], p => by
    have e : BraidGroup.mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := map_one _
    rw [e, map_one]
    exact ⟨[], rfl, rfl, (map_one _).trans (doubled_one p).symm⟩
  | (i, s) :: v, p => by
    have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
    have hg : BraidGroup.mk n (FreeGroup.mk ((i, s) :: v)) =
        cond s (gen n i) (gen n i)⁻¹ * BraidGroup.mk n (FreeGroup.mk v) := by
      rw [← mk_letter, ← map_mul, FreeGroup.mul_mk]
      rfl
    have hs : (toPerm n (cond s (gen n i) (gen n i)⁻¹)).symm p = toPerm n (gen n i) p := by
      cases s
      · simp only [cond_false, map_inv]; rfl
      · simp only [cond_true, toPerm_gen i.isLt, Equiv.symm_swap]
    have hv : ((toPerm n (gen n i) p : Fin n) : ℕ) = natSwap i p := by
      rw [toPerm_gen i.isLt, Combing.val_swap_apply]; rfl
    obtain ⟨u, hu, hperm, hmk⟩ := exists_word_doubled_aux v (toPerm n (gen n i) p)
    obtain ⟨a, ha, hak⟩ := exists_word_letter i.isLt s p
    have hpos : positions ((i, s) :: v) = positions v ++ [((i : ℕ), s)] := by simp [positions]
    have hq : (toPerm n (BraidGroup.mk n (FreeGroup.mk ((i, s) :: v)))).symm p =
        (toPerm n (BraidGroup.mk n (FreeGroup.mk v))).symm (toPerm n (gen n i) p) := by
      rw [hg, map_mul, ← hs]
      rfl
    have hnat : natSwap i (natSwap i p) = p := by
      simp only [natSwap]; split_ifs <;> omega
    refine ⟨a ++ u, ?_, ?_, ?_⟩
    · rw [show positions (a ++ u) = positions u ++ positions a by simp [positions], hu, ha, hpos,
        hq, liftWord_append, hperm, hv]
      simp [liftWord]
    · rw [hpos, hq, permuteBy_append, hperm, hv]
      show swapAt i (twoAt n (natSwap i p)) = _
      rw [swapAt_twoAt hi, hnat]
    · rw [← FreeGroup.mul_mk, map_mul, hmk, hak, hg, doubled_mul, hs]

/-- **The word with the band that ends at `p` a block of two is a word of the braid with that
strand doubled.** -/
theorem exists_word_doubled (v : List (Fin (n - 1) × Bool)) (p : Fin n) {q : Fin n}
    (hq : toPerm n (BraidGroup.mk n (FreeGroup.mk v)) q = p) :
    ∃ u : List (Fin (n + 1 - 1) × Bool),
      positions u = cableWord q 2 (n - (q + 1)) (positions v) ∧
      BraidGroup.mk (n + 1) (FreeGroup.mk u) = doubled p (BraidGroup.mk n (FreeGroup.mk v)) := by
  obtain ⟨u, hu, -, hmk⟩ := exists_word_doubled_aux v p
  refine ⟨u, ?_, hmk⟩
  rw [hu, (Equiv.symm_apply_eq _).2 hq.symm, cableWord, ← twoAt_eq,
    show (q : ℕ) + (n - (q + 1) + 1) = n by omega]

/-- **A pure braid with a strand doubled is the cable of its word.** -/
theorem exists_word_doubleAt {v : List (Fin (n - 1) × Bool)} {c : ↥(PureBraidGroup n)}
    (hv : BraidGroup.mk n (FreeGroup.mk v) = c) (p : Fin n) :
    ∃ u : List (Fin (n + 1 - 1) × Bool),
      positions u = cableWord p 2 (n - (p + 1)) (positions v) ∧
      BraidGroup.mk (n + 1) (FreeGroup.mk u) = (doubleAt p c : BraidGroup (n + 1)) := by
  obtain ⟨u, hu, hmk⟩ := exists_word_doubled v p (q := p) (by
    rw [hv, show toPerm n (c : BraidGroup n) = 1 from c.2]; rfl)
  exact ⟨u, hu, by rw [hmk, hv, coe_doubleAt]⟩

end FiniteTypeFoundations.PureBraid

end
