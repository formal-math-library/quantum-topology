/-
The loop of configurations of the round curve is the loop of a closed braid.
-/
import Canon.Lemmas.Braid.ShortCircuitClosure.CycleStrand
import Canon.Lemmas.Braid.ShortCircuitClosure.RoundLoop
import Canon.Lemmas.Kontsevich.Plat.ProfileLoop

/-!
# The loop of the round curve and the closed braid of a word times the cycle word

Let `Γ` be a braid on `2 * k + 1` strands in the box whose even strands carry the pure word `v`
on `k + 1` strands (`Braid.ShortCircuitClosure.IsBoxContent`). The model knot of `Γ`, wound round
the first axis, turns `k + 1` times round this axis; its turns are the strands of a loop of
configurations (`Braid.ShortCircuitClosure.loopRadius`, `Braid.ShortCircuitClosure.loopHeight`).
This file shows that this loop is homotopic to the loop of the closed braid of the word
`v ++ cycleWord false k`.

The loop of the closed braid is first changed to the loop with the depth profile
`Braid.ShortCircuitClosure.turnDepth`: up to the angle `3π / 4` of a turn the strands perform the
word `v`, at the time that the braid `Γ` has at the depth `1 / 2 - cos θ` in the box, and between
the angles `3π / 4` and `5π / 4` they perform the cycle word. The segment from this loop to the
loop of the round curve consists of loops of configurations, by the order pattern criterion: in
the window the two loops have the same first coordinates, and strands over the same point are one
behind the other in the same order; during the cycle word the short strands keep their order,
and the long strand is behind the others in both loops, except between two letters, where the
order of the first coordinates is the same.

## Main definitions

* `Braid.ShortCircuitClosure.turnDepth n k σ θ`: the depth profile of one turn.

## Main results

* `Braid.ShortCircuitClosure.pattern_of_lt`: the order pattern of the two loops.
* `Braid.ShortCircuitClosure.confHomotopic_strandPos_loop`: the loop of the round curve is
  homotopic to the loop of the closed braid of `v ++ cycleWord false k`.
-/

open scoped ContDiff

open Real

noncomputable section

namespace Braid.ShortCircuitClosure

open OddSerpentine

variable {k : ℕ} (hk : 1 ≤ k) {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
  {Γ : Fin (2 * k + 1) → ℝ → ℂ}

/-! ### The depth profile -/

/-- The depth profile of one turn: the depth in a word of length `n` followed by `k` letters at
the angle `θ`. Up to the angle `3π / 4` it is `n` times the time `σ` of the depth
`1 / 2 - cos θ` in the box; then it is `n` plus the share `T (θ / π)` of the `k` last letters. -/
def turnDepth (n k : ℕ) (σ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  n * (σ (1 / 2 - cos θ) * smoothTransition (3 * θ / π) +
    (1 - σ (1 / 2 - cos θ) * smoothTransition (3 * θ / π)) * T (θ / π)) + k * T (θ / π)

/-- The depth profile of a smooth time is smooth. -/
theorem contDiff_turnDepth (n k : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (turnDepth n k σ) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => σ (1 / 2 - cos θ) * smoothTransition (3 * θ / π) :=
    (hσ.comp (contDiff_const.sub contDiff_cos)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _))
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => T (θ / π) :=
    smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.div_const _)).sub contDiff_const)
  exact (contDiff_const.mul (h1.add ((contDiff_const.sub h1).mul h2))).add
    (contDiff_const.mul h2)

/-- Before the turn the depth is `0`. -/
theorem turnDepth_of_nonpos (n k : ℕ) (σ : ℝ → ℝ) {θ : ℝ} (h : θ ≤ 0) :
    turnDepth n k σ θ = 0 := by
  have hπ := pi_pos
  have h1 : smoothTransition (3 * θ / π) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hπ.le)
  have h2 : T (θ / π) = 0 :=
    T_of_le ((div_nonpos_of_nonpos_of_nonneg h hπ.le).trans (by norm_num))
  rw [turnDepth, h1, h2]
  ring

/-- Up to the angle `3π / 4` the depth is given by the time of the depth `1 / 2 - cos θ` in the
box. -/
theorem turnDepth_of_le (n k : ℕ) {σ : ℝ → ℝ} (hσ : ∀ s ≤ 0, σ s = 0) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 3 * π / 4) : turnDepth n k σ θ = n * σ (1 / 2 - cos θ) := by
  have hπ := pi_pos
  have h2 : T (θ / π) = 0 := T_of_le (by rw [div_le_iff₀ hπ]; linarith)
  rw [turnDepth, h2]
  rcases lt_or_ge θ (π / 3) with h3 | h3
  · have h4 : 1 / 2 < cos (π * (θ / π)) :=
      half_lt_cos (by have : 0 ≤ θ / π := div_nonneg h0 hπ.le; linarith)
        (by rw [div_lt_iff₀ hπ]; linarith)
    rw [mul_div_cancel₀ _ hπ.ne'] at h4
    rw [hσ _ (by linarith)]
    ring
  · have h4 : smoothTransition (3 * θ / π) = 1 :=
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hπ]; linarith)
    rw [h4]
    ring

/-- From the angle `3π / 4` on the depth is the length of the first word plus the share of the
last letters. -/
theorem turnDepth_of_ge (n k : ℕ) {σ : ℝ → ℝ} (hσ : ∀ s, 1 ≤ s → σ s = 1) {θ : ℝ}
    (h0 : 3 * π / 4 ≤ θ) : turnDepth n k σ θ = n + k * T (θ / π) := by
  have hπ := pi_pos
  rcases lt_or_ge θ (5 * π / 4) with h3 | h3
  · have h4 : cos (π * (θ / π)) < -1 / 2 :=
      cos_lt_neg_half (by rw [lt_div_iff₀ hπ]; linarith) (by rw [div_lt_iff₀ hπ]; linarith)
    rw [mul_div_cancel₀ _ hπ.ne'] at h4
    have h5 : smoothTransition (3 * θ / π) = 1 :=
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hπ]; linarith)
    rw [turnDepth, hσ _ (by linarith), h5]
    ring
  · have h4 : T (θ / π) = 1 :=
      smoothTransition.one_of_one_le (by
        have : 5 / 4 ≤ θ / π := by rw [le_div_iff₀ hπ]; linarith
        linarith)
    rw [turnDepth, h4]
    ring

/-! ### The strands of the profile loop -/

/-- In the first turn the profile loop is on the strands of the word, at the depth of the
profile. -/
theorem profileStrand_of_mem_Ico_zero {n : ℕ} (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ)
    (a : Fin n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    Kontsevich.Plat.profileStrand w D a θ = strand w a (D θ) := by
  have h := Kontsevich.Plat.profileStrand_of_mem_Ico w D a 0 (θ := θ) (by simpa using h0)
    (by simpa using h1)
  simpa using h

/-- Up to the angle `3π / 4` the profile loop of `v ++ cycleWord false k` is on the strands of
`v`, if the time is at most `1`. -/
theorem strand_append_turnDepth_of_le (v : List (Fin (k + 1 - 1) × Bool)) {σ : ℝ → ℝ}
    (hσ0 : ∀ s ≤ 0, σ s = 0) (hσ : ∀ s, σ s ≤ 1) (a : Fin (k + 1)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 3 * π / 4) :
    strand (v ++ cycleWord false k) a (turnDepth v.length k σ θ) =
      strand v a (v.length * σ (1 / 2 - cos θ)) := by
  rw [turnDepth_of_le _ _ hσ0 h0 h1]
  exact strand_append_of_le v _ a (mul_le_of_le_one_right (Nat.cast_nonneg _) (hσ _))

/-- From the angle `3π / 4` on the profile loop of `v ++ cycleWord false k`, for a pure word
`v`, is on the strands of the cycle word. -/
theorem strand_append_turnDepth_of_ge {v : List (Fin (k + 1 - 1) × Bool)}
    (hv : strandPerm v = 1) {σ : ℝ → ℝ} (hσ1 : ∀ s, 1 ≤ s → σ s = 1) (a : Fin (k + 1)) {θ : ℝ}
    (h0 : 3 * π / 4 ≤ θ) :
    strand (v ++ cycleWord false k) a (turnDepth v.length k σ θ) =
      strand (cycleWord false k) a (k * T (θ / π)) := by
  rw [turnDepth_of_ge _ _ hσ1 h0, strand_append_of_ge v _ a
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (T_nonneg _))), hv,
    Equiv.Perm.one_apply, add_sub_cancel_left]

/-! ### The order pattern -/

/-- **The order pattern.** At every angle of the first turn two strands of the profile loop of
`v ++ cycleWord false k` and of the loop of the round curve are in the same strict order either
in the first coordinate or in the depth. -/
theorem pattern_of_lt (h : IsBoxContent v σ Γ) {a b : Fin (k + 1)} (hab : a.val < b.val) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    0 < ((strand (v ++ cycleWord false k) b (turnDepth v.length k σ θ)).re -
          (strand (v ++ cycleWord false k) a (turnDepth v.length k σ θ)).re) *
        (loopRadius hk Γ a θ - loopRadius hk Γ b θ) ∨
      0 < ((strand (v ++ cycleWord false k) b (turnDepth v.length k σ θ)).im -
          (strand (v ++ cycleWord false k) a (turnDepth v.length k σ θ)).im) *
        (loopHeight hk Γ a θ - loopHeight hk Γ b θ) := by
  have hπ := pi_pos
  have hΓ := h.isBraidFamily
  have hab' : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
  have hbk : b.val ≤ k := Nat.lt_succ_iff.1 b.isLt
  have hak : a.val < k := lt_of_lt_of_le hab hbk
  rcases lt_or_ge θ (π / 4) with hs0 | hs0
  · -- the end of the stage before: both loops are in the order of the slots
    left
    have hc : 1 / 2 < cos (π * (θ / π)) :=
      half_lt_cos (by have : 0 ≤ θ / π := div_nonneg h0 hπ.le; linarith)
        (by rw [div_lt_iff₀ hπ]; linarith)
    rw [mul_div_cancel₀ _ hπ.ne'] at hc
    rw [strand_append_turnDepth_of_le v h.time_of_nonpos h.time_le_one a h0 (by linarith),
      strand_append_turnDepth_of_le v h.time_of_nonpos h.time_le_one b h0 (by linarith),
      h.time_of_nonpos _ (by linarith), mul_zero, strand_zero, strand_zero, Complex.natCast_re,
      Complex.natCast_re, loopRadius_of_lt_quarter hk hΓ a h0 hs0,
      loopRadius_of_lt_quarter hk hΓ b h0 hs0]
    nlinarith
  rcases le_or_gt θ (3 * π / 4) with hs1 | hs1
  · -- the window: the strands of `v` in both loops
    rw [strand_append_turnDepth_of_le v h.time_of_nonpos h.time_le_one a h0 hs1,
      strand_append_turnDepth_of_le v h.time_of_nonpos h.time_le_one b h0 hs1,
      loopRadius_window hk h a hs0 hs1, loopRadius_window hk h b hs0 hs1,
      loopHeight_window hk Γ a hs0 hs1, loopHeight_window hk Γ b hs0 hs1]
    by_cases hre : (strand v a (v.length * σ (1 / 2 - cos θ))).re =
        (strand v b (v.length * σ (1 / 2 - cos θ))).re
    · right
      have h2 := h.im_evenStrand a b (1 / 2 - cos θ) (fun e => by rw [e] at hab; omega) hre
      linarith
    · left
      have h2 : (strand v b (v.length * σ (1 / 2 - cos θ))).re -
          (strand v a (v.length * σ (1 / 2 - cos θ))).re ≠ 0 := fun e => hre (by linarith)
      have h3 := mul_self_pos.2 h2
      linarith
  have hv := h.strandPerm_eq_one
  rw [strand_append_turnDepth_of_ge hv h.time_of_one_le a hs1.le,
    strand_append_turnDepth_of_ge hv h.time_of_one_le b hs1.le]
  rcases lt_or_ge θ (5 * π / 4) with hs2 | hs2
  · -- the cycle word and the way back under the box
    have hτ0 : 0 < T (θ / π) := T_pos (by rw [lt_div_iff₀ hπ]; linarith)
    have hτ1 : T (θ / π) < 1 := T_lt_one (by rw [div_lt_iff₀ hπ]; linarith)
    rcases lt_or_eq_of_le hbk with hb | hb
    · left
      have h2 := strand_cycleWord_re_lt false k hab hb (k * T (θ / π))
      rw [loopRadius_of_lt hk hΓ hak hs1.le hs2, loopRadius_of_lt hk hΓ hb hs1.le hs2]
      exact mul_pos (by linarith) (by linarith)
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have ht0 : (0 : ℝ) ≤ k * T (θ / π) := (mul_pos hk0 hτ0).le
      have ht1 : (k : ℝ) * T (θ / π) < k := by nlinarith
      have hm0 := Nat.floor_le ht0
      have hm1 := Nat.lt_floor_add_one ((k : ℝ) * T (θ / π))
      have hmk : ⌊(k : ℝ) * T (θ / π)⌋₊ < k := (Nat.floor_lt ht0).2 ht1
      rw [loopRadius_of_lt hk hΓ hak hs1.le hs2, loopRadius_last hk hΓ hb hs1.le hs2,
        loopHeight_of_lt hk hΓ hak hs1.le hs2, loopHeight_last hk hΓ hb hs1.le hs2]
      rcases eq_or_lt_of_le hm0 with hm | hm
      · -- between two letters: the order of the slots after `m` letters
        left
        rw [← hm, strand_cycleWord_natCast_last false k hb hmk.le,
          strand_cycleWord_natCast_of_lt false k hak, Complex.natCast_re]
        have hkm : ((k - ⌊(k : ℝ) * T (θ / π)⌋₊ : ℕ) : ℝ) = (k : ℝ) - k * T (θ / π) := by
          rw [Nat.cast_sub hmk.le, hm]
        rw [hkm]
        have hak' : (a.val : ℝ) + 1 ≤ k := by exact_mod_cast hak
        split_ifs with hlt
        · have h2 : (a.val : ℝ) + ⌊(k : ℝ) * T (θ / π)⌋₊ + 1 ≤ k := by exact_mod_cast hlt
          rw [Complex.natCast_re]
          exact mul_pos (by linarith) (by linarith)
        · have h2 : (k : ℝ) ≤ (a.val : ℝ) + ⌊(k : ℝ) * T (θ / π)⌋₊ := by
            exact_mod_cast not_lt.1 hlt
          have h3 : (((a.val : ℂ) + 1).re) = (a.val : ℝ) + 1 := by simp
          rw [h3]
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · -- during a letter: the long strand is behind the others in both loops
        right
        have h2 := strand_cycleWord_false_last_im_pos k hb hmk hm hm1
        have h3 := strand_cycleWord_false_im_nonpos k hak (k * T (θ / π))
        have h4 : 0 < T (θ / π) * (1 - T (θ / π)) := mul_pos hτ0 (by linarith)
        exact mul_pos (by linarith) (by linarith)
  · -- after the cycle word: both loops are in the order of the slots after the rotation
    left
    have hT : T (θ / π) = 1 :=
      smoothTransition.one_of_one_le (by
        have : 5 / 4 ≤ θ / π := by rw [le_div_iff₀ hπ]; linarith
        linarith)
    have hend : ∀ x : Fin (k + 1), (strand (cycleWord false k) x (k * T (θ / π))).re =
        ((strandPerm (cycleWord false k) x).val : ℝ) := by
      intro x
      rw [strand_of_length_le _ x (by rw [hT, length_cycleWord, mul_one]), Complex.natCast_re]
    rw [hend a, hend b, strandPerm_cycleWord_val, strandPerm_cycleWord_val, if_pos hak,
      loopRadius_of_lt_of_ge hk h hak hs2 h1]
    rcases lt_or_eq_of_le hbk with hb | hb
    · rw [if_pos hb, loopRadius_of_lt_of_ge hk h hb hs2 h1]
      push_cast
      nlinarith
    · rw [if_neg (by omega), loopRadius_last_of_ge hk hΓ hb hs2 h1]
      push_cast
      have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      nlinarith

/-! ### The homotopy -/

/-- **The loop of the round curve is the loop of a closed braid.** For a braid `Γ` in the box
that carries the pure word `v`, the loop of configurations of the round curve is homotopic to the
loop of the closed braid of `v ++ cycleWord false k`: the latter is homotopic to its loop with
the depth profile `turnDepth v.length k σ`, and the segment from this loop to the loop of the
round curve consists of loops of configurations. -/
theorem confHomotopic_strandPos_loop (h : IsBoxContent v σ Γ) :
    ConfHomotopic (strandPerm (v ++ cycleWord false k))
      (fun a θ => (ClosedBraid.strandPos (v ++ cycleWord false k) a θ).1)
      (fun a θ => (ClosedBraid.strandPos (v ++ cycleWord false k) a θ).2)
      (loopRadius hk Γ) (loopHeight hk Γ) := by
  have hπ := pi_pos
  have hΓ := h.isBraidFamily
  have hperm : strandPerm (v ++ cycleWord false k) = finRotate (k + 1) := by
    rw [strandPerm_append, h.strandPerm_eq_one, mul_one, strandPerm_cycleWord]
  have key := Kontsevich.Plat.confHomotopic_strandPos_profile (v ++ cycleWord false k)
    (D := turnDepth v.length k σ) (contDiff_turnDepth _ _ h.contDiff_time)
    (fun s hs => (turnDepth_of_nonpos _ _ _ hs).le) (fun s hs => by
      have hT : T (s / π) = 1 :=
        smoothTransition.one_of_one_le (by
          have : 2 ≤ s / π := by rw [le_div_iff₀ hπ]; linarith
          linarith)
      rw [turnDepth_of_ge _ _ h.time_of_one_le (by linarith), hT, List.length_append,
        length_cycleWord]
      push_cast
      linarith)
  refine key.trans (ConfHomotopic.of_pattern_Ico key.isConfLoop_right
    (contDiff_loopRadius hk hΓ) (contDiff_loopHeight hk hΓ) (loopRadius_pos hk hΓ)
    (fun a θ => by rw [hperm, loopRadius_add_two_pi])
    (fun a θ => by rw [hperm, loopHeight_add_two_pi]) ?_)
  intro θ hθ a b hab
  simp only [profileStrand_of_mem_Ico_zero _ _ _ hθ.1 hθ.2]
  rcases lt_or_gt_of_ne (fun e => hab (Fin.ext e) : a.val ≠ b.val) with hlt | hlt
  · rcases pattern_of_lt hk h hlt hθ.1 hθ.2 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases pattern_of_lt hk h hlt hθ.1 hθ.2 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end Braid.ShortCircuitClosure
