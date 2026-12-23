/-
The twists that straighten a geometric braid are homeomorphisms of the plane.
-/
import Canon.Lemmas.Braid.Straighten
import Canon.Lemmas.Braid.Geometric

/-!
# Properties of the twists that straighten a geometric braid

The maps `Braid.Straighten.wordMap w s` of the plane follow the strands of the geometric braid of
the word `w`: they carry the point `k` to `Braid.strand w k s`. They are homeomorphisms, with
inverse `Braid.Straighten.wordInv w s`, continuous in the depth and the point together, equal to
the identity above the top and constant below the bottom of the braid, and they fix the points of
real part at least `n - 1 / 2`. After the last letter they preserve the page.
-/

namespace Braid

namespace Straighten

variable {n : ℕ}

/-! ### Twists -/

/-- The difference between the image of a point under a twist and the centre of the twist. -/
theorem twist_sub (c : ℂ) (φ : ℝ) (p : ℂ) :
    twist c φ p - c = Complex.exp (((φ * cutoff ‖p - c‖ : ℝ) : ℂ) * Complex.I) * (p - c) := by
  rw [twist, add_sub_cancel_left]

/-- A twist does not change the distance from its centre. -/
theorem norm_twist_sub (c : ℂ) (φ : ℝ) (p : ℂ) : ‖twist c φ p - c‖ = ‖p - c‖ := by
  rw [twist_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The twist by the opposite angle undoes a twist. -/
theorem twist_neg_twist (c : ℂ) (φ : ℝ) (p : ℂ) : twist c (-φ) (twist c φ p) = p := by
  have h1 : twist c (-φ) (twist c φ p) = c + Complex.exp
      (((-φ * cutoff ‖twist c φ p - c‖ : ℝ) : ℂ) * Complex.I) * (twist c φ p - c) := rfl
  have h2 : ((-φ * cutoff ‖p - c‖ : ℝ) : ℂ) * Complex.I +
      ((φ * cutoff ‖p - c‖ : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h1, norm_twist_sub, twist_sub, ← mul_assoc, ← Complex.exp_add, h2, Complex.exp_zero,
    one_mul, add_sub_cancel]

/-- A twist turns the disc of radius `5 / 8` about its centre rigidly. -/
theorem twist_of_ge {c p : ℂ} (φ : ℝ) (h : ‖p - c‖ ≤ 5 / 8) :
    twist c φ p = c + Complex.exp ((φ : ℂ) * Complex.I) * (p - c) := by
  rw [twist, cutoff_of_ge h, mul_one]

/-- The twist by the angle zero is the identity. -/
theorem twist_zero (c p : ℂ) : twist c 0 p = p := by
  simp [twist]

/-! ### The twist of a letter -/

/-- After the end of a half turn the turning angle is that of the end. -/
theorem turnAngle_of_one_le (b : Bool) {s : ℝ} (hs : 1 ≤ s) : turnAngle b s = turnAngle b 1 := by
  cases b
  · rw [turnAngle_false_of_one_le hs, turnAngle_false_of_one_le le_rfl]
  · rw [turnAngle_true_of_one_le hs, turnAngle_true_of_one_le le_rfl]

/-- Before the depth `0` the twist of a letter is the identity. -/
theorem letterMap_of_nonpos (a : Fin (n - 1) × Bool) {s : ℝ} (hs : s ≤ 0) (p : ℂ) :
    letterMap a s p = p := by
  rw [letterMap, turnAngle_of_nonpos _ hs, twist_zero]

/-- From the depth `1` on the twist of a letter is the half twist of the letter. -/
theorem letterMap_of_one_le (a : Fin (n - 1) × Bool) {s : ℝ} (hs : 1 ≤ s) (p : ℂ) :
    letterMap a s p = letterMap a 1 p := by
  rw [letterMap, letterMap, turnAngle_of_one_le _ hs]

/-- The twist of a letter is continuous in the depth and the point together. -/
theorem continuous_letterMap_prod (a : Fin (n - 1) × Bool) :
    Continuous fun x : ℝ × ℂ => letterMap a x.1 x.2 :=
  (continuous_twist (centre a)).comp
    (((contDiff_turnAngle a.2).continuous.comp continuous_fst).prodMk continuous_snd)

/-- The twist of a letter fixes the points of real part at least `n - 1 / 2`. -/
theorem letterMap_of_le_re (a : Fin (n - 1) × Bool) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) - 1 / 2 ≤ p.re) : letterMap a s p = p := by
  apply twist_of_le
  have hi : (a.1.val : ℝ) + 2 ≤ n := by
    have h1 : a.1.val + 2 ≤ n := by have := a.1.isLt; omega
    exact_mod_cast h1
  have hre : (p - centre a).re = p.re - a.1.val - 1 / 2 := by
    simp [centre]
    ring
  calc (7 / 8 : ℝ) ≤ (p - centre a).re := by rw [hre]; linarith
    _ ≤ |(p - centre a).re| := le_abs_self _
    _ ≤ ‖p - centre a‖ := Complex.abs_re_le_norm _

/-- The twist of a letter carries the point `k` to its place in the half turn of the letter. -/
theorem letterMap_natCast (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    letterMap a s (k.val : ℂ) = halfTurn a k s := by
  have hnorm : ‖(k.val : ℂ) - centre a‖ = |(k.val : ℝ) - a.1.val - 1 / 2| := by
    have : (k.val : ℂ) - centre a = (((k.val : ℝ) - a.1.val - 1 / 2 : ℝ) : ℂ) := by
      simp [centre]
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  by_cases hk : k.val = a.1.val
  · have h1 : ‖(k.val : ℂ) - centre a‖ ≤ 5 / 8 := by
      rw [hnorm, hk]
      norm_num [abs_le]
    rw [letterMap, twist_of_ge _ h1, halfTurn_left a hk, hk]
    simp [centre]
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · have h1 : ‖(k.val : ℂ) - centre a‖ ≤ 5 / 8 := by
        rw [hnorm, hk']
        push_cast
        norm_num [abs_le]
      rw [letterMap, twist_of_ge _ h1, halfTurn_right a hk', hk']
      simp [centre]
      ring
    · have h1 : 7 / 8 ≤ ‖(k.val : ℂ) - centre a‖ := by
        rw [hnorm]
        rcases Nat.lt_or_ge k.val a.1.val with h | h
        · have h2 : (k.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h
          rw [le_abs]
          right
          linarith
        · have h2 : (a.1.val : ℝ) + 2 ≤ k.val := by
            have : a.1.val + 2 ≤ k.val := by omega
            exact_mod_cast this
          rw [le_abs]
          left
          linarith
      rw [letterMap, twist_of_le _ h1, halfTurn_other a hk hk']

/-! ### The map of a word -/

/-- Above the top of the braid the map of a word is the identity. -/
theorem wordMap_of_nonpos (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : s ≤ 0) (p : ℂ) :
    wordMap w s p = p := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s p) = p
    rw [letterMap_of_nonpos a hs, ih (by linarith)]

/-- The map of a word carries the point `k` to the point of the strand that starts at `k`. -/
theorem wordMap_natCast (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    wordMap w s (k.val : ℂ) = strand w k s := by
  induction w generalizing k s with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s (k.val : ℂ)) = strand (a :: w) k s
    rw [letterMap_natCast]
    rcases le_total s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs, wordMap_of_nonpos w (by linarith)]
    · rw [strand_cons_of_one_le a w k hs, halfTurn_of_one_le a k hs, ih]

/-- The map `wordInv w s` undoes the map `wordMap w s`. -/
theorem wordInv_wordMap (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    wordInv w s (wordMap w s p) = p := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    change twist (centre a) (-turnAngle a.2 s)
      (wordInv w (s - 1) (wordMap w (s - 1) (letterMap a s p))) = p
    rw [ih, letterMap, twist_neg_twist]

/-- The map `wordMap w s` undoes the map `wordInv w s`. -/
theorem wordMap_wordInv (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    wordMap w s (wordInv w s p) = p := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (twist (centre a) (turnAngle a.2 s)
      (twist (centre a) (-turnAngle a.2 s) (wordInv w (s - 1) p))) = p
    have h := twist_neg_twist (centre a) (-turnAngle a.2 s) (wordInv w (s - 1) p)
    rw [neg_neg] at h
    rw [h, ih]

/-- The map of a word is continuous in the depth and the point together. -/
theorem continuous_wordMap_prod (w : List (Fin (n - 1) × Bool)) :
    Continuous fun x : ℝ × ℂ => wordMap w x.1 x.2 := by
  induction w with
  | nil => exact continuous_snd
  | cons a w ih =>
    exact ih.comp (((continuous_fst.sub continuous_const).prodMk (continuous_letterMap_prod a)))

/-- The inverse of the map of a word is continuous in the depth and the point together. -/
theorem continuous_wordInv_prod (w : List (Fin (n - 1) × Bool)) :
    Continuous fun x : ℝ × ℂ => wordInv w x.1 x.2 := by
  induction w with
  | nil => exact continuous_snd
  | cons a w ih =>
    exact (continuous_twist (centre a)).comp
      ((((contDiff_turnAngle a.2).continuous.comp continuous_fst).neg).prodMk
        (ih.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))

/-- After the last letter the map of the word `a :: w` is the half twist of `a` followed by the
map of `w` after its last letter. -/
theorem wordMap_cons_length (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    wordMap (a :: w) ((a :: w).length : ℕ) p = wordMap w w.length (letterMap a 1 p) := by
  have h1 : (((a :: w).length : ℕ) : ℝ) - 1 = w.length := by
    rw [List.length_cons]
    push_cast
    ring
  have h2 : (1 : ℝ) ≤ ((a :: w).length : ℕ) := by
    rw [List.length_cons]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w.length]
  change wordMap w ((((a :: w).length : ℕ) : ℝ) - 1) (letterMap a ((a :: w).length : ℕ) p) = _
  rw [h1, letterMap_of_one_le a h2]

/-- Below the bottom of the braid the map of a word does not depend on the depth. -/
theorem wordMap_of_length_le (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : (w.length : ℝ) ≤ s)
    (p : ℂ) : wordMap w s p = wordMap w w.length p := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    have h0 : (((a :: w).length : ℕ) : ℝ) = (w.length : ℝ) + 1 := by
      rw [List.length_cons]
      push_cast
      rfl
    have h1 : (1 : ℝ) ≤ s := by
      rw [h0] at hs
      linarith [Nat.cast_nonneg (α := ℝ) w.length]
    have h2 : (w.length : ℝ) ≤ s - 1 := by
      rw [h0] at hs
      linarith
    rw [wordMap_cons_length]
    change wordMap w (s - 1) (letterMap a s p) = _
    rw [letterMap_of_one_le a h1, ih h2]

/-- The map of a word fixes the points of real part at least `n - 1 / 2`. -/
theorem wordMap_of_le_re (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) - 1 / 2 ≤ p.re) : wordMap w s p = p := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s p) = p
    rw [letterMap_of_le_re a s hp, ih]

/-- The map of a word preserves every half-plane of the points of real part less than `x`, for
`x` at least `n - 1 / 2`. -/
theorem wordMap_re_lt_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) (x : ℝ)
    (hx : (n : ℝ) - 1 / 2 ≤ x) : (wordMap w s p).re < x ↔ p.re < x := by
  constructor
  · intro h
    by_contra hp
    rw [not_lt] at hp
    rw [wordMap_of_le_re w s (hx.trans hp)] at h
    exact absurd h (not_lt.2 hp)
  · intro h
    by_contra hq
    rw [not_lt] at hq
    have h1 : wordMap w s (wordMap w s p) = wordMap w s p := wordMap_of_le_re w s (hx.trans hq)
    have h2 : wordMap w s p = p := by
      have h3 := congrArg (wordInv w s) h1
      rwa [wordInv_wordMap, wordInv_wordMap] at h3
    rw [h2] at hq
    exact absurd h (not_lt.2 hq)

/-- After the last letter the map of a word preserves the page. -/
theorem wordMap_mem_page_iff (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    wordMap w w.length p ∈ page n ↔ p ∈ page n := by
  have hslot : ∀ k : Fin n, wordMap w w.length (k.val : ℂ) = ((strandPerm w k).val : ℂ) := by
    intro k
    rw [wordMap_natCast, strand_length]
  have hre := wordMap_re_lt_iff w w.length p n (by linarith)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hre.1 h1, fun k hk => ?_⟩
    exact h2 (strandPerm w k) (by rw [hk, hslot])
  · rintro ⟨h1, h2⟩
    refine ⟨hre.2 h1, fun k hk => ?_⟩
    apply h2 ((strandPerm w).symm k)
    have h3 : wordMap w w.length p = wordMap w w.length (((strandPerm w).symm k).val : ℂ) := by
      rw [hslot, Equiv.apply_symm_apply, hk]
    have h4 := congrArg (wordInv w w.length) h3
    rwa [wordInv_wordMap, wordInv_wordMap] at h4

/-- The half twist of a letter preserves the page. -/
theorem letterMap_mem_page_iff (a : Fin (n - 1) × Bool) (p : ℂ) :
    letterMap a 1 p ∈ page n ↔ p ∈ page n := by
  have h := wordMap_mem_page_iff [a] p
  have h1 : wordMap [a] (([a] : List (Fin (n - 1) × Bool)).length : ℕ) p = letterMap a 1 p := by
    change letterMap a ((1 : ℕ) : ℝ) p = letterMap a 1 p
    rw [Nat.cast_one]
  rwa [h1] at h

end Straighten

end Braid
