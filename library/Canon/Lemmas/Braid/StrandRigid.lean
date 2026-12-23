/-
The maps that follow a geometric braid are rigid motions near the strands.
-/
import Canon.Lemmas.Braid.StraightenHomeo

/-!
# The straightening maps near the strands

The map `Braid.Straighten.wordMap w s` of the plane follows the geometric braid of the word `w`
down to the depth `s`: it carries the point `k` to the point `strand w k s` of the strand that
starts at `k`.  Each letter turns a disc of radius `5 / 8` about the midpoint of its two points
rigidly and fixes the points at distance at least `7 / 8` from the midpoint, so near the point
`k` the map of the word is a rigid motion: the translation that carries `k` to `strand w k s`,
composed with the rotation by the sum of the angles through which the letters have turned the
strand.

## Main definitions and results

* `Braid.turnSum w k s`: the angle through which the letters of `w` have turned the strand that
  starts at `k`, down to the depth `s`.
* `Braid.Straighten.wordMap_natCast_add`: on the disc of radius `1 / 8` about `k` the map
  `wordMap w s` is `k + z ↦ strand w k s + e^{i turnSum w k s} z`.
-/

namespace Braid

variable {n : ℕ}

/-- The angle through which the letters of the word `w` have turned the strand that starts at
the point `k`, down to the depth `s`: a letter contributes its turning angle when the strand is
at one of its two points. -/
noncomputable def turnSum : List (Fin (n - 1) × Bool) → Fin n → ℝ → ℝ
  | [], _, _ => 0
  | a :: w, k, s =>
    (if k.val = a.1.val ∨ k.val = a.1.val + 1 then turnAngle a.2 s else 0) +
      turnSum w (BraidGroup.adjSwap n a.1 k) (s - 1)

/-- The empty word turns nothing. -/
@[simp]
theorem turnSum_nil (k : Fin n) (s : ℝ) :
    turnSum ([] : List (Fin (n - 1) × Bool)) k s = 0 :=
  rfl

/-- The angle of the word `a :: w`: the angle of the letter `a`, if it moves the strand, plus
the angle of `w` along the strand that continues it. -/
theorem turnSum_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (s : ℝ) :
    turnSum (a :: w) k s =
      (if k.val = a.1.val ∨ k.val = a.1.val + 1 then turnAngle a.2 s else 0) +
        turnSum w (BraidGroup.adjSwap n a.1 k) (s - 1) :=
  rfl

/-- Above the top of the braid no strand has been turned. -/
theorem turnSum_of_nonpos (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (hs : s ≤ 0) :
    turnSum w k s = 0 := by
  induction w generalizing k s with
  | nil => rfl
  | cons a w ih =>
    rw [turnSum_cons, turnAngle_of_nonpos _ hs, ih _ (by linarith)]
    simp

namespace Straighten

/-- The twist of a letter near the point `k`: on the disc of radius `1 / 8` about `k` it is the
translation that carries `k` to its place in the half turn, composed with the rotation by the
turning angle if the letter moves `k`. -/
theorem letterMap_natCast_add (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 8) :
    letterMap a s ((k.val : ℂ) + z) = halfTurn a k s +
      Complex.exp (((if k.val = a.1.val ∨ k.val = a.1.val + 1 then turnAngle a.2 s else 0 : ℝ) :
        ℂ) * Complex.I) * z := by
  have hnorm : ‖(k.val : ℂ) - centre a‖ = |(k.val : ℝ) - a.1.val - 1 / 2| := by
    have : (k.val : ℂ) - centre a = (((k.val : ℝ) - a.1.val - 1 / 2 : ℝ) : ℂ) := by
      simp [centre]
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : (k.val : ℂ) + z - centre a = ((k.val : ℂ) - centre a) + z := by ring
  by_cases hk : k.val = a.1.val
  · have h1 : ‖(k.val : ℂ) + z - centre a‖ ≤ 5 / 8 := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [hnorm, hk]
      norm_num [abs_le]
      linarith
    rw [letterMap, twist_of_ge _ h1, halfTurn_left a hk, if_pos (Or.inl hk), hk]
    simp [centre]
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · have h1 : ‖(k.val : ℂ) + z - centre a‖ ≤ 5 / 8 := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [hnorm, hk']
        push_cast
        norm_num [abs_le]
        linarith
      rw [letterMap, twist_of_ge _ h1, halfTurn_right a hk', if_pos (Or.inr hk'), hk']
      simp [centre]
      ring
    · have h0 : 3 / 2 ≤ ‖(k.val : ℂ) - centre a‖ := by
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
      have h1 : 7 / 8 ≤ ‖(k.val : ℂ) + z - centre a‖ := by
        rw [hsplit]
        have h2 := norm_sub_norm_le ((k.val : ℂ) - centre a) (-z)
        rw [sub_neg_eq_add, norm_neg] at h2
        linarith
      rw [letterMap, twist_of_le _ h1, halfTurn_other a hk hk', if_neg (by tauto)]
      simp

/-- **The map of a word near a strand.**  On the disc of radius `1 / 8` about the point `k` the
map that follows the braid of `w` down to the depth `s` is a rigid motion: it carries `k + z` to
`strand w k s + e^{iα} z`, where `α = turnSum w k s` is the angle through which the letters have
turned the strand. -/
theorem wordMap_natCast_add (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 8) :
    wordMap w s ((k.val : ℂ) + z) =
      strand w k s + Complex.exp ((turnSum w k s : ℂ) * Complex.I) * z := by
  induction w generalizing k s z with
  | nil => simp [wordMap]
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s ((k.val : ℂ) + z)) = _
    rw [letterMap_natCast_add a k s hz, turnSum_cons]
    generalize (if k.val = a.1.val ∨ k.val = a.1.val + 1 then turnAngle a.2 s else 0 : ℝ) = θ
    rcases le_total s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs, wordMap_of_nonpos w (by linarith),
        turnSum_of_nonpos w _ (by linarith), add_zero]
    · have hz' : ‖Complex.exp ((θ : ℂ) * Complex.I) * z‖ ≤ 1 / 8 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hz
      rw [strand_cons_of_one_le a w k hs, halfTurn_of_one_le a k hs, ih _ _ hz', ← mul_assoc,
        ← Complex.exp_add]
      congr 3
      push_cast
      ring

end Straighten

end Braid
