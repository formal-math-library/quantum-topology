import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Where the strands of a word cross in the picture

Seen from the front, two strands of the geometric braid of a word (`Braid.strand`) cross exactly
half way through a letter that exchanges them: there the two strands have the same first
coordinate. This file describes these crossings of a whole word: the slot that a strand occupies
at the top of each letter, the strand inside a letter, the depths at which two strands have the
same first coordinate, the speed of the first coordinate at a crossing and the position of the
two strands there.

The slot of the strand `k` at the top of the letter number `j` is `strandPerm (w.take j) k`.

## Main results

* `Braid.strand_eq_halfTurn`: inside the letter number `j` a strand is a half turn of that letter.
* `Braid.strand_re_eq_iff`: two strands have the same first coordinate exactly half way through
  a letter that exchanges them.
* `Braid.hasDerivAt_strand_re_left`, `Braid.hasDerivAt_strand_re_right`: at a crossing the first
  coordinates of the two strands have the speeds `π` and `-π`.
* `Braid.strand_mid_re`, `Braid.strand_mid_left_im`, `Braid.strand_mid_right_im`: the
  points of the two strands at a crossing.
* `Braid.strandPerm_take_eq_of_not_mem`: a strand keeps its slot until a letter moves it.
-/

namespace Braid

variable {n : ℕ}

/-! ### The slots of a strand -/

/-- The slot of a strand at the top of the next letter: the letter exchanges its two slots. -/
theorem strandPerm_take_succ (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n) :
    strandPerm (w.take (j + 1)) k =
      BraidGroup.adjSwap n (w.get j).1 (strandPerm (w.take j) k) := by
  rw [List.take_succ_eq_append_getElem j.isLt, strandPerm_append]
  rfl

/-- A strand keeps its slot as long as no letter exchanges this slot with a neighbour. -/
theorem strandPerm_take_eq_of_not_mem (w : List (Fin (n - 1) × Bool)) (k : Fin n) {j j' : ℕ}
    (hjj' : j ≤ j') (hj' : j' ≤ w.length)
    (h : ∀ l : Fin w.length, j ≤ l.val → l.val < j' →
      (strandPerm (w.take j) k).val ≠ (w.get l).1.val ∧
        (strandPerm (w.take j) k).val ≠ (w.get l).1.val + 1) :
    strandPerm (w.take j') k = strandPerm (w.take j) k := by
  induction j' with
  | zero =>
    have : j = 0 := by omega
    rw [this]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjj' with rfl | hlt
    · rfl
    · have hm : m < w.length := by omega
      have ihm := ih (by omega) (by omega) fun l hl hl' => h l hl (by omega)
      have hstep := strandPerm_take_succ w ⟨m, hm⟩ k
      have hl := h ⟨m, hm⟩ (by simp; omega) (by simp)
      rw [← ihm] at hl
      apply Fin.ext
      have := adjSwap_val_other (w.get ⟨m, hm⟩).1 hl.1 hl.2
      rw [← ihm]
      simpa [hstep] using this

/-! ### A strand inside a letter -/

/-- **Inside a letter a strand is a half turn.** Between the depths `j` and `j + 1` the strand
`k` of the word `w` follows the half turn of the letter number `j`, from the slot that it
occupies at the top of this letter. -/
theorem strand_eq_halfTurn (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length)
    {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    strand w k t = halfTurn (w.get j) (strandPerm (w.take j) k) (t - j) := by
  have hw : w.take j ++ w.get j :: w.drop (j + 1) = w := by
    simp
  have hlen : (w.take j).length = j := by
    simp
  have h0' : ((w.take j).length : ℝ) ≤ t := by rw [hlen]; exact h0
  conv_lhs => rw [← hw]
  rw [strand_append_of_ge _ _ k h0', hlen, strand_cons_of_le _ _ _ (by linarith)]

/-! ### Equal first coordinates -/

/-- During a letter two points have the same first coordinate exactly half way through the
letter, and only if they are the two points that the letter exchanges. -/
theorem halfTurn_re_eq_iff (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k ≠ k') (s : ℝ) :
    (halfTurn a k s).re = (halfTurn a k' s).re ↔
      s = 1 / 2 ∧ (k.val = a.1.val ∧ k'.val = a.1.val + 1 ∨
        k.val = a.1.val + 1 ∧ k'.val = a.1.val) := by
  have key : ∀ {k k' : Fin n}, k < k' →
      ((halfTurn a k s).re = (halfTurn a k' s).re ↔
        s = 1 / 2 ∧ (k.val = a.1.val ∧ k'.val = a.1.val + 1)) := by
    intro k k' hlt
    by_cases hp : k.val = a.1.val ∧ k'.val = a.1.val + 1
    · constructor
      · intro h
        refine ⟨?_, hp⟩
        rcases lt_trichotomy (Real.smoothTransition s) (1 / 2) with h1 | h1 | h1
        · exact absurd h (halfTurn_re_lt_of_smoothTransition_lt a hp.1 hp.2 h1).ne
        · exact Real.smoothTransition_eq_half_iff.1 h1
        · exact absurd h (halfTurn_re_lt_of_lt_smoothTransition a hp.1 hp.2 h1).ne'
      · rintro ⟨rfl, -⟩
        rw [halfTurn_left_re_eq a hp.1, halfTurn_right_re_eq a hp.2, Real.smoothTransition_half]
        have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
        rw [this, Real.cos_pi_div_two]
        ring
    · constructor
      · intro h
        exact absurd h (halfTurn_re_lt_of_lt a hlt hp s).ne
      · rintro ⟨-, h⟩
        exact absurd h hp
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · rw [key hlt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inl h2⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, h2⟩
      · have : k.val < k'.val := hlt
        omega
  · rw [eq_comm, key hlt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr ⟨h2.2, h2.1⟩⟩
    · rintro ⟨h1, h2 | h2⟩
      · have : k'.val < k.val := hlt
        omega
      · exact ⟨h1, h2.2, h2.1⟩

/-- **Where two strands cross in the picture.** Two distinct strands of the word `w` have the
same first coordinate at the depth `t` exactly when `t` is half way through a letter, `t = j +
1 / 2`, and at the top of this letter the two strands occupy the two slots that it exchanges. -/
theorem strand_re_eq_iff (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} (hk : k ≠ k') (t : ℝ) :
    (strand w k t).re = (strand w k' t).re ↔
      ∃ j : Fin w.length, t = j + 1 / 2 ∧
        ((strandPerm (w.take j) k).val = (w.get j).1.val ∧
            (strandPerm (w.take j) k').val = (w.get j).1.val + 1 ∨
          (strandPerm (w.take j) k).val = (w.get j).1.val + 1 ∧
            (strandPerm (w.take j) k').val = (w.get j).1.val) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [strand_of_nonpos w k ht.le, strand_of_nonpos w k' ht.le, Complex.natCast_re,
      Complex.natCast_re]
    constructor
    · intro h
      exact absurd (Fin.ext (Nat.cast_injective h)) hk
    · rintro ⟨j, rfl, -⟩
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith
  rcases le_or_gt (w.length : ℝ) t with hl | hl
  · rw [strand_of_length_le w k hl, strand_of_length_le w k' hl, Complex.natCast_re,
      Complex.natCast_re]
    constructor
    · intro h
      exact absurd ((strandPerm w).injective (Fin.ext (Nat.cast_injective h))) hk
    · rintro ⟨j, rfl, -⟩
      have : (j : ℝ) + 1 ≤ (w.length : ℝ) := by exact_mod_cast j.isLt
      linarith
  · have hfl : ⌊t⌋₊ < w.length := by
      rw [Nat.floor_lt ht]
      exact hl
    set j : Fin w.length := ⟨⌊t⌋₊, hfl⟩ with hj
    have h0 : ((j : ℕ) : ℝ) ≤ t := Nat.floor_le ht
    have h1 : t < ((j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
    have hne : strandPerm (w.take j) k ≠ strandPerm (w.take j) k' :=
      fun h => hk ((strandPerm _).injective h)
    rw [strand_eq_halfTurn w k j h0 h1.le, strand_eq_halfTurn w k' j h0 h1.le,
      halfTurn_re_eq_iff _ hne]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨j, by linarith, h⟩
    · rintro ⟨j', hj', h⟩
      have hjj' : j' = j := by
        apply Fin.ext
        have h2 : ((j' : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
        have h3 : ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) + 1 := by linarith
        have h2' : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h2
        have h3' : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast h3
        omega
      subst hjj'
      exact ⟨by linarith, h⟩

/-- No three strands have the same first coordinate at the same depth. -/
theorem eq_of_strand_re_eq (w : List (Fin (n - 1) × Bool)) {k k' k'' : Fin n} (hk' : k ≠ k')
    (hk'' : k ≠ k'') {t : ℝ} (h' : (strand w k t).re = (strand w k' t).re)
    (h'' : (strand w k t).re = (strand w k'' t).re) : k' = k'' := by
  obtain ⟨j, hj, h1⟩ := (strand_re_eq_iff w hk' t).1 h'
  obtain ⟨j', hj', h2⟩ := (strand_re_eq_iff w hk'' t).1 h''
  have hjj' : j = j' := by
    apply Fin.ext
    have h3 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  subst hjj'
  apply (strandPerm (w.take j)).injective
  apply Fin.ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-! ### The two strands at a crossing -/

/-- Half way through a letter the two strands that it exchanges are over the middle of their two
slots. -/
theorem strand_mid_re (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length)
    (h : (strandPerm (w.take j) k).val = (w.get j).1.val ∨
      (strandPerm (w.take j) k).val = (w.get j).1.val + 1) :
    (strand w k (j + 1 / 2)).re = (w.get j).1.val + 1 / 2 := by
  have e : ((j : ℕ) : ℝ) + 1 / 2 - j = 1 / 2 := by ring
  have hc : Real.cos (Real.pi * (1 / 2)) = 0 := by
    have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  rw [strand_eq_halfTurn w k j (by linarith) (by linarith), e]
  rcases h with h | h
  · rw [halfTurn_left_re_eq _ h, Real.smoothTransition_half, hc]
    ring
  · rw [halfTurn_right_re_eq _ h, Real.smoothTransition_half, hc]
    ring

/-- The bump of a crossing is `1` half way through the letter. -/
theorem crossBump_half : crossBump (1 / 2) = 1 := by
  have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [crossBump, Real.smoothTransition_half, this, Real.sin_pi_div_two]

/-- Half way through a letter the strand that comes from the left slot is behind the axis of the
half turn for a generator, and in front of it for the inverse of a generator. -/
theorem strand_mid_left_im (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length)
    (h : (strandPerm (w.take j) k).val = (w.get j).1.val) :
    (strand w k (j + 1 / 2)).im = bif (w.get j).2 then 1 / 2 else -(1 / 2) := by
  have e : ((j : ℕ) : ℝ) + 1 / 2 - j = 1 / 2 := by ring
  rw [strand_eq_halfTurn w k j (by linarith) (by linarith), e, halfTurn_left_im _ h,
    crossBump_half]

/-- Half way through a letter the strand that comes from the right slot is in front of the axis
of the half turn for a generator, and behind it for the inverse of a generator. -/
theorem strand_mid_right_im (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length)
    (h : (strandPerm (w.take j) k).val = (w.get j).1.val + 1) :
    (strand w k (j + 1 / 2)).im = bif (w.get j).2 then -(1 / 2) else 1 / 2 := by
  have e : ((j : ℕ) : ℝ) + 1 / 2 - j = 1 / 2 := by ring
  rw [strand_eq_halfTurn w k j (by linarith) (by linarith), e, halfTurn_right_im _ h,
    crossBump_half]

/-- The first coordinate of the point that starts on the left of a letter, as a function of the
depth, has the derivative `π` half way through the letter. -/
theorem hasDerivAt_cos_smoothTransition_mid (j c : ℝ) :
    HasDerivAt (fun t : ℝ => c - Real.cos (Real.pi * Real.smoothTransition (t - j)) / 2) Real.pi
      (j + 1 / 2) := by
  have e : j + 1 / 2 - j = 1 / 2 := by ring
  have h1 : HasDerivAt (fun t : ℝ => t - j) 1 (j + 1 / 2) := (hasDerivAt_id _).sub_const _
  have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition (t - j)) (2 * 1) (j + 1 / 2) := by
    have h := Real.smoothTransition_hasDerivAt_half
    rw [← e] at h
    exact h.comp (j + 1 / 2) h1
  have h3 := (((h2.const_mul Real.pi).cos).div_const 2).const_sub c
  have hs : Real.sin (Real.pi * Real.smoothTransition (j + 1 / 2 - j)) = 1 := by
    have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [e, Real.smoothTransition_half, this, Real.sin_pi_div_two]
  rw [hs] at h3
  have h4 : -(-1 * (Real.pi * (2 * 1)) / 2) = Real.pi := by ring
  rw [h4] at h3
  exact h3

/-- **The crossing is transversal, left strand.** At the crossing of the letter number `j` the
first coordinate of the strand that comes from the left slot increases with the speed `π`. -/
theorem hasDerivAt_strand_re_left (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length)
    (h : (strandPerm (w.take j) k).val = (w.get j).1.val) :
    HasDerivAt (fun t => (strand w k t).re) Real.pi (j + 1 / 2) := by
  have hev : (fun t => (strand w k t).re) =ᶠ[nhds (((j : ℕ) : ℝ) + 1 / 2)] fun t =>
      ((w.get j).1.val : ℝ) + 1 / 2 -
        Real.cos (Real.pi * Real.smoothTransition (t - j)) / 2 := by
    filter_upwards [Ioo_mem_nhds (a := ((j : ℕ) : ℝ)) (b := ((j : ℕ) : ℝ) + 1) (by linarith)
      (by linarith)] with t ht
    rw [strand_eq_halfTurn w k j ht.1.le ht.2.le, halfTurn_left_re_eq _ h]
  exact (hasDerivAt_cos_smoothTransition_mid _ _).congr_of_eventuallyEq hev

/-- **The crossing is transversal, right strand.** At the crossing of the letter number `j` the
first coordinate of the strand that comes from the right slot decreases with the speed `π`. -/
theorem hasDerivAt_strand_re_right (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (j : Fin w.length) (h : (strandPerm (w.take j) k).val = (w.get j).1.val + 1) :
    HasDerivAt (fun t => (strand w k t).re) (-Real.pi) (j + 1 / 2) := by
  have hev : (fun t => (strand w k t).re) =ᶠ[nhds (((j : ℕ) : ℝ) + 1 / 2)] fun t =>
      2 * (((w.get j).1.val : ℝ) + 1 / 2) - (((w.get j).1.val : ℝ) + 1 / 2 -
        Real.cos (Real.pi * Real.smoothTransition (t - j)) / 2) := by
    filter_upwards [Ioo_mem_nhds (a := ((j : ℕ) : ℝ)) (b := ((j : ℕ) : ℝ) + 1) (by linarith)
      (by linarith)] with t ht
    rw [strand_eq_halfTurn w k j ht.1.le ht.2.le, halfTurn_right_re_eq _ h]
    ring
  exact ((hasDerivAt_cos_smoothTransition_mid _ _).const_sub _).congr_of_eventuallyEq hev

end Braid
