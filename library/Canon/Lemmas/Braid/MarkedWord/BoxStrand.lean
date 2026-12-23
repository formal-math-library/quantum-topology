import Canon.Lemmas.Braid.MarkedWord.Closure
import Canon.Lemmas.Braid.BoxFamily

/-!
# The braids of a marked word whose marks have real values

A braid word in which `k` letters carry a mark instead of a sign stands for `2 ^ k` braid words.
This file joins their geometric braids in one family of braids in the box: when the mark `j` has
the real value `m j`, the two strands of its letter turn about each other on an ellipse whose
second half-axis is `|m j| / 2`, so that the value `1` gives the generator, the value `-1` its
inverse and the value `0` a double point half way through the letter.

## Main definitions and results

* `Braid.MarkedWord.boxStrand w m κ s`: the place of the strand `κ` at the depth `s` when the
  marks of `w` have the values `m`.
* `Braid.MarkedWord.boxStrand_cubeCorner`: at a corner of the cube it is the strand of the braid
  word with the signs of the corner.
* `Braid.MarkedWord.isBraidFamily_boxStrand`: for the values of absolute value less than `2`
  these braids can be put in the place of the braid of any word with the same permutation.
* `Braid.MarkedWord.boxStrand_eq_imp`: two strands meet only half way through a letter that
  exchanges them and whose sign has the value zero.
* `Braid.MarkedWord.boxStrand_slotAt`, `Braid.MarkedWord.hasDerivAt_boxStrand_re`: the two
  strands of a letter half way through it, and the speed of their first coordinates there.
-/

open scoped ContDiff

noncomputable section

namespace Braid

namespace MarkedWord

open Vassiliev BoxFamily

variable {n k : ℕ}

/-- Inside the letter number `l` the second coordinate of a strand of the word with the signs
`ε` is the sign of the letter times that of the half turn of the generator. -/
theorem strand_resolve_im (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (l : Fin w.length)
    {t : ℝ} (h0 : (l : ℝ) ≤ t) (h1 : t ≤ l + 1) :
    (strand (w.resolve ε) κ t).im = markSign (cubeCorner 1 ε) (w.get l).2 *
      (halfTurn ((w.get l).1, true) (strandPerm (w.top.take l) κ) (t - l)).im := by
  have h := strand_im_eq_sign_mul (w.resolve ε) κ (l.cast (length_resolve w ε).symm) (t := t)
    (by simpa using h0) (by simpa using h1)
  rw [h, get_resolve, strandPerm_take_resolve, sign_elim_eq_markSign]
  simp

/-- Above the top the strands of all the words of a marked word are on the real axis. -/
theorem strand_resolve_im_of_nonpos (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) {t : ℝ}
    (ht : t ≤ 0) : (strand (w.resolve ε) κ t).im = 0 := by
  rw [strand_of_nonpos _ _ ht, Complex.natCast_im]

/-- Below the bottom the strands of all the words of a marked word are on the real axis. -/
theorem strand_resolve_im_of_length_le (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n)
    {t : ℝ} (ht : (w.length : ℝ) ≤ t) : (strand (w.resolve ε) κ t).im = 0 := by
  rw [strand_of_length_le _ _ (by simpa using ht), Complex.natCast_im]

/-- A depth between the top and the bottom of a word lies inside a letter. -/
theorem exists_letter (w : MarkedWord n k) {t : ℝ} (h0 : 0 < t) (h1 : t < w.length) :
    ∃ l : Fin w.length, (l : ℝ) ≤ t ∧ t ≤ l + 1 := by
  have hfl : ⌊t⌋₊ < w.length := by
    rw [Nat.floor_lt h0.le]
    exact h1
  exact ⟨⟨_, hfl⟩, Nat.floor_le h0.le, (Nat.lt_floor_add_one _).le⟩

/-- The place, at the depth `s`, of the strand `κ` of the braid of a marked word whose marks
have the real values `m`: the first coordinate is that of the strand of the generator word, and
the second coordinate is that of the generator word, corrected for every mark `j` by the multiple
`(1 - m j) / 2` of the change that the change of the sign of the mark `j` causes. The depth `s`
runs from `0` at the top of the word to `1` at its bottom. -/
def boxStrand (w : MarkedWord n k) (m : Fin k → ℝ) (κ : Fin n) (s : ℝ) : ℂ :=
  ⟨(strand w.top κ (w.length * s)).re,
    (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
      ((strand (w.resolve (flip j)) κ (w.length * s)).im - (strand w.top κ (w.length * s)).im)⟩

theorem boxStrand_re (w : MarkedWord n k) (m : Fin k → ℝ) (κ : Fin n) (s : ℝ) :
    (boxStrand w m κ s).re = (strand w.top κ (w.length * s)).re := rfl

/-- Inside the letter number `l` the second coordinate of a strand is the value of the sign of
the letter times the second coordinate of the half turn of the generator. -/
theorem boxStrand_im (w : MarkedWord n k) (m : Fin k → ℝ) (κ : Fin n) (l : Fin w.length) {s : ℝ}
    (h0 : (l : ℝ) ≤ w.length * s) (h1 : (w.length : ℝ) * s ≤ l + 1) :
    (boxStrand w m κ s).im = markSign m (w.get l).2 *
      (halfTurn ((w.get l).1, true) (strandPerm (w.top.take l) κ) (w.length * s - l)).im := by
  have ht : (strand w.top κ (w.length * s)).im =
      markSign (cubeCorner 1 fun _ => true) (w.get l).2 *
        (halfTurn ((w.get l).1, true) (strandPerm (w.top.take l) κ) (w.length * s - l)).im :=
    strand_resolve_im w (fun _ => true) κ l h0 h1
  show (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
      ((strand (w.resolve (flip j)) κ (w.length * s)).im -
        (strand w.top κ (w.length * s)).im) = _
  rw [ht, markSign_eq_sum m, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [strand_resolve_im w (flip j) κ l h0 h1]
  ring

/-- Above the top of the word the strands are at the points where they start. -/
theorem boxStrand_of_nonpos (w : MarkedWord n k) (m : Fin k → ℝ) (κ : Fin n) {s : ℝ}
    (hs : s ≤ 0) : boxStrand w m κ s = (κ.val : ℂ) := by
  have ht : (w.length : ℝ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs
  have h0 : ∀ ε : Fin k → Bool, (strand (w.resolve ε) κ (w.length * s)).im = 0 := fun ε =>
    strand_resolve_im_of_nonpos w ε κ ht
  apply Complex.ext
  · rw [boxStrand_re, strand_of_nonpos _ _ ht]
  · show (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
        ((strand (w.resolve (flip j)) κ (w.length * s)).im -
          (strand w.top κ (w.length * s)).im) = _
    have h0' : (strand w.top κ (w.length * s)).im = 0 := h0 _
    simp [h0, h0']

/-- Below the bottom of the word the strands are at the points where they end. -/
theorem boxStrand_of_one_le (w : MarkedWord n k) (m : Fin k → ℝ) (κ : Fin n) {s : ℝ}
    (hs : 1 ≤ s) : boxStrand w m κ s = ((w.perm κ).val : ℂ) := by
  have ht : (w.length : ℝ) ≤ w.length * s :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hs
  have h0 : ∀ ε : Fin k → Bool, (strand (w.resolve ε) κ (w.length * s)).im = 0 := fun ε =>
    strand_resolve_im_of_length_le w ε κ ht
  apply Complex.ext
  · rw [boxStrand_re, strand_of_length_le _ _ (by simpa using ht)]
    rfl
  · show (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
        ((strand (w.resolve (flip j)) κ (w.length * s)).im -
          (strand w.top κ (w.length * s)).im) = _
    have h0' : (strand w.top κ (w.length * s)).im = 0 := h0 _
    simp [h0, h0']

/-- At a corner of the cube the strands are those of the braid word with the signs of the
corner. -/
theorem boxStrand_cubeCorner (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (s : ℝ) :
    boxStrand w (cubeCorner 1 ε) κ s = strand (w.resolve ε) κ (w.length * s) := by
  apply Complex.ext
  · exact strand_re_eq_of_map_fst_eq (by simp [resolve, top]) κ _
  · rcases le_or_gt ((w.length : ℝ) * s) 0 with ht | ht
    · have hz : ∀ ε' : Fin k → Bool, (strand (w.resolve ε') κ (w.length * s)).im = 0 :=
        fun ε' => strand_resolve_im_of_nonpos w ε' κ ht
      have hz' : (strand w.top κ (w.length * s)).im = 0 := hz _
      show (strand w.top κ (w.length * s)).im + ∑ j, (1 - cubeCorner 1 ε j) / 2 *
          ((strand (w.resolve (flip j)) κ (w.length * s)).im -
            (strand w.top κ (w.length * s)).im) = _
      simp [hz, hz']
    · rcases le_or_gt (w.length : ℝ) (w.length * s) with ht' | ht'
      · have hz : ∀ ε' : Fin k → Bool, (strand (w.resolve ε') κ (w.length * s)).im = 0 :=
          fun ε' => strand_resolve_im_of_length_le w ε' κ ht'
        have hz' : (strand w.top κ (w.length * s)).im = 0 := hz _
        show (strand w.top κ (w.length * s)).im + ∑ j, (1 - cubeCorner 1 ε j) / 2 *
            ((strand (w.resolve (flip j)) κ (w.length * s)).im -
              (strand w.top κ (w.length * s)).im) = _
        simp [hz, hz']
      · obtain ⟨l, h0, h1⟩ := exists_letter w ht ht'
        rw [boxStrand_im w _ κ l h0 h1, strand_resolve_im w ε κ l h0 h1]

/-- The strands depend smoothly on the values of the marks and on the depth. -/
theorem contDiff_boxStrand (w : MarkedWord n k) (κ : Fin n) :
    ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => boxStrand w p.1 κ p.2 := by
  have hs : ∀ v : List (Fin (n - 1) × Bool),
      ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => strand v κ (w.length * p.2) := fun v =>
    (contDiff_strand v κ).comp (contDiff_const.mul contDiff_snd)
  have hre : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => (strand w.top κ (w.length * p.2)).re :=
    Complex.reCLM.contDiff.comp (hs _)
  have him : ∀ v : List (Fin (n - 1) × Bool),
      ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => (strand v κ (w.length * p.2)).im := fun v =>
    Complex.imCLM.contDiff.comp (hs v)
  have him' : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ =>
      (strand w.top κ (w.length * p.2)).im + ∑ j, (1 - p.1 j) / 2 *
        ((strand (w.resolve (flip j)) κ (w.length * p.2)).im -
          (strand w.top κ (w.length * p.2)).im) := by
    refine (him _).add (ContDiff.sum fun j _ => ?_)
    exact ((contDiff_const.sub ((contDiff_apply ℝ ℝ j).comp contDiff_fst)).div_const 2).mul
      ((him _).sub (him _))
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him')

/-- The value of the sign of a letter is at most `2` in absolute value when the values of the
marks are. -/
theorem abs_markSign_le {m : Fin k → ℝ} (hm : ∀ j, |m j| < 2) (x : Bool ⊕ Fin k) :
    |markSign m x| ≤ 2 := by
  cases x with
  | inl b => cases b <;> simp [markSign]
  | inr j => exact (hm j).le

/-- **The braids of a marked word form a braid family.** When the marks have real values of
absolute value less than `2`, the braid of a marked word can be put in the place of the braid of
any word with the same permutation of the strands. -/
theorem isBraidFamily_boxStrand (w : MarkedWord n k) {w₀ : List (Fin (n - 1) × Bool)}
    (hperm : w.perm = strandPerm w₀) :
    IsBraidFamily w₀ {m : Fin k → ℝ | ∀ j, |m j| < 2} (boxStrand w) where
  smooth := contDiff_boxStrand w
  top m κ s hs := by
    rw [boxStrand_of_nonpos w m κ hs,
      strand_of_nonpos w₀ κ (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
  bot m κ s hs := by
    rw [boxStrand_of_one_le w m κ hs,
      strand_of_length_le w₀ κ (le_mul_of_one_le_right (Nat.cast_nonneg _) hs), hperm]
  re_mem m _ κ s := strand_re_mem w.top κ _
  abs_im_le m hm κ s := by
    rcases le_or_gt ((w.length : ℝ) * s) 0 with ht | ht
    · have hs : s ≤ 0 ∨ (w.length : ℝ) = 0 := by
        by_contra hcon
        rw [not_or, not_le] at hcon
        have hpos : (0 : ℝ) < w.length := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hcon.2)
        nlinarith [mul_pos hpos hcon.1]
      have him : (boxStrand w m κ s).im = 0 := by
        have hz : ∀ ε' : Fin k → Bool, (strand (w.resolve ε') κ (w.length * s)).im = 0 :=
          fun ε' => strand_resolve_im_of_nonpos w ε' κ ht
        have hz' : (strand w.top κ (w.length * s)).im = 0 := hz _
        show (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
            ((strand (w.resolve (flip j)) κ (w.length * s)).im -
              (strand w.top κ (w.length * s)).im) = _
        simp [hz, hz']
      rw [him, abs_zero]
      exact zero_le_one
    · rcases le_or_gt (w.length : ℝ) (w.length * s) with ht' | ht'
      · have him : (boxStrand w m κ s).im = 0 := by
          have hz : ∀ ε' : Fin k → Bool, (strand (w.resolve ε') κ (w.length * s)).im = 0 :=
            fun ε' => strand_resolve_im_of_length_le w ε' κ ht'
          have hz' : (strand w.top κ (w.length * s)).im = 0 := hz _
          show (strand w.top κ (w.length * s)).im + ∑ j, (1 - m j) / 2 *
              ((strand (w.resolve (flip j)) κ (w.length * s)).im -
                (strand w.top κ (w.length * s)).im) = _
          simp [hz, hz']
        rw [him, abs_zero]
        exact zero_le_one
      · obtain ⟨l, h0, h1⟩ := exists_letter w ht ht'
        rw [boxStrand_im w m κ l h0 h1, abs_mul]
        have h2 := abs_markSign_le hm (w.get l).2
        have h3 := halfTurn_abs_im_le ((w.get l).1, true) (strandPerm (w.top.take l) κ)
          (w.length * s - l)
        nlinarith [abs_nonneg (markSign m (w.get l).2),
          abs_nonneg (halfTurn ((w.get l).1, true) (strandPerm (w.top.take l) κ)
            (w.length * s - l)).im]

/-- A strand that is, at the top of the letter number `l`, in the left slot of the letter (`b`
true) or in its right slot (`b` false) is the strand `slotAt l b`. -/
theorem eq_slotAt (w : MarkedWord n k) (l : Fin w.length) (b : Bool) {κ : Fin n}
    (h : (strandPerm (w.top.take l) κ).val = (w.get l).1.val + if b then 0 else 1) :
    κ = w.slotAt l b := by
  apply (strandPerm (w.top.take l)).injective
  apply Fin.ext
  rw [h, strandPerm_take_slotAt]

/-- **The strands half way through a letter.** Half way through the letter number `l` the two
strands that it exchanges are over the middle of their slots, the strand from the left slot
behind the middle and the strand from the right slot in front of it, at the distance half the
value of the sign of the letter. -/
theorem boxStrand_slotAt (w : MarkedWord n k) (m : Fin k → ℝ) (l : Fin w.length) (b : Bool)
    {s : ℝ} (hs : (w.length : ℝ) * s = l + 1 / 2) :
    boxStrand w m (w.slotAt l b) s =
      ⟨(w.get l).1.val + 1 / 2, markSign m (w.get l).2 * if b then 1 / 2 else -(1 / 2)⟩ := by
  have hslot := strandPerm_take_slotAt w l b
  have hslot' : (strandPerm (w.top.take (l.cast (length_top w).symm)) (w.slotAt l b)).val =
      (w.top.get (l.cast (length_top w).symm)).1.val + if b then 0 else 1 := by
    rw [get_top_fst]
    exact hslot
  apply Complex.ext
  · rw [boxStrand_re, hs]
    have h := strand_mid_re w.top (w.slotAt l b) (l.cast (length_top w).symm) (by
      cases b
      · exact Or.inr (by simpa using hslot')
      · exact Or.inl (by simpa using hslot'))
    rw [get_top_fst] at h
    exact h
  · rw [boxStrand_im w m _ l (by rw [hs]; linarith) (by rw [hs]; linarith)]
    have e : (w.length : ℝ) * s - l = 1 / 2 := by rw [hs]; ring
    rw [e]
    cases b
    · rw [halfTurn_right_im _ (by simpa using hslot), crossBump_half]
      simp
    · rw [halfTurn_left_im _ (by simpa using hslot), crossBump_half]
      simp

/-- **Where two strands meet.** Two different strands of the braid of a marked word whose marks
have real values are at the same place at the depth `s` only if `s` is half way through a
letter that exchanges them and whose sign has the value zero. -/
theorem boxStrand_eq_imp (w : MarkedWord n k) (m : Fin k → ℝ) {κ κ' : Fin n} (hκ : κ ≠ κ')
    {s : ℝ} (h : boxStrand w m κ s = boxStrand w m κ' s) :
    ∃ (l : Fin w.length) (b : Bool), (w.length : ℝ) * s = l + 1 / 2 ∧ κ = w.slotAt l b ∧
      κ' = w.slotAt l (!b) ∧ markSign m (w.get l).2 = 0 := by
  have hre : (boxStrand w m κ s).re = (boxStrand w m κ' s).re := congrArg Complex.re h
  obtain ⟨j, hj, hside⟩ := (strand_re_eq_iff w.top hκ _).1 hre
  set l : Fin w.length := j.cast (length_top w) with hl
  have hjl : j = l.cast (length_top w).symm := rfl
  have hg : (w.top.get j).1 = (w.get l).1 := by
    rw [hjl]
    exact get_top_fst w l
  have hjv : (j : ℕ) = (l : ℕ) := rfl
  rw [hg, hjv] at hside
  have hs : (w.length : ℝ) * s = l + 1 / 2 := by
    rw [hj]
    rfl
  have key : ∀ (b : Bool) (κ κ' : Fin n), boxStrand w m κ s = boxStrand w m κ' s →
      (strandPerm (w.top.take l) κ).val = (w.get l).1.val + (if b then 0 else 1) →
      (strandPerm (w.top.take l) κ').val = (w.get l).1.val + (if !b then 0 else 1) →
      κ = w.slotAt l b ∧ κ' = w.slotAt l (!b) ∧ markSign m (w.get l).2 = 0 := by
    intro b κ κ' h h1 h2
    have e1 := eq_slotAt w l b h1
    have e2 := eq_slotAt w l (!b) h2
    refine ⟨e1, e2, ?_⟩
    have him := congrArg Complex.im h
    rw [e1, e2, boxStrand_slotAt w m l b hs, boxStrand_slotAt w m l (!b) hs] at him
    have him' : markSign m (w.get l).2 * (if b then 1 / 2 else -(1 / 2)) =
        markSign m (w.get l).2 * (if !b then 1 / 2 else -(1 / 2)) := him
    generalize markSign m (w.get l).2 = x at him' ⊢
    cases b <;> simp at him' <;> linarith
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨e1, e2, e3⟩ := key true κ κ' h (by simpa using h1) (by simpa using h2)
    exact ⟨l, true, hs, e1, e2, e3⟩
  · obtain ⟨e1, e2, e3⟩ := key false κ κ' h (by simpa using h1) (by simpa using h2)
    exact ⟨l, false, hs, e1, e2, e3⟩

/-- **The speed of the strands half way through a letter.** Half way through the letter number
`l` the first coordinate of the strand from the left slot grows, and that of the strand from the
right slot decreases, at the speed `π` times the length of the word. -/
theorem hasDerivAt_boxStrand_re (w : MarkedWord n k) (m : Fin k → ℝ) (l : Fin w.length)
    (b : Bool) {s : ℝ} (hs : (w.length : ℝ) * s = l + 1 / 2) :
    HasDerivAt (fun s => (boxStrand w m (w.slotAt l b) s).re)
      ((if b then Real.pi else -Real.pi) * w.length) s := by
  have hslot : (strandPerm (w.top.take (l.cast (length_top w).symm)) (w.slotAt l b)).val =
      (w.top.get (l.cast (length_top w).symm)).1.val + if b then 0 else 1 := by
    rw [get_top_fst]
    exact strandPerm_take_slotAt w l b
  have hmul : HasDerivAt (fun s : ℝ => (w.length : ℝ) * s) (w.length : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (w.length : ℝ)
  have hpt : (((l.cast (length_top w).symm : Fin w.top.length) : ℕ) : ℝ) + 1 / 2 =
      (w.length : ℝ) * s := by
    rw [hs]
    rfl
  cases b
  · have h := hasDerivAt_strand_re_right w.top (w.slotAt l false) (l.cast (length_top w).symm)
      (by simpa using hslot)
    rw [hpt] at h
    exact h.comp s hmul
  · have h := hasDerivAt_strand_re_left w.top (w.slotAt l true) (l.cast (length_top w).symm)
      (by simpa using hslot)
    rw [hpt] at h
    exact h.comp s hmul

end MarkedWord

end Braid
