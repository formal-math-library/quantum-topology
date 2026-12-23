import Canon.Lemmas.Braid.BoxWord
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ShortCircuitClosure.Doubling

/-!
# The doubled word in layers

The doubled word of a braid word `w` on `k + 1` strands (`Braid.doubleWord`) is a word on
`2 k + 1` strands in which the strands of the even slots perform `w` while each of them passes
the strands of the odd slots on one and the same side. This file deforms the geometric braid of
the doubled word, inside the box of the braids and without touching a knot outside the box, into
its *layered form* `Braid.layered`: the strands of the even slots perform the geometric braid of
`w` itself in one layer, with the slots at twice their distance, and the strands of the odd
slots are vertical in the picture, in another layer.

The deformation has two steps, each a family of braids with disjoint strands
(`Braid.BoxFamily.IsBraidFamily`). First the time is changed, the braid is squeezed and the two
kinds of strands are pushed apart (`Braid.BoxFamily.pushFamily`); the strands stay disjoint
because an even strand is pushed to the side on which it passes the odd strands. Then the
separated braid is moved to the layered form along straight lines
(`Braid.BoxFamily.straightFamily`); the two forms have the same order pattern
(`Braid.SameOrderPattern`) at every depth.

## Main definitions

* `Braid.layered w c σ α β`: the layered form of the doubled word of `w`.
* `Braid.IsLayerProfile a c σ α β`: the conditions on the thickness `c`, the change of time `σ`
  and the two depths `α`, `β`; `Braid.IsLayerProfile.of_bump` gives profiles.

## Main results

* `Braid.doubleWord_induction`: induction over the letters of a doubled word.
* `Braid.strand_doubleWord_im_le_of_re_eq`: an even strand passes the odd strands on one side.
* `Braid.strand_doubleWord_oddStrand_re_mem`: an odd strand stays next to its slot.
* `Braid.sameOrderPattern_doubleWord`: the even strands move like the strands of the word.
* `Braid.BoxFamily.isotopicB_layered`: the knot with the doubled word in the box is isotopic to
  the knot with the layered form in the box.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Braid

variable {k : ℕ}

/-! ### Odd strands and the letters of a doubled letter -/

/-- The odd strands: the strand `2 * q + 1` of `2 * k + 1` strands, between the even strands
`q` and `q + 1`. -/
def oddStrand (k : ℕ) (q : Fin k) : Fin (2 * k + 1) :=
  ⟨2 * q.val + 1, by have := q.isLt; omega⟩

@[simp] theorem oddStrand_val (q : Fin k) : (oddStrand k q).val = 2 * q.val + 1 := rfl

/-- Every strand is an even strand or an odd strand. -/
theorem exists_evenStrand_or_oddStrand (i : Fin (2 * k + 1)) :
    (∃ p, i = evenStrand k p) ∨ ∃ q, i = oddStrand k q := by
  rcases Nat.even_or_odd' i.val with ⟨m, hm | hm⟩
  · exact Or.inl ⟨⟨m, by have := i.isLt; omega⟩, Fin.ext hm⟩
  · exact Or.inr ⟨⟨m, by have := i.isLt; omega⟩, Fin.ext hm⟩

/-- The letter index `2 j` of the crossing of the slots `2 j` and `2 j + 1`. -/
def evenLetter (j : Fin (k + 1 - 1)) : Fin (2 * k + 1 - 1) :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

/-- The letter index `2 j + 1` of the crossing of the slots `2 j + 1` and `2 j + 2`. -/
def oddLetter (j : Fin (k + 1 - 1)) : Fin (2 * k + 1 - 1) :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

/-- The three letters that double the letter `x = (j, b)`: the strand in the slot `2 j` crosses
the strand in the slot `2 j + 1` with the sign `a`, then the strand in the slot `2 j + 2` with
the sign `b`, and the latter crosses the strand of the odd slot back with the sign opposite to
`a`. -/
theorem doubleLetter_eq (a : Bool) (x : Fin (k + 1 - 1) × Bool) :
    doubleLetter a x = [(evenLetter x.1, a), (oddLetter x.1, x.2), (evenLetter x.1, !a)] := rfl

@[simp] theorem length_doubleLetter (a : Bool) (x : Fin (k + 1 - 1) × Bool) :
    (doubleLetter a x).length = 3 := rfl

/-! ### The permutation of a doubled letter -/

/-- The slot of a strand after the crossing of the slots `2 j` and `2 j + 1`. -/
theorem adjSwap_evenLetter_val (j : Fin (k + 1 - 1)) (i : Fin (2 * k + 1)) :
    (BraidGroup.adjSwap (2 * k + 1) (evenLetter j) i).val =
      if i.val = 2 * j.val then 2 * j.val + 1
      else if i.val = 2 * j.val + 1 then 2 * j.val else i.val := by
  rw [adjSwap_val]
  rfl

/-- The slot of a strand after the crossing of the slots `2 j + 1` and `2 j + 2`. -/
theorem adjSwap_oddLetter_val (j : Fin (k + 1 - 1)) (i : Fin (2 * k + 1)) :
    (BraidGroup.adjSwap (2 * k + 1) (oddLetter j) i).val =
      if i.val = 2 * j.val + 1 then 2 * j.val + 2
      else if i.val = 2 * j.val + 2 then 2 * j.val + 1 else i.val := by
  rw [adjSwap_val]
  rfl

/-- The slot of a strand after the first two of the three letters that double `(j, b)`. -/
theorem adjSwap_oddLetter_adjSwap_evenLetter_val (j : Fin (k + 1 - 1)) (i : Fin (2 * k + 1)) :
    (BraidGroup.adjSwap (2 * k + 1) (oddLetter j)
        (BraidGroup.adjSwap (2 * k + 1) (evenLetter j) i)).val =
      if i.val = 2 * j.val then 2 * j.val + 2
      else if i.val = 2 * j.val + 1 then 2 * j.val
      else if i.val = 2 * j.val + 2 then 2 * j.val + 1 else i.val := by
  rw [adjSwap_oddLetter_val, adjSwap_evenLetter_val]
  split_ifs <;> omega

/-- The three letters that double `(j, b)` exchange the strands of the slots `2 j` and
`2 j + 2`. -/
theorem strandPerm_doubleLetter_val (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (i : Fin (2 * k + 1)) :
    (strandPerm (doubleLetter a x) i).val =
      if i.val = 2 * x.1.val then 2 * x.1.val + 2
      else if i.val = 2 * x.1.val + 2 then 2 * x.1.val else i.val := by
  simp only [doubleLetter_eq, strandPerm_cons, strandPerm_nil, one_mul, Equiv.Perm.mul_apply]
  rw [adjSwap_evenLetter_val, adjSwap_oddLetter_adjSwap_evenLetter_val]
  split_ifs <;> omega

/-- The three letters that double the letter `(j, b)` move the strands of the even slots like
the transposition of `j` and `j + 1`. -/
theorem strandPerm_doubleLetter_evenStrand (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (p : Fin (k + 1)) :
    strandPerm (doubleLetter a x) (evenStrand k p) =
      evenStrand k (BraidGroup.adjSwap (k + 1) x.1 p) := by
  apply Fin.ext
  rw [strandPerm_doubleLetter_val, evenStrand_val, evenStrand_val, adjSwap_val]
  split_ifs <;> omega

/-- The three letters that double a letter bring the strands of the odd slots back. -/
theorem strandPerm_doubleLetter_oddStrand (a : Bool) (x : Fin (k + 1 - 1) × Bool) (q : Fin k) :
    strandPerm (doubleLetter a x) (oddStrand k q) = oddStrand k q := by
  apply Fin.ext
  rw [strandPerm_doubleLetter_val, oddStrand_val]
  split_ifs <;> omega

/-! ### Induction over the letters -/

/-- **Induction over the letters of a doubled word.** A property of the positions of the strands
of the doubled word in the even slots, of those in the odd slots and of the strands of the word
itself, at three times the time, that does not depend on the numbering of the strands of the
word, holds at all times if it holds for the strands at rest and during every letter. -/
theorem doubleWord_induction (a : Bool)
    {P : (Fin (k + 1) → ℂ) → (Fin k → ℂ) → (Fin (k + 1) → ℂ) → Prop}
    (hperm : ∀ (E : Fin (k + 1) → ℂ) (O : Fin k → ℂ) (Z : Fin (k + 1) → ℂ)
      (π : Equiv.Perm (Fin (k + 1))), P E O Z → P (E ∘ π) O (Z ∘ π))
    (hnil : P (fun p => ((evenStrand k p).val : ℂ)) (fun q => ((oddStrand k q).val : ℂ))
      fun p => (p.val : ℂ))
    (hblock : ∀ (x : Fin (k + 1 - 1) × Bool) (τ : ℝ), τ ≤ 1 →
      P (fun p => strand (doubleLetter a x) (evenStrand k p) (3 * τ))
        (fun q => strand (doubleLetter a x) (oddStrand k q) (3 * τ)) fun p => halfTurn x p τ)
    (w : List (Fin (k + 1 - 1) × Bool)) (τ : ℝ) :
    P (fun p => strand (doubleWord a w) (evenStrand k p) (3 * τ))
      (fun q => strand (doubleWord a w) (oddStrand k q) (3 * τ)) fun p => strand w p τ := by
  induction w generalizing τ with
  | nil => exact hnil
  | cons x w ih =>
    rcases le_total τ 1 with hτ | hτ
    · have h3 : 3 * τ ≤ ((doubleLetter a x).length : ℝ) := by
        rw [length_doubleLetter]
        push_cast
        linarith
      have e1 : (fun p => strand (doubleWord a (x :: w)) (evenStrand k p) (3 * τ)) =
          fun p => strand (doubleLetter a x) (evenStrand k p) (3 * τ) :=
        funext fun p => by rw [doubleWord_cons, strand_append_of_le _ _ _ h3]
      have e2 : (fun q => strand (doubleWord a (x :: w)) (oddStrand k q) (3 * τ)) =
          fun q => strand (doubleLetter a x) (oddStrand k q) (3 * τ) :=
        funext fun q => by rw [doubleWord_cons, strand_append_of_le _ _ _ h3]
      have e3 : (fun p => strand (x :: w) p τ) = fun p => halfTurn x p τ :=
        funext fun p => strand_cons_of_le x w p hτ
      rw [e1, e2, e3]
      exact hblock x τ hτ
    · have h3 : ((doubleLetter a x).length : ℝ) ≤ 3 * τ := by
        rw [length_doubleLetter]
        push_cast
        linarith
      have h4 : 3 * τ - ((doubleLetter a x).length : ℝ) = 3 * (τ - 1) := by
        rw [length_doubleLetter]
        push_cast
        ring
      have e1 : (fun p => strand (doubleWord a (x :: w)) (evenStrand k p) (3 * τ)) =
          (fun p => strand (doubleWord a w) (evenStrand k p) (3 * (τ - 1))) ∘
            BraidGroup.adjSwap (k + 1) x.1 :=
        funext fun p => by
          rw [doubleWord_cons, strand_append_of_ge _ _ _ h3, h4,
            strandPerm_doubleLetter_evenStrand]
          rfl
      have e2 : (fun q => strand (doubleWord a (x :: w)) (oddStrand k q) (3 * τ)) =
          fun q => strand (doubleWord a w) (oddStrand k q) (3 * (τ - 1)) :=
        funext fun q => by
          rw [doubleWord_cons, strand_append_of_ge _ _ _ h3, h4,
            strandPerm_doubleLetter_oddStrand]
      have e3 : (fun p => strand (x :: w) p τ) =
          (fun p => strand w p (τ - 1)) ∘ BraidGroup.adjSwap (k + 1) x.1 :=
        funext fun p => strand_cons_of_one_le x w p hτ
      rw [e1, e2, e3]
      exact hperm _ _ _ _ (ih (τ - 1))

/-! ### The strands during the three letters of a doubled letter -/

/-- During the first of the three letters. -/
theorem strand_doubleLetter_of_le_one (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (i : Fin (2 * k + 1)) {t : ℝ} (ht : t ≤ 1) :
    strand (doubleLetter a x) i t = halfTurn (evenLetter x.1, a) i t :=
  strand_cons_of_le _ _ i ht

/-- During the second of the three letters. -/
theorem strand_doubleLetter_of_le_two (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (i : Fin (2 * k + 1)) {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    strand (doubleLetter a x) i t = halfTurn (oddLetter x.1, x.2)
      (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) i) (t - 1) := by
  rw [doubleLetter_eq, strand_cons_of_one_le _ _ i h1, strand_cons_of_le _ _ _ (by linarith)]

/-- During the third of the three letters. -/
theorem strand_doubleLetter_of_two_le (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (i : Fin (2 * k + 1)) {t : ℝ} (h2 : 2 ≤ t) :
    strand (doubleLetter a x) i t = halfTurn (evenLetter x.1, !a)
      (BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
        (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) i)) (t - 2) := by
  rw [doubleLetter_eq, strand_cons_of_one_le _ _ i (by linarith),
    strand_cons_of_one_le _ _ _ (by linarith), strand_singleton]
  congr 1
  ring

/-! ### The strands of the odd slots -/

/-- The first coordinate of a point during a letter, within one unit of its slot. -/
theorem halfTurn_re_mem_of_val {n : ℕ} (l : Fin (n - 1)) (b : Bool) (m : Fin n) (s : ℝ) :
    ((if m.val = l.val + 1 then l.val else m.val : ℕ) : ℝ) ≤ (halfTurn (l, b) m s).re ∧
      (halfTurn (l, b) m s).re ≤ ((if m.val = l.val then l.val + 1 else m.val : ℕ) : ℝ) := by
  by_cases h1 : m.val = l.val
  · have h2 : m.val ≠ l.val + 1 := by omega
    have h := halfTurn_left_re (l, b) h1 s
    rw [if_neg h2, if_pos h1, h1]
    push_cast
    exact h
  · by_cases h2 : m.val = l.val + 1
    · have h := halfTurn_right_re (l, b) h2 s
      rw [if_pos h2, if_neg h1, h2]
      push_cast
      exact ⟨h.1, by linarith [h.2]⟩
    · rw [if_neg h2, if_neg h1, halfTurn_other_re (l, b) h1 h2]
      exact ⟨le_rfl, le_rfl⟩

/-- During the three letters that double a letter, the strand of the odd slot `2 q + 1` stays
between the slots `2 q` and `2 q + 1`. -/
theorem strand_doubleLetter_oddStrand_re_mem (a : Bool) (x : Fin (k + 1 - 1) × Bool) (q : Fin k)
    (t : ℝ) : 2 * (q.val : ℝ) ≤ (strand (doubleLetter a x) (oddStrand k q) t).re ∧
      (strand (doubleLetter a x) (oddStrand k q) t).re ≤ 2 * (q.val : ℝ) + 1 := by
  have key : ∀ (l : Fin (2 * k + 1 - 1)) (b : Bool) (m : Fin (2 * k + 1)) (s : ℝ),
      2 * q.val ≤ (if m.val = l.val + 1 then l.val else m.val) →
      (if m.val = l.val then l.val + 1 else m.val) ≤ 2 * q.val + 1 →
      2 * (q.val : ℝ) ≤ (halfTurn (l, b) m s).re ∧
        (halfTurn (l, b) m s).re ≤ 2 * (q.val : ℝ) + 1 := by
    intro l b m s h1 h2
    have h := halfTurn_re_mem_of_val l b m s
    have h1' : (2 * (q.val : ℝ)) ≤ ((if m.val = l.val + 1 then l.val else m.val : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((if m.val = l.val then l.val + 1 else m.val : ℕ) : ℝ) ≤ 2 * (q.val : ℝ) + 1 := by
      exact_mod_cast h2
    exact ⟨h1'.trans h.1, h.2.trans h2'⟩
  have hv : (oddStrand k q).val = 2 * q.val + 1 := rfl
  have hl : (evenLetter x.1).val = 2 * x.1.val := rfl
  have hl' : (oddLetter x.1).val = 2 * x.1.val + 1 := rfl
  rcases le_total t 1 with h1 | h1
  · rw [strand_doubleLetter_of_le_one a x _ h1]
    apply key <;> split_ifs <;> omega
  · rcases le_total t 2 with h2 | h2
    · rw [strand_doubleLetter_of_le_two a x _ h1 h2]
      apply key <;> rw [adjSwap_evenLetter_val] <;> split_ifs <;> omega
    · rw [strand_doubleLetter_of_two_le a x _ h2]
      apply key <;> rw [adjSwap_oddLetter_adjSwap_evenLetter_val] <;> split_ifs <;> omega

/-- In the doubled word the strand of the odd slot `2 q + 1` stays between the slots `2 q` and
`2 q + 1`. -/
theorem strand_doubleWord_oddStrand_re_mem (a : Bool) (w : List (Fin (k + 1 - 1) × Bool))
    (q : Fin k) (t : ℝ) : 2 * (q.val : ℝ) ≤ (strand (doubleWord a w) (oddStrand k q) t).re ∧
      (strand (doubleWord a w) (oddStrand k q) t).re ≤ 2 * (q.val : ℝ) + 1 := by
  have h := doubleWord_induction a
    (P := fun _ O _ => ∀ q : Fin k, 2 * (q.val : ℝ) ≤ (O q).re ∧ (O q).re ≤ 2 * (q.val : ℝ) + 1)
    (fun _ _ _ _ h => h)
    (fun q => by
      rw [Complex.natCast_re, oddStrand_val]
      push_cast
      exact ⟨by linarith, le_rfl⟩)
    (fun x τ _ q => strand_doubleLetter_oddStrand_re_mem a x q (3 * τ)) w (t / 3) q
  have e : 3 * (t / 3) = t := by ring
  rw [e] at h
  exact h

/-! ### Even strands pass odd strands on one side -/

/-- During the three letters that double a letter, where a strand of an even slot and a strand of
an odd slot have the same first coordinate, the strand of the even slot is behind the other one
if `a` is true, and in front of it otherwise. -/
theorem strand_doubleLetter_im_le_of_re_eq (a : Bool) (x : Fin (k + 1 - 1) × Bool)
    (p : Fin (k + 1)) (q : Fin k) (t : ℝ)
    (hre : (strand (doubleLetter a x) (evenStrand k p) t).re =
      (strand (doubleLetter a x) (oddStrand k q) t).re) :
    if a then (strand (doubleLetter a x) (oddStrand k q) t).im ≤
        (strand (doubleLetter a x) (evenStrand k p) t).im
    else (strand (doubleLetter a x) (evenStrand k p) t).im ≤
      (strand (doubleLetter a x) (oddStrand k q) t).im := by
  have hp : (evenStrand k p).val = 2 * p.val := rfl
  have hq : (oddStrand k q).val = 2 * q.val + 1 := rfl
  have hl : (evenLetter x.1).val = 2 * x.1.val := rfl
  have hl' : (oddLetter x.1).val = 2 * x.1.val + 1 := rfl
  rcases le_total t 1 with h1 | h1
  · rw [strand_doubleLetter_of_le_one a x _ h1, strand_doubleLetter_of_le_one a x _ h1] at hre ⊢
    have hne : evenStrand k p ≠ oddStrand k q := fun h => by
      have := congrArg Fin.val h
      omega
    obtain ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := (halfTurn_re_eq_iff _ hne t).1 hre
    · have h0 := crossBump_nonneg t
      rw [halfTurn_left_im _ e1, halfTurn_right_im _ e2]
      cases a <;> simp <;> linarith
    · exfalso
      simp only at e1
      omega
  · rcases le_total t 2 with h2 | h2
    · rw [strand_doubleLetter_of_le_two a x _ h1 h2,
        strand_doubleLetter_of_le_two a x _ h1 h2] at hre ⊢
      have hne : BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p) ≠
          BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (oddStrand k q) := fun h => by
        have := congrArg Fin.val ((BraidGroup.adjSwap _ _).injective h)
        omega
      obtain ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := (halfTurn_re_eq_iff _ hne (t - 1)).1 hre
      · exfalso
        rw [adjSwap_evenLetter_val] at e1 e2
        simp only at e1 e2
        split_ifs at e1 e2 <;> omega
      · exfalso
        rw [adjSwap_evenLetter_val] at e1 e2
        simp only at e1 e2
        split_ifs at e1 e2 <;> omega
    · rw [strand_doubleLetter_of_two_le a x _ h2, strand_doubleLetter_of_two_le a x _ h2] at hre ⊢
      have hne : BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
            (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p)) ≠
          BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
            (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (oddStrand k q)) := fun h => by
        have := congrArg Fin.val ((BraidGroup.adjSwap _ _).injective
          ((BraidGroup.adjSwap _ _).injective h))
        omega
      obtain ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := (halfTurn_re_eq_iff _ hne (t - 2)).1 hre
      · exfalso
        rw [adjSwap_oddLetter_adjSwap_evenLetter_val] at e1 e2
        simp only at e1 e2
        split_ifs at e1 e2 <;> omega
      · have h0 := crossBump_nonneg (t - 2)
        rw [halfTurn_right_im _ e1, halfTurn_left_im _ e2]
        cases a <;> simp <;> linarith

/-- **An even strand always passes an odd strand on the same side.** In the doubled word, where
a strand that starts in an even slot and a strand that starts in an odd slot have the same first
coordinate, the former is behind the latter if `a` is true, and in front of it otherwise. -/
theorem strand_doubleWord_im_le_of_re_eq (a : Bool) (w : List (Fin (k + 1 - 1) × Bool))
    (p : Fin (k + 1)) (q : Fin k) (t : ℝ)
    (hre : (strand (doubleWord a w) (evenStrand k p) t).re =
      (strand (doubleWord a w) (oddStrand k q) t).re) :
    if a then (strand (doubleWord a w) (oddStrand k q) t).im ≤
        (strand (doubleWord a w) (evenStrand k p) t).im
    else (strand (doubleWord a w) (evenStrand k p) t).im ≤
      (strand (doubleWord a w) (oddStrand k q) t).im := by
  have h := doubleWord_induction a
    (P := fun E O _ => ∀ (p : Fin (k + 1)) (q : Fin k), (E p).re = (O q).re →
      if a then (O q).im ≤ (E p).im else (E p).im ≤ (O q).im)
    (fun _ _ _ π h p q => h (π p) q)
    (fun p q h => by
      exfalso
      rw [Complex.natCast_re, Complex.natCast_re] at h
      have h' : (evenStrand k p).val = (oddStrand k q).val := by exact_mod_cast h
      rw [evenStrand_val, oddStrand_val] at h'
      omega)
    (fun x τ _ p q => strand_doubleLetter_im_le_of_re_eq a x p q (3 * τ)) w (t / 3) p q
  have e : 3 * (t / 3) = t := by ring
  rw [e] at h
  exact h hre

/-! ### The even strands move like the strands of the word -/

/-- During the three letters that double a letter `x`, at three times the time, two strands of
even slots are strictly ordered by their first coordinates, or by their second coordinates, in
the same way as the two points of the same numbers during the letter `x`. -/
theorem sameOrderPattern_doubleLetter (a : Bool) (x : Fin (k + 1 - 1) × Bool) (τ : ℝ) :
    SameOrderPattern (fun p => strand (doubleLetter a x) (evenStrand k p) (3 * τ))
      fun p => halfTurn x p τ := by
  have hl : (evenLetter x.1).val = 2 * x.1.val := rfl
  have hl' : (oddLetter x.1).val = 2 * x.1.val + 1 := rfl
  have key : ∀ p p' : Fin (k + 1), p < p' →
      0 < ((strand (doubleLetter a x) (evenStrand k p) (3 * τ)).re -
          (strand (doubleLetter a x) (evenStrand k p') (3 * τ)).re) *
        ((halfTurn x p τ).re - (halfTurn x p' τ).re) ∨
      0 < ((strand (doubleLetter a x) (evenStrand k p) (3 * τ)).im -
          (strand (doubleLetter a x) (evenStrand k p') (3 * τ)).im) *
        ((halfTurn x p τ).im - (halfTurn x p' τ).im) := by
    intro p p' hpp'
    have hlt : p.val < p'.val := hpp'
    have hp : (evenStrand k p).val = 2 * p.val := rfl
    have hp' : (evenStrand k p').val = 2 * p'.val := rfl
    by_cases hex : p.val = x.1.val ∧ p'.val = x.1.val + 1
    · obtain ⟨e1, e2⟩ := hex
      rcases le_or_gt τ (1 / 3) with c1 | c1
      · -- the first letter: the strand `p` crosses the odd strand
        left
        have ht : 3 * τ ≤ 1 := by linarith
        have hE := (halfTurn_re_mem_of_val (evenLetter x.1) a (evenStrand k p) (3 * τ)).2
        have hE' := (halfTurn_re_mem_of_val (evenLetter x.1) a (evenStrand k p') (3 * τ)).1
        rw [if_pos (by omega)] at hE
        rw [if_neg (by omega)] at hE'
        have hc : (((evenLetter x.1).val + 1 : ℕ) : ℝ) + 1 ≤ ((evenStrand k p').val : ℝ) := by
          exact_mod_cast (by omega : (evenLetter x.1).val + 1 + 1 ≤ (evenStrand k p').val)
        have hZ := halfTurn_re_lt_of_smoothTransition_lt x e1 e2
          (Real.smoothTransition_lt_half (by linarith : τ < 1 / 2))
        rw [strand_doubleLetter_of_le_one a x _ ht, strand_doubleLetter_of_le_one a x _ ht]
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases lt_or_ge τ (2 / 3) with c2 | c2
        · -- the second letter: the strands `p` and `p'` cross
          right
          have h1 : 1 ≤ 3 * τ := by linarith
          have h2 : 3 * τ ≤ 2 := by linarith
          have m1 : (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p)).val =
              (oddLetter x.1).val := by
            rw [adjSwap_evenLetter_val]
            split_ifs <;> omega
          have m2 : (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p')).val =
              (oddLetter x.1).val + 1 := by
            rw [adjSwap_evenLetter_val]
            split_ifs <;> omega
          have hE : if x.2 then _ else _ := halfTurn_im_lt (oddLetter x.1, x.2) m1 m2
            (by linarith : 0 < 3 * τ - 1) (by linarith : 3 * τ - 1 < 1)
          have hZ := halfTurn_im_lt x e1 e2 (by linarith : 0 < τ) (by linarith : τ < 1)
          rw [strand_doubleLetter_of_le_two a x _ h1 h2, strand_doubleLetter_of_le_two a x _ h1 h2]
          cases hb : x.2
          · rw [hb] at hE hZ
            simp only [Bool.false_eq_true, if_false] at hE hZ
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · rw [hb] at hE hZ
            simp only [if_true] at hE hZ
            exact mul_pos (by linarith) (by linarith)
        · -- the third letter: the strand `p'` crosses the odd strand
          left
          have h2 : 2 ≤ 3 * τ := by linarith
          have m1 : (BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
              (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p))).val =
              (evenLetter x.1).val + 2 := by
            rw [adjSwap_oddLetter_adjSwap_evenLetter_val]
            split_ifs <;> omega
          have m2 : (BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
              (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p'))).val =
              (evenLetter x.1).val + 1 := by
            rw [adjSwap_oddLetter_adjSwap_evenLetter_val]
            split_ifs <;> omega
          have hZ := halfTurn_re_lt_of_lt_smoothTransition x e1 e2
            (Real.half_lt_smoothTransition (by linarith : 1 / 2 < τ))
          rw [strand_doubleLetter_of_two_le a x _ h2, strand_doubleLetter_of_two_le a x _ h2]
          generalize BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
            (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p)) = m at m1 ⊢
          generalize BraidGroup.adjSwap (2 * k + 1) (oddLetter x.1)
            (BraidGroup.adjSwap (2 * k + 1) (evenLetter x.1) (evenStrand k p')) = m' at m2 ⊢
          have hE := (halfTurn_re_mem_of_val (evenLetter x.1) (!a) m (3 * τ - 2)).1
          have hE' := (halfTurn_re_mem_of_val (evenLetter x.1) (!a) m' (3 * τ - 2)).2
          rw [if_neg (by omega), m1] at hE
          rw [if_neg (by omega), m2] at hE'
          push_cast at hE hE'
          exact mul_pos (by linarith) (by linarith)
    · left
      have hZ := halfTurn_re_lt_of_lt x hpp' hex τ
      have hE : (strand (doubleLetter a x) (evenStrand k p) (3 * τ)).re <
          (strand (doubleLetter a x) (evenStrand k p') (3 * τ)).re := by
        rcases le_total (3 * τ) 1 with h1 | h1
        · rw [strand_doubleLetter_of_le_one a x _ h1, strand_doubleLetter_of_le_one a x _ h1]
          refine halfTurn_re_lt_of_lt _ (Fin.lt_def.2 (by omega)) ?_ _
          simp only
          omega
        · rcases le_total (3 * τ) 2 with h2 | h2
          · rw [strand_doubleLetter_of_le_two a x _ h1 h2,
              strand_doubleLetter_of_le_two a x _ h1 h2]
            refine halfTurn_re_lt_of_lt _ (Fin.lt_def.2 ?_) ?_ _
            · rw [adjSwap_evenLetter_val, adjSwap_evenLetter_val]
              split_ifs <;> omega
            · simp only
              rw [adjSwap_evenLetter_val, adjSwap_evenLetter_val]
              split_ifs <;> omega
          · rw [strand_doubleLetter_of_two_le a x _ h2, strand_doubleLetter_of_two_le a x _ h2]
            refine halfTurn_re_lt_of_lt _ (Fin.lt_def.2 ?_) ?_ _
            · rw [adjSwap_oddLetter_adjSwap_evenLetter_val,
                adjSwap_oddLetter_adjSwap_evenLetter_val]
              split_ifs <;> omega
            · simp only
              rw [adjSwap_oddLetter_adjSwap_evenLetter_val,
                adjSwap_oddLetter_adjSwap_evenLetter_val]
              split_ifs <;> omega
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  intro p p' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key p p' h
  · rcases key p' p h with h1 | h1
    · exact Or.inl (by simp only; linarith)
    · exact Or.inr (by simp only; linarith)

/-- **The even strands of the doubled word move like the strands of the word.** At three times
the time, two strands of the doubled word that start in even slots are strictly ordered by their
first coordinates, or by their second coordinates, in the same way as the two strands of the word
with the same numbers. -/
theorem sameOrderPattern_doubleWord (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (τ : ℝ) :
    SameOrderPattern (fun p => strand (doubleWord a w) (evenStrand k p) (3 * τ))
      fun p => strand w p τ :=
  doubleWord_induction a (P := fun E _ Z => SameOrderPattern E Z)
    (fun _ _ _ π h p p' hne => h (π p) (π p') (π.injective.ne hne))
    (fun p p' hne => Or.inl (by
      simp only [Complex.natCast_re, evenStrand_val]
      have h : (p.val : ℝ) ≠ p'.val := fun h => hne (Fin.ext (by exact_mod_cast h))
      have := mul_self_pos.2 (sub_ne_zero.2 h)
      push_cast
      nlinarith))
    (fun x τ _ => sameOrderPattern_doubleLetter a x τ) w τ

/-! ### The doubled word in layers -/

/-- The depth by which the strand `i` of a doubled word is pushed at the depth `s` below the top:
`α s` for the strands of the even slots and `β s` for those of the odd slots. -/
def layerDepth (α β : ℝ → ℝ) (i : Fin (2 * k + 1)) (s : ℝ) : ℝ :=
  if i.val % 2 = 0 then α s else β s

theorem layerDepth_evenStrand (α β : ℝ → ℝ) (p : Fin (k + 1)) (s : ℝ) :
    layerDepth α β (evenStrand k p) s = α s :=
  if_pos (by rw [evenStrand_val]; omega)

theorem layerDepth_oddStrand (α β : ℝ → ℝ) (q : Fin k) (s : ℝ) :
    layerDepth α β (oddStrand k q) s = β s :=
  if_neg (by rw [oddStrand_val]; omega)

/-- **The doubled word in layers.** The braid on `2 k + 1` strands in which the strands of the
even slots perform the word `w`, with the slots at twice their distance, squeezed towards the
plane of the picture by the factor `c` and pushed back by `α`, while the strands of the odd slots
are vertical in the picture and pushed back by `β`. The strand `p` of the even slot `2 p` is, at
the depth `s` below the top, at the point `(2 x, c y + α s)`, where `x + y i` is the point of the
strand `p` of `w` at the time `w.length * σ s`; the strand of the odd slot `2 q + 1` is at
`(2 q + 1, β s)`. -/
def layered (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ) (i : Fin (2 * k + 1))
    (s : ℝ) : ℂ :=
  if i.val % 2 = 0 then
    ⟨2 * (strand w ⟨i.val / 2, by have := i.isLt; omega⟩ (w.length * σ s)).re,
      c * (strand w ⟨i.val / 2, by have := i.isLt; omega⟩ (w.length * σ s)).im + α s⟩
  else ⟨i.val, β s⟩

theorem layered_evenStrand (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (p : Fin (k + 1)) (s : ℝ) :
    layered w c σ α β (evenStrand k p) s =
      ⟨2 * (strand w p (w.length * σ s)).re, c * (strand w p (w.length * σ s)).im + α s⟩ := by
  have h : (evenStrand k p).val % 2 = 0 := by rw [evenStrand_val]; omega
  have e : (⟨(evenStrand k p).val / 2, by have := (evenStrand k p).isLt; omega⟩ : Fin (k + 1)) =
      p := Fin.ext (by simp)
  rw [layered, if_pos h, e]

theorem layered_oddStrand (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (q : Fin k) (s : ℝ) :
    layered w c σ α β (oddStrand k q) s = ⟨2 * (q.val : ℝ) + 1, β s⟩ := by
  have h : ¬(oddStrand k q).val % 2 = 0 := by rw [oddStrand_val]; omega
  rw [layered, if_neg h, oddStrand_val]
  push_cast
  rfl

/-- The doubled word of `w` with its time changed by `σ`, squeezed towards the plane of the
picture by the factor `c`, and with its strands pushed back by `α` (even slots) and `β` (odd
slots). -/
def separated (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (i : Fin (2 * k + 1)) (s : ℝ) : ℂ :=
  ⟨(strand (doubleWord a w) i ((doubleWord a w).length * σ s)).re,
    c * (strand (doubleWord a w) i ((doubleWord a w).length * σ s)).im + layerDepth α β i s⟩

/-- **General position of the pushed strands.** If the strands of the even slots are pushed to
the side on which they pass the strands of the odd slots, the strands of the doubled word stay
at distinct points. -/
theorem injective_strand_doubleWord_push (a : Bool) (w : List (Fin (k + 1 - 1) × Bool))
    {c A B : ℝ} (hc : 0 < c) (hAB : if a then B ≤ A else A ≤ B) (T : ℝ) :
    Function.Injective fun i : Fin (2 * k + 1) =>
      (⟨(strand (doubleWord a w) i T).re,
        c * (strand (doubleWord a w) i T).im + if i.val % 2 = 0 then A else B⟩ : ℂ) := by
  have key : ∀ (p : Fin (k + 1)) (q : Fin k),
      (strand (doubleWord a w) (evenStrand k p) T).re =
        (strand (doubleWord a w) (oddStrand k q) T).re →
      c * (strand (doubleWord a w) (evenStrand k p) T).im + A =
        c * (strand (doubleWord a w) (oddStrand k q) T).im + B →
      (strand (doubleWord a w) (evenStrand k p) T).im =
        (strand (doubleWord a w) (oddStrand k q) T).im := by
    intro p q hre him
    have h := strand_doubleWord_im_le_of_re_eq a w p q T hre
    cases a
    · simp only [Bool.false_eq_true, if_false] at h hAB
      nlinarith
    · simp only [if_true] at h hAB
      nlinarith
  intro i i' h
  simp only at h
  have hre : (strand (doubleWord a w) i T).re = (strand (doubleWord a w) i' T).re :=
    (Complex.ext_iff.1 h).1
  have him : c * (strand (doubleWord a w) i T).im + (if i.val % 2 = 0 then A else B) =
      c * (strand (doubleWord a w) i' T).im + if i'.val % 2 = 0 then A else B :=
    (Complex.ext_iff.1 h).2
  refine strand_injective (doubleWord a w) T (Complex.ext hre ?_)
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i <;>
    obtain ⟨p', rfl⟩ | ⟨q', rfl⟩ := exists_evenStrand_or_oddStrand i'
  · rw [if_pos (by rw [evenStrand_val]; omega), if_pos (by rw [evenStrand_val]; omega)] at him
    exact mul_left_cancel₀ hc.ne' (add_right_cancel him)
  · rw [if_pos (by rw [evenStrand_val]; omega), if_neg (by rw [oddStrand_val]; omega)] at him
    exact key p q' hre him
  · rw [if_neg (by rw [oddStrand_val]; omega), if_pos (by rw [evenStrand_val]; omega)] at him
    exact (key p' q hre.symm him.symm).symm
  · rw [if_neg (by rw [oddStrand_val]; omega), if_neg (by rw [oddStrand_val]; omega)] at him
    exact mul_left_cancel₀ hc.ne' (add_right_cancel him)

/-- The profile of a layered position of a doubled word: the factor `c` by which the braid is
squeezed, the change of time `σ`, and the depths `α` and `β` by which the strands of the even
slots and those of the odd slots are pushed back. The pushes vanish above the top and below the
bottom of the box, where the braid is at rest; the strands of the even slots are pushed to the
side on which they pass the strands of the odd slots (behind them if `a` is true), and, while
the braid moves, by more than the thickness `c` of the squeezed braid; everything stays in the
box. -/
structure IsLayerProfile (a : Bool) (c : ℝ) (σ α β : ℝ → ℝ) : Prop where
  pos : 0 < c
  contDiff_time : ContDiff ℝ ∞ σ
  contDiff_even : ContDiff ℝ ∞ α
  contDiff_odd : ContDiff ℝ ∞ β
  time_nonpos : ∀ s, s ≤ 0 → σ s ≤ 0
  one_le_time : ∀ s, 1 ≤ s → 1 ≤ σ s
  even_eq_zero : ∀ s, s ≤ 0 ∨ 1 ≤ s → α s = 0
  odd_eq_zero : ∀ s, s ≤ 0 ∨ 1 ≤ s → β s = 0
  abs_even_le : ∀ s, |α s| + c / 2 ≤ 1
  abs_odd_le : ∀ s, |β s| + c / 2 ≤ 1
  side : ∀ s, if a then β s ≤ α s else α s ≤ β s
  apart : ∀ s, 0 < σ s → σ s < 1 → if a then β s + c < α s else α s + c < β s

namespace IsLayerProfile

variable {a : Bool} {c : ℝ} {σ α β : ℝ → ℝ}

theorem layerDepth_eq_zero (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) {s : ℝ}
    (hs : s ≤ 0 ∨ 1 ≤ s) : layerDepth α β i s = 0 := by
  unfold layerDepth
  split_ifs
  · exact h.even_eq_zero s hs
  · exact h.odd_eq_zero s hs

theorem abs_layerDepth_le (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) (s : ℝ) :
    |layerDepth α β i s| + c / 2 ≤ 1 := by
  unfold layerDepth
  split_ifs
  · exact h.abs_even_le s
  · exact h.abs_odd_le s

theorem contDiff_layerDepth (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) :
    ContDiff ℝ ∞ (layerDepth α β i) := by
  unfold layerDepth
  split_ifs
  · exact h.contDiff_even
  · exact h.contDiff_odd

/-- **A profile from a bump.** The strands of the even slots are pushed by `δ χ` to their side
and those of the odd slots by `δ χ` to the other side, for a bump `χ` with values in `[0, 1]`
that vanishes above the top and below the bottom of the box and is `1` while the braid moves, if
the thickness `c` of the squeezed braid is less than the distance `2 δ` of the layers and
`δ + c / 2 ≤ 1`. -/
theorem of_bump (a : Bool) {δ : ℝ} {χ : ℝ → ℝ} (hc : 0 < c) (hcδ : c < 2 * δ)
    (hδ : δ + c / 2 ≤ 1) (hσ : ContDiff ℝ ∞ σ) (hχ : ContDiff ℝ ∞ χ)
    (hσ0 : ∀ s, s ≤ 0 → σ s ≤ 0) (hσ1 : ∀ s, 1 ≤ s → 1 ≤ σ s)
    (hχ0 : ∀ s, s ≤ 0 ∨ 1 ≤ s → χ s = 0) (hχ01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, 0 < σ s → σ s < 1 → χ s = 1) :
    IsLayerProfile a c σ (fun s => (bif a then δ else -δ) * χ s)
      fun s => (bif a then -δ else δ) * χ s := by
  have hδ0 : 0 < δ := by linarith
  have habs : ∀ s, |δ * χ s| ≤ δ := fun s => by
    rw [abs_of_nonneg (mul_nonneg hδ0.le (hχ01 s).1)]
    nlinarith [(hχ01 s).2]
  refine ⟨hc, hσ, contDiff_const.mul hχ, contDiff_const.mul hχ, hσ0, hσ1,
    fun s hs => by simp only [hχ0 s hs, mul_zero], fun s hs => by simp only [hχ0 s hs, mul_zero],
    fun s => ?_, fun s => ?_, fun s => ?_, fun s h0 h1 => ?_⟩
  · cases a
    · simp only [cond_false, neg_mul, abs_neg]
      linarith [habs s]
    · simp only [cond_true]
      linarith [habs s]
  · cases a
    · simp only [cond_false]
      linarith [habs s]
    · simp only [cond_true, neg_mul, abs_neg]
      linarith [habs s]
  · have h := mul_nonneg hδ0.le (hχ01 s).1
    cases a
    · simp only [cond_false, Bool.false_eq_true, if_false]
      linarith
    · simp only [cond_true, if_true]
      linarith
  · rw [hχ1 s h0 h1]
    cases a
    · simp only [cond_false, Bool.false_eq_true, if_false]
      linarith
    · simp only [cond_true, if_true]
      linarith

end IsLayerProfile

namespace BoxFamily

open Vassiliev

variable {a : Bool} {c : ℝ} {σ α β : ℝ → ℝ} {w : List (Fin (k + 1 - 1) × Bool)}
  {w₀ : List (Fin (2 * k + 1 - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A point of the plane with smooth coordinates depends smoothly on the parameters. -/
theorem contDiff_complex_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

/-! ### First step: the layers are pushed apart -/

/-- The family of braids that leads from the geometric braid of the doubled word (`u ≤ 0`) to
its separated form (`1 ≤ u`): the time is changed to `σ`, the braid is squeezed to the thickness
`c`, and the strands are pushed back by `α` and `β`, all at once. -/
def pushFamily (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ) (u : ℝ)
    (i : Fin (2 * k + 1)) (s : ℝ) : ℂ :=
  ⟨(strand (doubleWord a w) i ((doubleWord a w).length *
      ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s))).re,
    (1 - (1 - c) * Real.smoothTransition u) * (strand (doubleWord a w) i
        ((doubleWord a w).length *
          ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s))).im +
      Real.smoothTransition u * layerDepth α β i s⟩

theorem pushFamily_zero (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (i : Fin (2 * k + 1)) (s : ℝ) :
    pushFamily a w c σ α β 0 i s = strand (doubleWord a w) i ((doubleWord a w).length * s) := by
  apply Complex.ext <;> simp [pushFamily, Real.smoothTransition.zero]

theorem pushFamily_one (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (i : Fin (2 * k + 1)) (s : ℝ) :
    pushFamily a w c σ α β 1 i s = separated a w c σ α β i s := by
  apply Complex.ext <;> simp [pushFamily, separated, Real.smoothTransition.one]

/-- The first family can be put in the place of a braid with the permutation of the doubled
word. -/
theorem isBraidFamily_pushFamily (h : IsLayerProfile a c σ α β)
    (hperm : strandPerm (doubleWord a w) = strandPerm w₀) :
    IsBraidFamily w₀ univ (pushFamily a w c σ α β) := by
  have hφ0 : ∀ u : ℝ, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hφ1 : ∀ u : ℝ, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have hL : (0 : ℝ) ≤ (doubleWord a w).length := Nat.cast_nonneg _
  have hc := h.pos
  refine ⟨fun i => ?_, fun u i s hs => ?_, fun u i s hs => ?_, fun u _ i s => ?_,
    fun u _ i s => ?_⟩
  · have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have htime : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((doubleWord a w).length : ℝ) *
        ((1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * σ p.2) :=
      contDiff_const.mul (((contDiff_const.sub hφ).mul contDiff_snd).add
        (hφ.mul (h.contDiff_time.comp contDiff_snd)))
    have hstr := (contDiff_strand (doubleWord a w) i).comp htime
    exact contDiff_complex_mk (Complex.reCLM.contDiff.comp hstr)
      (((contDiff_const.sub (contDiff_const.mul hφ)).mul (Complex.imCLM.contDiff.comp hstr)).add
        (hφ.mul ((h.contDiff_layerDepth i).comp contDiff_snd)))
  · have ht : ((doubleWord a w).length : ℝ) *
        ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s) ≤ 0 := by
      have h1 := h.time_nonpos s hs
      have h2 : (1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s ≤ 0 := by
        nlinarith [hφ0 u, hφ1 u]
      exact mul_nonpos_of_nonneg_of_nonpos hL h2
    rw [pushFamily, strand_of_nonpos _ i ht, h.layerDepth_eq_zero i (Or.inl hs),
      strand_of_nonpos w₀ i (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
    apply Complex.ext <;> simp
  · have ht : ((doubleWord a w).length : ℝ) ≤ ((doubleWord a w).length : ℝ) *
        ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s) := by
      have h1 := h.one_le_time s hs
      have h2 : 1 ≤ (1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s := by
        nlinarith [hφ0 u, hφ1 u]
      exact le_mul_of_one_le_right hL h2
    rw [pushFamily, strand_of_length_le _ i ht, h.layerDepth_eq_zero i (Or.inr hs),
      strand_of_length_le w₀ i (le_mul_of_one_le_right (Nat.cast_nonneg _) hs), hperm]
    apply Complex.ext <;> simp
  · exact strand_re_mem (doubleWord a w) i _
  · have h1 := abs_le.1 (strand_abs_im_le (doubleWord a w) i ((doubleWord a w).length *
      ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s)))
    have h2 := abs_le.1 (le_sub_iff_add_le.2 (h.abs_layerDepth_le i s))
    show |(1 - (1 - c) * Real.smoothTransition u) * (strand (doubleWord a w) i
        ((doubleWord a w).length *
          ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s))).im +
      Real.smoothTransition u * layerDepth α β i s| ≤ 1
    have h3 : 0 ≤ 1 - (1 - c) * Real.smoothTransition u := by nlinarith [hφ0 u, hφ1 u]
    have e1 := mul_le_mul_of_nonneg_left h1.1 h3
    have e2 := mul_le_mul_of_nonneg_left h1.2 h3
    have e3 := mul_le_mul_of_nonneg_left h2.1 (hφ0 u)
    have e4 := mul_le_mul_of_nonneg_left h2.2 (hφ0 u)
    rw [abs_le]
    constructor <;> linarith [hφ0 u, hφ1 u]

/-- The strands of the first family are at distinct points. -/
theorem injective_pushFamily (h : IsLayerProfile a c σ α β) (u s : ℝ) :
    Function.Injective fun i => pushFamily a w c σ α β u i s := by
  have hφ0 := Real.smoothTransition.nonneg u
  have hφ1 := Real.smoothTransition.le_one u
  have hc' : 0 < 1 - (1 - c) * Real.smoothTransition u := by
    have hpos := h.pos
    rcases hφ1.eq_or_lt with h1 | h1
    · rw [h1]
      linarith
    · have := mul_nonneg hpos.le hφ0
      linarith
  have hAB : if a then Real.smoothTransition u * β s ≤ Real.smoothTransition u * α s
      else Real.smoothTransition u * α s ≤ Real.smoothTransition u * β s := by
    have hside := h.side s
    cases a
    · simp only [Bool.false_eq_true, if_false] at hside ⊢
      exact mul_le_mul_of_nonneg_left hside hφ0
    · simp only [if_true] at hside ⊢
      exact mul_le_mul_of_nonneg_left hside hφ0
  have e : (fun i => pushFamily a w c σ α β u i s) = fun i : Fin (2 * k + 1) =>
      (⟨(strand (doubleWord a w) i ((doubleWord a w).length *
          ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s))).re,
        (1 - (1 - c) * Real.smoothTransition u) * (strand (doubleWord a w) i
          ((doubleWord a w).length *
            ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s))).im +
          if i.val % 2 = 0 then Real.smoothTransition u * α s
          else Real.smoothTransition u * β s⟩ : ℂ) := by
    funext i
    simp only [pushFamily, layerDepth, mul_ite]
  rw [e]
  exact injective_strand_doubleWord_push a w hc' hAB _

/-! ### The separated form and the layered form -/

/-- The strands of the separated form are at distinct points. -/
theorem injective_separated (h : IsLayerProfile a c σ α β) (s : ℝ) :
    Function.Injective fun i => separated a w c σ α β i s :=
  injective_strand_doubleWord_push a w h.pos (h.side s) _

theorem separated_of_time_nonpos (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ)
    (α β : ℝ → ℝ) (i : Fin (2 * k + 1)) {s : ℝ} (hs : σ s ≤ 0) :
    separated a w c σ α β i s = ⟨i.val, layerDepth α β i s⟩ := by
  rw [separated, strand_of_nonpos _ i (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
  apply Complex.ext <;> simp

theorem separated_of_one_le_time (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ)
    (α β : ℝ → ℝ) (i : Fin (2 * k + 1)) {s : ℝ} (hs : 1 ≤ σ s) :
    separated a w c σ α β i s =
      ⟨(strandPerm (doubleWord a w) i).val, layerDepth α β i s⟩ := by
  rw [separated, strand_of_length_le _ i (le_mul_of_one_le_right (Nat.cast_nonneg _) hs)]
  apply Complex.ext <;> simp

/-- Where the braid is at rest, the layered form and the separated form agree. -/
theorem layered_eq_separated (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ)
    (α β : ℝ → ℝ) (i : Fin (2 * k + 1)) {s : ℝ} (hs : σ s ≤ 0 ∨ 1 ≤ σ s) :
    layered w c σ α β i s = separated a w c σ α β i s := by
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i
  · rw [layered_evenStrand]
    rcases hs with hs | hs
    · rw [separated_of_time_nonpos a w c α β _ hs, layerDepth_evenStrand,
        strand_of_nonpos w p (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
      apply Complex.ext <;> simp
    · rw [separated_of_one_le_time a w c α β _ hs, layerDepth_evenStrand,
        strand_of_length_le w p (le_mul_of_one_le_right (Nat.cast_nonneg _) hs),
        strandPerm_doubleWord_evenStrand]
      apply Complex.ext <;> simp
  · rw [layered_oddStrand]
    rcases hs with hs | hs
    · rw [separated_of_time_nonpos a w c α β _ hs, layerDepth_oddStrand]
      apply Complex.ext <;> simp
    · rw [separated_of_one_le_time a w c α β _ hs, layerDepth_oddStrand,
        strandPerm_doubleWord_of_odd a w (by rw [oddStrand_val]; omega)]
      apply Complex.ext <;> simp

/-- **The separated form and the layered form have the same order pattern** at every depth: two
strands of even slots by the corresponding statement for the strands of the word, two strands of
odd slots because a strand of an odd slot stays to the right of the even slot on its left, and a
strand of an even slot and a strand of an odd slot because they lie in different layers while
the braid moves. -/
theorem sameOrderPattern_separated_layered (h : IsLayerProfile a c σ α β) (s : ℝ) :
    SameOrderPattern (fun i => separated a w c σ α β i s) fun i => layered w c σ α β i s := by
  by_cases hs : σ s ≤ 0 ∨ 1 ≤ σ s
  · have e : (fun i => layered w c σ α β i s) = fun i => separated a w c σ α β i s :=
      funext fun i => layered_eq_separated a w c α β i hs
    rw [e]
    exact sameOrderPattern_self (injective_separated h s)
  · rw [not_or, not_le, not_le] at hs
    have hc := h.pos
    have hT : ((doubleWord a w).length : ℝ) * σ s = 3 * ((w.length : ℝ) * σ s) := by
      rw [length_doubleWord]
      push_cast
      ring
    have hap := h.apart s hs.1 hs.2
    have bD : ∀ i : Fin (2 * k + 1), -(1 / 2) ≤
        (strand (doubleWord a w) i (3 * ((w.length : ℝ) * σ s))).im ∧
        (strand (doubleWord a w) i (3 * ((w.length : ℝ) * σ s))).im ≤ 1 / 2 := fun i =>
      abs_le.1 (strand_abs_im_le (doubleWord a w) i _)
    have bw : ∀ p : Fin (k + 1), -(1 / 2) ≤ (strand w p ((w.length : ℝ) * σ s)).im ∧
        (strand w p ((w.length : ℝ) * σ s)).im ≤ 1 / 2 := fun p =>
      abs_le.1 (strand_abs_im_le w p _)
    intro i i' hne
    obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i <;>
      obtain ⟨p', rfl⟩ | ⟨q', rfl⟩ := exists_evenStrand_or_oddStrand i'
    · have hpp : p ≠ p' := fun e => hne (by rw [e])
      have h3 := sameOrderPattern_doubleWord a w (w.length * σ s) p p' hpp
      simp only [layered_evenStrand, separated, hT, layerDepth_evenStrand]
      rcases h3 with h3 | h3
      · left
        simp only at h3
        linarith
      · right
        simp only at h3
        have h4 := mul_pos (mul_pos hc hc) h3
        linarith
    · right
      have b1 := bD (evenStrand k p)
      have b2 := bD (oddStrand k q')
      have b3 := bw p
      simp only [layered_evenStrand, layered_oddStrand, separated, hT, layerDepth_evenStrand,
        layerDepth_oddStrand]
      cases a
      · simp only [Bool.false_eq_true, if_false] at hap
        exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
      · simp only [if_true] at hap
        exact mul_pos (by nlinarith) (by nlinarith)
    · right
      have b1 := bD (oddStrand k q)
      have b2 := bD (evenStrand k p')
      have b3 := bw p'
      simp only [layered_evenStrand, layered_oddStrand, separated, hT, layerDepth_evenStrand,
        layerDepth_oddStrand]
      cases a
      · simp only [Bool.false_eq_true, if_false] at hap
        exact mul_pos (by nlinarith) (by nlinarith)
      · simp only [if_true] at hap
        exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
    · left
      have hqq : q.val ≠ q'.val := fun e => hne (by rw [Fin.ext e])
      have r1 := strand_doubleWord_oddStrand_re_mem a w q (3 * ((w.length : ℝ) * σ s))
      have r2 := strand_doubleWord_oddStrand_re_mem a w q' (3 * ((w.length : ℝ) * σ s))
      simp only [layered_oddStrand, separated, hT]
      rcases lt_or_gt_of_ne hqq with hlt | hlt
      · have : (q.val : ℝ) + 1 ≤ q'.val := by exact_mod_cast hlt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have : (q'.val : ℝ) + 1 ≤ q.val := by exact_mod_cast hlt
        exact mul_pos (by linarith) (by linarith)

theorem contDiff_separated (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) :
    ContDiff ℝ ∞ (separated a w c σ α β i) := by
  have hstr := (contDiff_strand (doubleWord a w) i).comp
    (contDiff_const.mul h.contDiff_time : ContDiff ℝ ∞ fun s =>
      ((doubleWord a w).length : ℝ) * σ s)
  exact contDiff_complex_mk (Complex.reCLM.contDiff.comp hstr)
    ((contDiff_const.mul (Complex.imCLM.contDiff.comp hstr)).add (h.contDiff_layerDepth i))

theorem contDiff_layered (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) :
    ContDiff ℝ ∞ (layered w c σ α β i) := by
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i
  · have e : layered w c σ α β (evenStrand k p) = fun s =>
        (⟨2 * (strand w p (w.length * σ s)).re, c * (strand w p (w.length * σ s)).im + α s⟩ : ℂ) :=
      funext fun s => layered_evenStrand w c σ α β p s
    rw [e]
    have hstr := (contDiff_strand w p).comp
      (contDiff_const.mul h.contDiff_time : ContDiff ℝ ∞ fun s => (w.length : ℝ) * σ s)
    exact contDiff_complex_mk (contDiff_const.mul (Complex.reCLM.contDiff.comp hstr))
      ((contDiff_const.mul (Complex.imCLM.contDiff.comp hstr)).add h.contDiff_even)
  · have e : layered w c σ α β (oddStrand k q) = fun s => (⟨2 * (q.val : ℝ) + 1, β s⟩ : ℂ) :=
      funext fun s => layered_oddStrand w c σ α β q s
    rw [e]
    exact contDiff_complex_mk contDiff_const h.contDiff_odd

theorem abs_separated_im_le (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) (s : ℝ) :
    |(separated a w c σ α β i s).im| ≤ 1 := by
  have h1 := abs_le.1 (strand_abs_im_le (doubleWord a w) i ((doubleWord a w).length * σ s))
  have h2 := abs_le.1 (le_sub_iff_add_le.2 (h.abs_layerDepth_le i s))
  have hc := h.pos
  show |c * (strand (doubleWord a w) i ((doubleWord a w).length * σ s)).im +
    layerDepth α β i s| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith

theorem layered_re_mem (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (i : Fin (2 * k + 1)) (s : ℝ) :
    0 ≤ (layered w c σ α β i s).re ∧ (layered w c σ α β i s).re ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 := by
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i
  · have h1 := strand_re_mem w p (w.length * σ s)
    rw [layered_evenStrand]
    push_cast at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · have hq : (q.val : ℝ) + 1 ≤ k := by exact_mod_cast q.isLt
    rw [layered_oddStrand]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q.val]

theorem abs_layered_im_le (h : IsLayerProfile a c σ α β) (i : Fin (2 * k + 1)) (s : ℝ) :
    |(layered w c σ α β i s).im| ≤ 1 := by
  have hc := h.pos
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := exists_evenStrand_or_oddStrand i
  · have h1 := abs_le.1 (strand_abs_im_le w p (w.length * σ s))
    have h2 := abs_le.1 (le_sub_iff_add_le.2 (h.abs_even_le s))
    rw [layered_evenStrand, abs_le]
    constructor <;> nlinarith
  · have h2 := abs_le.1 (le_sub_iff_add_le.2 (h.abs_odd_le s))
    rw [layered_oddStrand, abs_le]
    constructor <;> linarith

/-! ### Second step: the layers are straightened -/

/-- The family of braids that leads from the separated form of the doubled word (`u ≤ 0`) to
its layered form (`1 ≤ u`) along straight lines. -/
def straightFamily (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ) (σ α β : ℝ → ℝ)
    (u : ℝ) (i : Fin (2 * k + 1)) (s : ℝ) : ℂ :=
  (1 - (Real.smoothTransition u : ℂ)) * separated a w c σ α β i s +
    (Real.smoothTransition u : ℂ) * layered w c σ α β i s

theorem straightFamily_zero (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ)
    (σ α β : ℝ → ℝ) (i : Fin (2 * k + 1)) (s : ℝ) :
    straightFamily a w c σ α β 0 i s = separated a w c σ α β i s := by
  simp [straightFamily, Real.smoothTransition.zero]

theorem straightFamily_one (a : Bool) (w : List (Fin (k + 1 - 1) × Bool)) (c : ℝ)
    (σ α β : ℝ → ℝ) (i : Fin (2 * k + 1)) (s : ℝ) :
    straightFamily a w c σ α β 1 i s = layered w c σ α β i s := by
  simp [straightFamily, Real.smoothTransition.one]

/-- The strands of the second family are at distinct points. -/
theorem injective_straightFamily (h : IsLayerProfile a c σ α β) (u s : ℝ) :
    Function.Injective fun i => straightFamily a w c σ α β u i s :=
  (sameOrderPattern_separated_layered h s).segment_injective (Real.smoothTransition.nonneg u)
    (Real.smoothTransition.le_one u)

/-- The second family can be put in the place of a braid with the permutation of the doubled
word. -/
theorem isBraidFamily_straightFamily (h : IsLayerProfile a c σ α β)
    (hperm : strandPerm (doubleWord a w) = strandPerm w₀) :
    IsBraidFamily w₀ univ (straightFamily a w c σ α β) := by
  have hφ0 : ∀ u : ℝ, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hφ1 : ∀ u : ℝ, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have hre : ∀ u i s, (straightFamily a w c σ α β u i s).re =
      (1 - Real.smoothTransition u) * (separated a w c σ α β i s).re +
        Real.smoothTransition u * (layered w c σ α β i s).re := by
    intro u i s
    simp [straightFamily]
  have him : ∀ u i s, (straightFamily a w c σ α β u i s).im =
      (1 - Real.smoothTransition u) * (separated a w c σ α β i s).im +
        Real.smoothTransition u * (layered w c σ α β i s).im := by
    intro u i s
    simp [straightFamily]
  refine ⟨fun i => ?_, fun u i s hs => ?_, fun u i s hs => ?_, fun u _ i s => ?_,
    fun u _ i s => ?_⟩
  · have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Real.smoothTransition p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst)
    exact ((contDiff_const.sub hφ).mul ((contDiff_separated h i).comp contDiff_snd)).add
      (hφ.mul ((contDiff_layered h i).comp contDiff_snd))
  · have hσ := h.time_nonpos s hs
    have e : (⟨(i.val : ℝ), 0⟩ : ℂ) = (i.val : ℂ) := by apply Complex.ext <;> simp
    rw [straightFamily, layered_eq_separated a w c α β i (Or.inl hσ),
      separated_of_time_nonpos a w c α β i hσ, h.layerDepth_eq_zero i (Or.inl hs),
      strand_of_nonpos w₀ i (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs), e]
    ring
  · have hσ := h.one_le_time s hs
    have e : (⟨((strandPerm (doubleWord a w) i).val : ℝ), 0⟩ : ℂ) =
        ((strandPerm (doubleWord a w) i).val : ℂ) := by apply Complex.ext <;> simp
    rw [straightFamily, layered_eq_separated a w c α β i (Or.inr hσ),
      separated_of_one_le_time a w c α β i hσ, h.layerDepth_eq_zero i (Or.inr hs),
      strand_of_length_le w₀ i (le_mul_of_one_le_right (Nat.cast_nonneg _) hs), e, hperm]
    ring
  · have h1 : 0 ≤ (separated a w c σ α β i s).re ∧
        (separated a w c σ α β i s).re ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 :=
      strand_re_mem (doubleWord a w) i _
    have h2 := layered_re_mem w c σ α β i s
    rw [hre]
    constructor <;> nlinarith [hφ0 u, hφ1 u, h1.1, h1.2, h2.1, h2.2]
  · have h1 := abs_le.1 (abs_separated_im_le (w := w) h i s)
    have h2 := abs_le.1 (abs_layered_im_le (w := w) h i s)
    rw [him, abs_le]
    constructor <;> nlinarith [hφ0 u, hφ1 u, h1.1, h1.2, h2.1, h2.2]

/-! ### The isotopy -/

/-- **Isotopy along a family of braids.** If the strands of the braids `Γ u` stay at distinct
points, the knots with `Γ 0` and with `Γ 1` in the box are isotopic. -/
theorem isotopicB_of_isBraidFamily {n : ℕ} {w₁ : List (Fin (n - 1) × Bool)}
    (hbox : K.carrier ∩ braidBox n = geometricBraid w₁) {Γ : ℝ → Fin n → ℝ → ℂ}
    (hΓ : IsBraidFamily w₁ univ Γ) (hinj : ∀ u s, Function.Injective fun i => Γ u i s)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h0 : ∀ t, L 0 t = curve K w₁ Γ 0 t) (h1 : ∀ t, L' 0 t = curve K w₁ Γ 1 t) :
    L.IsotopicB L' :=
  Knot.Link.isotopic_of_curveFamily L L' (fun u _ => curve K w₁ Γ u)
    (fun _ => contDiff_curve hbox hΓ) (fun u _ _ => periodic_curve K w₁ Γ u)
    (fun u _ _ t => deriv_curve_ne_zero hbox hΓ u t)
    (fun u _ _ _ s t hst =>
      ⟨Subsingleton.elim _ _, (curve_eq_iff hbox hΓ (mem_univ u) (hinj u) s t).1 hst⟩)
    (fun i t => by rw [Subsingleton.elim i 0]; exact (h0 t).symm)
    (fun i t => by rw [Subsingleton.elim i 0]; exact (h1 t).symm)

/-- **The doubled word in layers is isotopic to the doubled word.** Let the knot `K` meet the
box of the braids on `2 k + 1` strands in the geometric braid of a word `w₀` with the permutation
of the doubled word of `w`. Then the knot that follows `K` outside the box and the geometric
braid of the doubled word inside is isotopic to the knot that follows `K` outside the box and
the layered form of the doubled word inside. -/
theorem isotopicB_layered (h : IsLayerProfile a c σ α β)
    (hbox : K.carrier ∩ braidBox (2 * k + 1) = geometricBraid w₀)
    (hperm : strandPerm (doubleWord a w) = strandPerm w₀)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L 0 t = wordCurve K w₀ (doubleWord a w) t)
    (hL' : ∀ t, L' 0 t = curve K w₀ (fun (_ : ℝ) => layered w c σ α β) 0 t) :
    L.IsotopicB L' := by
  have hΓ₁ := isBraidFamily_pushFamily (w := w) h hperm
  have hΓ₂ := isBraidFamily_straightFamily (w := w) h hperm
  have s1 : L.IsotopicB
      (isEmbCurve_curve hbox hΓ₁ (mem_univ 1) (injective_pushFamily h 1)).link :=
    isotopicB_of_isBraidFamily hbox hΓ₁ (injective_pushFamily h)
      (fun t => (hL t).trans (congrFun (curve_congr fun i s =>
        (pushFamily_zero a w c σ α β i s).symm) t)) fun t => rfl
  have s2 : (isEmbCurve_curve hbox hΓ₁ (mem_univ 1) (injective_pushFamily h 1)).link.IsotopicB
      L' :=
    isotopicB_of_isBraidFamily hbox hΓ₂ (injective_straightFamily h)
      (fun t => congrFun (curve_congr fun i s =>
        (pushFamily_one a w c σ α β i s).trans (straightFamily_zero a w c σ α β i s).symm) t)
      fun t => (hL' t).trans (congrFun (curve_congr fun i s =>
        (straightFamily_one a w c σ α β i s).symm) t)
  exact s1.trans s2

/-- The strands of the layered form are at distinct points. -/
theorem injective_layered (h : IsLayerProfile a c σ α β) (w : List (Fin (k + 1 - 1) × Bool))
    (s : ℝ) : Function.Injective fun i => layered w c σ α β i s := by
  have e : (fun i => layered w c σ α β i s) = fun i => straightFamily a w c σ α β 1 i s :=
    funext fun i => (straightFamily_one a w c σ α β i s).symm
  rw [e]
  exact injective_straightFamily h 1 s

/-- In the layered form, two strands of even slots above the same point of the picture are
ordered in depth like the two strands of the word. -/
theorem layered_evenStrand_im_sub_mul_pos (hc : 0 < c) (w : List (Fin (k + 1 - 1) × Bool))
    (σ α β : ℝ → ℝ) {p p' : Fin (k + 1)} (hne : p ≠ p') (s : ℝ)
    (hre : (strand w p (w.length * σ s)).re = (strand w p' (w.length * σ s)).re) :
    0 < ((strand w p (w.length * σ s)).im - (strand w p' (w.length * σ s)).im) *
      ((layered w c σ α β (evenStrand k p) s).im - (layered w c σ α β (evenStrand k p') s).im) := by
  have him : (strand w p (w.length * σ s)).im ≠ (strand w p' (w.length * σ s)).im := fun him =>
    hne (strand_injective w _ (Complex.ext hre him))
  have h1 := mul_pos hc (mul_self_pos.2 (sub_ne_zero.2 him))
  rw [layered_evenStrand, layered_evenStrand]
  simp only
  linarith

/-- In the layered form, where a strand of an even slot is above a strand of an odd slot in the
picture, it is behind it if `a` is true, and in front of it otherwise. -/
theorem layered_im_lt_of_re_eq (h : IsLayerProfile a c σ α β) (w : List (Fin (k + 1 - 1) × Bool))
    (p : Fin (k + 1)) (q : Fin k) (s : ℝ)
    (hre : (layered w c σ α β (evenStrand k p) s).re = (layered w c σ α β (oddStrand k q) s).re) :
    if a then (layered w c σ α β (oddStrand k q) s).im < (layered w c σ α β (evenStrand k p) s).im
    else (layered w c σ α β (evenStrand k p) s).im < (layered w c σ α β (oddStrand k q) s).im := by
  rw [layered_evenStrand, layered_oddStrand] at hre ⊢
  simp only at hre ⊢
  have hσ0 : 0 < σ s := by
    by_contra hle
    rw [not_lt] at hle
    rw [strand_of_nonpos w p (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle),
      Complex.natCast_re] at hre
    have : 2 * p.val = 2 * q.val + 1 := by exact_mod_cast hre
    omega
  have hσ1 : σ s < 1 := by
    by_contra hle
    rw [not_lt] at hle
    rw [strand_of_length_le w p (le_mul_of_one_le_right (Nat.cast_nonneg _) hle),
      Complex.natCast_re] at hre
    have : 2 * (strandPerm w p).val = 2 * q.val + 1 := by exact_mod_cast hre
    omega
  have hap := h.apart s hσ0 hσ1
  have hb := abs_le.1 (strand_abs_im_le w p (w.length * σ s))
  have hc := h.pos
  cases a
  · simp only [Bool.false_eq_true, if_false] at hap ⊢
    nlinarith
  · simp only [if_true] at hap ⊢
    nlinarith

/-- The layered form of the doubled word can be put in the place of a braid with the permutation
of the doubled word. -/
theorem isBraidFamily_layered (h : IsLayerProfile a c σ α β)
    (hperm : strandPerm (doubleWord a w) = strandPerm w₀) :
    IsBraidFamily w₀ univ fun (_ : ℝ) => layered w c σ α β := by
  have hΓ := isBraidFamily_straightFamily (w := w) h hperm
  refine ⟨fun i => (contDiff_layered h i).comp contDiff_snd, fun _ i s hs => ?_,
    fun _ i s hs => ?_, fun _ _ i s => layered_re_mem w c σ α β i s,
    fun _ _ i s => abs_layered_im_le h i s⟩
  · rw [← straightFamily_one a]
    exact hΓ.top 1 i s hs
  · rw [← straightFamily_one a]
    exact hΓ.bot 1 i s hs

end BoxFamily

end Braid
