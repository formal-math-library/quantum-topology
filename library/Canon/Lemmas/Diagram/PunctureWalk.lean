/-
The parities with which a walk of faces meets a family of disjoint circles.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Walks of faces meeting circles

A walk in the plane meets the sides `h 0, …, h (n - 1)` of the arcs of a diagram, each side being
named by the face from which the walk comes.  The arcs are grouped into pieces and into disjoint
circles.  The walk is *coherent* if between two successive meetings with one piece it stays in a
face of that piece and enters and leaves every other piece through one face.  If every circle has
two sides, the following hold.

* `Diagram.FaceWalk.even_card_between`: between two meetings with one circle there is an even
  number of meetings with any other circle.
* `Diagram.FaceWalk.sum_neg_one_pow`: the alternating sum over the meetings with a circle is zero
  if they are even in number and the sign of the first of them otherwise.
* `Diagram.FaceWalk.natCast_first`: the first meeting with an essential circle has the parity of
  the number of essential circles met before it.
-/

namespace Diagram

/-- A walk of faces through the sides `h 0, …, h (n - 1)`, a family of circles with a side
function for each: `same` relates two sides of one face, `other` is the side across the arc. -/
structure FaceWalk (α ι κ : Type*) [DecidableEq κ] where
  /-- The side across the arc. -/
  other : α → α
  /-- The piece of a side. -/
  piece : α → ι
  /-- The circle through the arc of a side. -/
  circ : α → κ
  /-- Two sides lie on one face. -/
  same : α → α → Prop
  /-- The side function of a circle. -/
  side : κ → α → ZMod 2
  /-- The number of meetings. -/
  n : ℕ
  /-- The meetings. -/
  h : ℕ → α
  piece_of_circ : ∀ a b, circ a = circ b → piece a = piece b
  side_same : ∀ C a b, same a b → side C a = side C b
  side_other : ∀ C a, side C (other a) = side C a + if circ a = C then 1 else 0
  side_circ : ∀ C a b, circ a = circ b → circ a ≠ C → side C a = side C b
  successive : ∀ i j, i < j → j < n → piece (h i) = piece (h j) →
    (∀ t, i < t → t < j → piece (h t) ≠ piece (h i)) → same (other (h i)) (h j)
  between : ∀ i j, i < j → j < n → piece (h i) = piece (h j) →
    (∀ t, i < t → t < j → piece (h t) ≠ piece (h i)) →
    ∀ a b, i < a → a ≤ b → b < j → piece (h a) = piece (h b) →
      (∀ t, i < t → t < a → piece (h t) ≠ piece (h a)) →
      (∀ t, b < t → t < j → piece (h t) ≠ piece (h a)) → same (h a) (other (h b))

namespace FaceWalk

variable {α ι κ : Type*} [DecidableEq κ] (W : FaceWalk α ι κ)

/-- The indicator of the meetings with a circle. -/
def hit (C : κ) (t : ℕ) : ZMod 2 := if W.circ (W.h t) = C then 1 else 0

/-- Let a function be constant on the faces and change exactly across the arcs of a circle.  Between
two meetings with one piece it changes by the number of meetings with the circle on that piece. -/
theorem eq_add_sum_hit [DecidableEq ι] {C : κ} {f : α → ZMod 2}
    (hsame : ∀ a b, W.same a b → f a = f b)
    (hother : ∀ a, f (W.other a) = f a + if W.circ a = C then 1 else 0) {i j : ℕ} (hij : i ≤ j)
    (hj : j < W.n) (hp : W.piece (W.h i) = W.piece (W.h j)) :
    f (W.h j) = f (W.h i) +
      ∑ t ∈ Finset.Ico i j, if W.piece (W.h t) = W.piece (W.h i) then W.hit C t else 0 := by
  induction hd : j - i using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    by_cases hmid : ∃ t, i < t ∧ t < j ∧ W.piece (W.h t) = W.piece (W.h i)
    · obtain ⟨t, hit, htj, hpt⟩ := hmid
      have h1 := ih (t - i) (by omega) hit.le (by omega) hpt.symm rfl
      have h2 := ih (j - t) (by omega) htj.le hj (hpt.trans hp) rfl
      simp only [hpt] at h2
      rw [← Finset.sum_Ico_consecutive _ hit.le htj.le, h2, h1]
      ring
    · push Not at hmid
      rw [← hsame _ _ (W.successive i j hlt hj hp hmid), hother]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [hit]
      · intro t ht hti
        rw [Finset.mem_Ico] at ht
        exact if_neg (hmid t (by omega) ht.2)
      · intro h
        exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩) h

/-- Between two meetings with one piece the side function of a circle changes by the number of
meetings with the circle on that piece. -/
theorem side_eq_add [DecidableEq ι] (C : κ) {i j : ℕ} (hij : i ≤ j) (hj : j < W.n)
    (hp : W.piece (W.h i) = W.piece (W.h j)) :
    W.side C (W.h j) = W.side C (W.h i) +
      ∑ t ∈ Finset.Ico i j, if W.piece (W.h t) = W.piece (W.h i) then W.hit C t else 0 :=
  W.eq_add_sum_hit (W.side_same C) (W.side_other C) hij hj hp

/-- A circle of another piece is met an even number of times between two successive meetings
with a piece. -/
theorem sum_hit_of_successive [DecidableEq ι] (C : κ) {i j : ℕ} (hij : i < j) (hj : j < W.n)
    (hp : W.piece (W.h i) = W.piece (W.h j))
    (hs : ∀ t, i < t → t < j → W.piece (W.h t) ≠ W.piece (W.h i))
    (hC : ∀ t, i ≤ t → t < j → W.circ (W.h t) = C → i < t) :
    ∑ t ∈ Finset.Ico i j, W.hit C t = 0 := by
  by_cases hex : ∃ t, i ≤ t ∧ t < j ∧ W.circ (W.h t) = C
  swap
  · refine Finset.sum_eq_zero fun t ht => if_neg fun h => hex ⟨t, ?_, ?_, h⟩ <;>
      simp only [Finset.mem_Ico] at ht <;> omega
  obtain ⟨t₀, ht₀, ht₀j, hC₀⟩ := hex
  set q := W.piece (W.h t₀) with hq
  -- the first and the last meeting with the piece of the circle
  set S := (Finset.Ico (i + 1) j).filter fun t => W.piece (W.h t) = q with hS
  have hne : S.Nonempty :=
    ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hC t₀ ht₀ ht₀j hC₀, ht₀j⟩, rfl⟩⟩
  set a := S.min' hne with ha
  set b := S.max' hne with hb
  obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (S.min'_mem hne)
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (S.max'_mem hne)
  rw [← ha, Finset.mem_Ico] at ha1
  rw [← hb, Finset.mem_Ico] at hb1
  have hab : a ≤ b := S.min'_le_max' hne
  have hmemS : ∀ t, i < t → t < j → W.piece (W.h t) = q → a ≤ t ∧ t ≤ b := fun t h1 h2 h3 =>
    have hm : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩
    ⟨S.min'_le t hm, S.le_max' t hm⟩
  have hsame := W.between i j hij hj hp hs a b (by omega) hab hb1.2 (ha2.trans hb2.symm)
    (fun t h1 h2 h3 => by have := (hmemS t h1 (by omega) (h3.trans ha2)).1; omega)
    (fun t h1 h2 h3 => by have := (hmemS t (by omega) h2 (h3.trans ha2)).2; omega)
  have h1 := W.side_same C _ _ hsame
  rw [W.side_other, W.side_eq_add C hab (by omega) (ha2.trans hb2.symm)] at h1
  have hzero : ∀ t ∈ Finset.Ico i j, t ∉ Finset.Icc a b → W.hit C t = 0 := by
    intro t ht htab
    refine if_neg fun h => htab (Finset.mem_Icc.2 ?_)
    rw [Finset.mem_Ico] at ht
    exact hmemS t (hC t ht.1 ht.2 h) ht.2 (W.piece_of_circ _ _ (h.trans hC₀.symm))
  have hsub : Finset.Icc a b ⊆ Finset.Ico i j := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_Ico]
    omega
  rw [← Finset.sum_subset hsub hzero, ← Finset.Ico_insert_right hab,
    Finset.sum_insert Finset.right_notMem_Ico]
  have hcongr : ∑ t ∈ Finset.Ico a b, (if W.piece (W.h t) = W.piece (W.h a) then W.hit C t else 0)
      = ∑ t ∈ Finset.Ico a b, W.hit C t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : W.circ (W.h t) = C
    · rw [if_pos ((W.piece_of_circ _ _ (hc.trans hC₀.symm)).trans ha2.symm)]
    · simp [hit, hc]
  rw [hcongr] at h1
  change W.side C (W.h a) = W.side C (W.h a) + _ + W.hit C b at h1
  linear_combination -h1

/-- **Two circles do not cross along the walk**: between two meetings with one circle every other
circle is met an even number of times. -/
theorem even_card_between [DecidableEq ι] (C : κ) {i j : ℕ} (hij : i ≤ j) (hj : j < W.n)
    (hc : W.circ (W.h i) = W.circ (W.h j)) (hne : W.circ (W.h i) ≠ C) :
    ∑ t ∈ Finset.Ico i j, W.hit C t = 0 := by
  have hp := W.piece_of_circ _ _ hc
  by_cases hCi : ∃ t, t ∈ Finset.Ico i j ∧ W.circ (W.h t) = C ∧
      W.piece (W.h t) = W.piece (W.h i)
  · -- the circle is on the piece of the two meetings
    obtain ⟨t₀, -, hCt₀, hpt₀⟩ := hCi
    have h1 := W.side_eq_add C hij hj hp
    rw [← W.side_circ C _ _ hc hne, left_eq_add] at h1
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h1
    by_cases h : W.circ (W.h t) = C
    · rw [if_pos ((W.piece_of_circ _ _ (h.trans hCt₀.symm)).trans hpt₀)]
    · simp [hit, h]
  push Not at hCi
  clear hc hne
  induction hd : j - i using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    by_cases hmid : ∃ t, i < t ∧ t < j ∧ W.piece (W.h t) = W.piece (W.h i)
    · obtain ⟨t, hit, htj, hpt⟩ := hmid
      rw [← Finset.sum_Ico_consecutive _ hit.le htj.le,
        ih (t - i) (by omega) hit.le (by omega) hpt.symm
          (fun s hs => hCi s (Finset.Ico_subset_Ico_right htj.le hs)) rfl,
        ih (j - t) (by omega) htj.le hj (hpt.trans hp)
          (fun s hs h => hpt ▸ hCi s (Finset.Ico_subset_Ico_left hit.le hs) h) rfl, add_zero]
    · push Not at hmid
      refine W.sum_hit_of_successive C hlt hj hp hmid fun t hit _ h => hit.lt_of_ne ?_
      rintro rfl
      exact hCi i (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩) h rfl

/-- The number of meetings with a circle between two meetings with it has the parity of their
distance. -/
theorem natCast_sub_eq [DecidableEq ι] {i j : ℕ} (hij : i ≤ j) (hj : j < W.n)
    (hc : W.circ (W.h i) = W.circ (W.h j)) :
    ((j - i : ℕ) : ZMod 2) = ∑ t ∈ Finset.Ico i j, W.hit (W.circ (W.h i)) t := by
  have hcard : ((j - i : ℕ) : ZMod 2) = ∑ C ∈ insert (W.circ (W.h i))
      ((Finset.Ico i j).image fun t => W.circ (W.h t)), ∑ t ∈ Finset.Ico i j, W.hit C t := by
    rw [Finset.sum_comm, ← Nat.card_Ico, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [hit, Finset.sum_ite_eq, Nat.cast_one]
    rw [if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))]
  rw [hcard]
  exact Finset.sum_eq_single _ (fun C _ hC => W.even_card_between C hij hj hc (Ne.symm hC))
    fun h => absurd (Finset.mem_insert_self _ _) h

/-- The number of meetings with a circle. -/
def count (C : κ) (m : ℕ) : ℕ := ((Finset.range m).filter fun t => W.circ (W.h t) = C).card

/-- The number of meetings modulo two is the sum of their indicators. -/
theorem natCast_count (C : κ) (m : ℕ) :
    (W.count C m : ZMod 2) = ∑ t ∈ Finset.range m, W.hit C t := by
  rw [count, Finset.natCast_card_filter]
  rfl

/-- One more step adds one meeting exactly if it meets the circle. -/
theorem count_succ (C : κ) (m : ℕ) :
    W.count C (m + 1) = W.count C m + if W.circ (W.h m) = C then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-- The meetings with a circle alternate in sign, starting with the first one. -/
theorem neg_one_pow_eq [DecidableEq ι] {i j : ℕ} (hij : i ≤ j) (hj : j < W.n)
    (hc : W.circ (W.h i) = W.circ (W.h j))
    (hfirst : ∀ t, t < i → W.circ (W.h t) ≠ W.circ (W.h i)) :
    (-1 : ℤ) ^ j = (-1) ^ i * (-1) ^ W.count (W.circ (W.h i)) j := by
  have h := W.natCast_sub_eq hij hj hc
  have hs : ∑ t ∈ Finset.range i, W.hit (W.circ (W.h i)) t = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (hfirst t (Finset.mem_range.1 ht))
  have h' : ((j - i : ℕ) : ZMod 2) = (W.count (W.circ (W.h i)) j : ZMod 2) := by
    rw [h, natCast_count, ← Finset.sum_range_add_sum_Ico _ hij, hs, zero_add]
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [neg_one_pow_eq_pow_mod_two (n := W.count (W.circ (W.h i)) j), ← h',
    ← neg_one_pow_eq_pow_mod_two, ← pow_add]
  congr 1
  omega

/-- **The alternating sum over the meetings with a circle**: zero if they are even in number, the
sign of the first otherwise. -/
theorem sum_neg_one_pow [DecidableEq ι] {f : ℕ}
    (hfirst : ∀ t, t < f → W.circ (W.h t) ≠ W.circ (W.h f)) :
    ∑ t ∈ Finset.range W.n, (if W.circ (W.h t) = W.circ (W.h f) then (-1 : ℤ) ^ t else 0) =
      if Odd (W.count (W.circ (W.h f)) W.n) then (-1) ^ f else 0 := by
  suffices ∀ m, m ≤ W.n →
      ∑ t ∈ Finset.range m, (if W.circ (W.h t) = W.circ (W.h f) then (-1 : ℤ) ^ t else 0) =
        if Odd (W.count (W.circ (W.h f)) m) then (-1) ^ f else 0 from this W.n le_rfl
  intro m hm
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), count_succ]
    by_cases hmC : W.circ (W.h m) = W.circ (W.h f)
    · have hfm : f ≤ m := not_lt.1 fun h => hfirst m h hmC
      have hpow := W.neg_one_pow_eq hfm (by omega) hmC.symm hfirst
      rw [if_pos hmC, if_pos hmC]
      rcases Nat.even_or_odd (W.count (W.circ (W.h f)) m) with he | ho
      · rw [if_neg (Nat.not_odd_iff_even.2 he), if_pos he.add_one, hpow, he.neg_one_pow]
        ring
      · rw [if_pos ho, if_neg (Nat.not_odd_iff_even.2 ho.add_one), hpow, ho.neg_one_pow]
        ring
    · simp [hmC]

/-- **The parity of the first meeting with an essential circle** is the number of the essential
circles that are met before it. -/
theorem natCast_first [DecidableEq ι] [Fintype κ] {f : ℕ} (hf : f < W.n)
    (hfirst : ∀ t, t < f → W.circ (W.h t) ≠ W.circ (W.h f))
    (hodd : Odd (W.count (W.circ (W.h f)) W.n)) :
    (f : ZMod 2) = ((Finset.univ.filter fun C =>
      Odd (W.count C W.n) ∧ ∃ t, t < f ∧ W.circ (W.h t) = C).card : ZMod 2) := by
  set C₀ := W.circ (W.h f) with hC₀
  have hf' : (f : ZMod 2) = ∑ C, ∑ t ∈ Finset.range f, W.hit C t := by
    rw [Finset.sum_comm]
    simp [hit]
  rw [hf', Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hex : ∃ t, t < f ∧ W.circ (W.h t) = C
  swap
  · rw [if_neg fun h => hex h.2]
    exact Finset.sum_eq_zero fun t ht => if_neg fun h => hex ⟨t, Finset.mem_range.1 ht, h⟩
  -- past the first meeting the circle is met an even number of times
  obtain ⟨s, hsf, hsC⟩ := hex
  have hne : C₀ ≠ C := fun h => hfirst s hsf (hsC.trans h.symm)
  set S := (Finset.range W.n).filter fun t => W.circ (W.h t) = C₀ with hS
  have hfS : f ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hf, rfl⟩
  set l := S.max' ⟨f, hfS⟩ with hl
  obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 (S.max'_mem ⟨f, hfS⟩)
  rw [← hl, Finset.mem_range] at hl1
  rw [← hl] at hl2
  have hfl : f ≤ l := S.le_max' f hfS
  -- the essential circle is not met after its last meeting
  have hafter : ∀ t ∈ Finset.Ico l W.n, W.hit C t = 0 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    refine if_neg fun h => ?_
    have hev := W.even_card_between C₀ (i := s) (j := t) (by omega) ht.2 (hsC.trans h.symm)
      (by rw [hsC]; exact hne.symm)
    have hzero : ∀ u ∈ Finset.range W.n, u ∉ Finset.Ico s t → W.hit C₀ u = 0 := by
      intro u hu hout
      refine if_neg fun hu' => hout (Finset.mem_Ico.2 ⟨?_, ?_⟩)
      · exact not_lt.1 fun h1 => hfirst u (by omega) hu'
      · have hul : u ≤ l := S.le_max' u (Finset.mem_filter.2 ⟨hu, hu'⟩)
        rcases ht.1.eq_or_lt with rfl | hlt
        · exact absurd (hl2.symm.trans h) hne
        · omega
    rw [Finset.sum_subset (fun u hu => Finset.mem_range.2
      ((Finset.mem_Ico.1 hu).2.trans ht.2)) hzero, ← natCast_count] at hev
    exact (ZMod.natCast_ne_zero_iff_odd.2 hodd) hev
  have htotal : (W.count C W.n : ZMod 2) = ∑ t ∈ Finset.range f, W.hit C t := by
    rw [natCast_count, ← Finset.sum_range_add_sum_Ico _ hf.le,
      ← Finset.sum_Ico_consecutive _ hfl hl1.le,
      W.even_card_between C hfl hl1 hl2.symm hne, Finset.sum_eq_zero hafter, add_zero, add_zero]
  rw [← htotal]
  by_cases ho : Odd (W.count C W.n)
  · rw [if_pos ⟨ho, s, hsf, hsC⟩, ZMod.natCast_eq_one_iff_odd.2 ho]
  · rw [if_neg fun h => ho h.1, ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 ho)]

end FaceWalk

end Diagram
