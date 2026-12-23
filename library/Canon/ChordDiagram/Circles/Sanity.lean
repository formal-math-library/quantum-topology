import Canon.ChordDiagram.Circles
import Canon.Lemmas.ChordDiagram.Order
import Mathlib.Tactic

/-!
# Tests for chord diagrams on circles

Small diagrams are compared by evaluation. The general facts are proved in
`Canon.Lemmas.ChordDiagram.Code` and `Canon.Lemmas.ChordDiagram.Order` and restated at the end:
two Gauss codes give the same diagram exactly when they differ by rotating the words and renaming
the letters, every code of a diagram names each of its chords exactly twice and has twice as many
letters as the diagram has chords, and the finite set `OnCircles.ofOrder k m` consists of the
diagrams of order `m`.  The last tests are about the order: it is the number of the names of
chords in a code, it is zero only for the diagram without chords and one, on the circle, only for
the circle with one chord, it is `n` for the diagram of `n` chords that cross each other, and
adding a chord raises it by one.
-/

namespace ChordDiagram
namespace CirclesSanity

/-- The two chord diagrams of order two on the circle are different. -/
theorem cross_ne_parallel :
    OnCircles.mk ![[0, 1, 0, 1]] (by decide) ≠ OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  decide

/-- Rotation and renaming do not change the diagram. -/
theorem rotate_rename :
    OnCircles.mk ![[0, 1, 1, 2, 0, 2]] (by decide)
      = OnCircles.mk ![[7, 5, 7, 3, 3, 5]] (by decide) := by
  decide

/-- A chord diagram and its mirror image, read against the orientation of the circle, can be
different (CDM p.80). -/
theorem mirror_ne :
    OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide)
      ≠ OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) := by
  decide

/-- The circles are numbered: moving a chord to the other circle changes the diagram. -/
theorem swap_circles_ne :
    OnCircles.mk ![[0, 0], []] (by decide) ≠ OnCircles.mk ![[], [0, 0]] (by decide) := by
  decide

/-- Chords may join two circles: a Gauss code on two circles. -/
theorem isCode_two_circles : IsCode ![[0, 1, 0], [1, 2, 2]] := by decide

/-- Three chords join two circles; on the second circle their feet come in the same cyclic order
as on the first, or in the opposite one. These are different diagrams. -/
theorem two_circles_cyclic_order :
    OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide)
      ≠ OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide) := by
  decide

/-- Each circle may be rotated by itself. -/
theorem rotate_second_circle :
    OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide)
      = OnCircles.mk ![[0, 1, 2], [1, 2, 0]] (by decide) := by
  decide

/-- The diagram of two crossing chords on the circle has order two. -/
theorem order_cross : (OnCircles.mk ![[0, 1, 0, 1]] (by decide)).order = 2 := by decide

/-- A diagram of three chords on two circles has order three. -/
theorem order_two_circles : (OnCircles.mk ![[0, 1, 0], [1, 2, 2]] (by decide)).order = 3 := by
  decide

/-- A word in which a chord is named once only is not a Gauss code. -/
theorem not_code : ¬ IsCode ![[0, 1, 0]] := by decide

/-- There is one chord diagram of order `0` on the circle, the circle without chords. -/
theorem card_ofOrder_zero : (OnCircles.ofOrder 1 0).card = 1 := by decide

/-- `A₁` has one element (CDM p.80). -/
theorem card_ofOrder_one : (OnCircles.ofOrder 1 1).card = 1 := by decide

/-- `A₂` has two elements (CDM p.80). -/
theorem card_ofOrder_two : (OnCircles.ofOrder 1 2).card = 2 := by decide

/-- `A₃` has five elements (CDM p.80). -/
theorem card_ofOrder_three : (OnCircles.ofOrder 1 3).card = 5 := by decide

/-- On two circles there are three diagrams with one chord: the chord lies on the first circle,
on the second, or joins the two. -/
theorem card_ofOrder_two_circles : (OnCircles.ofOrder 2 1).card = 3 := by decide

/-- On two circles there are eight diagrams with two chords. -/
theorem card_ofOrder_two_circles_two : (OnCircles.ofOrder 2 2).card = 8 := by decide

/-- Without circles there is the empty diagram only. -/
theorem card_ofOrder_no_circle :
    (OnCircles.ofOrder 0 0).card = 1 ∧ (OnCircles.ofOrder 0 1).card = 0 := by
  decide

/-- The diagram of two crossing chords is one of the diagrams of order two on the circle. -/
theorem cross_mem_ofOrder : OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∈ OnCircles.ofOrder 1 2 := by
  decide

/-- The diagram of two crossing chords is not one of the diagrams of order three. -/
theorem cross_not_mem_ofOrder :
    OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∉ OnCircles.ofOrder 1 3 := by
  decide

variable {k : ℕ}

/-- Every code stored in a chord diagram is a Gauss code: each chord that it names is named
exactly twice. -/
theorem isCode_of_mem (D : OnCircles k) {w : Fin k → List ℕ} (hw : w ∈ D.1) : IsCode w := by
  obtain ⟨w₀, h₀, hD⟩ := D.2
  rw [← hD] at hw
  obtain ⟨v, hv, rfl⟩ := mem_codes.mp hw
  have hvc : IsCode v := h₀.of_isRotated hv
  exact hvc.map _ fun a ha b _ hab => (List.idxOf_inj ha).mp hab

/-- A word in which a chord is named once only is a code of no chord diagram. -/
theorem not_mem_of_count_one (D : OnCircles 1) : ![[0, 1, 0]] ∉ D.1 :=
  fun h => absurd (isCode_of_mem D h) (by decide)

/-- A word in which a chord is named three times is a code of no chord diagram. -/
theorem not_mem_of_count_three (D : OnCircles 1) : ![[0, 0, 0]] ∉ D.1 :=
  fun h => absurd (isCode_of_mem D h) (by decide)

/-- A chord diagram of order `n` has `2 n` end points of chords: the words of each of its codes
have `2 n` letters in all. -/
theorem sum_length_eq_two_mul_order (D : OnCircles k) {w : Fin k → List ℕ} (hw : w ∈ D.1) :
    ∑ c, (w c).length = 2 * D.order := by
  obtain ⟨w₀, h₀, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := mem_codes.mp (show w ∈ codes w₀ from hw)
  have h1 : ∑ c, (standardize v c).length = ∑ c, (w₀ c).length :=
    Finset.sum_congr rfl fun c _ => by rw [length_standardize, (hv c).perm.length_eq]
  rw [h1, OnCircles.order_mk, ← length_flat, h₀.length_flat]
  omega

/-- Two Gauss codes give the same chord diagram exactly when the second is obtained from the first
by rotating each word and then renaming the letters, different letters getting different names. -/
theorem mk_eq_mk_iff {w w' : Fin k → List ℕ} (hw : IsCode w) (hw' : IsCode w') :
    OnCircles.mk w' hw' = OnCircles.mk w hw ↔
      ∃ (r : Fin k → ℕ) (f : ℕ → ℕ),
        (∀ a b, (∃ c, a ∈ w c) → (∃ c, b ∈ w c) → f a = f b → a = b) ∧
          ∀ c, w' c = ((w c).rotate (r c)).map f := by
  rw [OnCircles.mk_eq_mk_iff hw hw']
  refine exists₂_congr fun r f => and_congr_left fun _ => ?_
  exact ⟨fun h a b ha hb => h a (mem_flat.mpr ha) b (mem_flat.mpr hb),
    fun h a ha b hb => h a b (mem_flat.mp ha) (mem_flat.mp hb)⟩

/-- Every chord diagram is the diagram of a Gauss code. -/
theorem exists_mk (D : OnCircles k) : ∃ (w : Fin k → List ℕ) (h : IsCode w),
    D = OnCircles.mk w h :=
  D.exists_mk

/-- The set `OnCircles.ofOrder k m` consists of the chord diagrams of order `m` on `k` circles. -/
theorem mem_ofOrder_iff (m : ℕ) (D : OnCircles k) : D ∈ OnCircles.ofOrder k m ↔ D.order = m :=
  OnCircles.mem_ofOrder

/-- The family of empty words is a Gauss code, the code of the diagram without chords. -/
theorem isCode_nil : IsCode fun _ : Fin k => ([] : List ℕ) :=
  fun _ _ h => absurd h List.not_mem_nil

/-- The diagram without chords, on any number of circles, has order zero. -/
theorem order_nil : (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_nil).order = 0 := by
  rw [OnCircles.order_mk]
  simp

/-- The only chord diagram of order zero is the diagram without chords. -/
theorem order_eq_zero_iff (D : OnCircles k) :
    D.order = 0 ↔ D = OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_nil := by
  constructor
  · intro h0
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [OnCircles.order_mk, ← length_flat, hw.length_flat] at h0
    have hnil : flat w = [] := by
      have h1 : (flat w).length = 0 := by
        rw [hw.length_flat]
        omega
      exact List.length_eq_zero_iff.mp h1
    have hw0 : w = fun _ => [] := eq_nil_of_flat_eq_nil hnil
    subst hw0
    rfl
  · rintro rfl
    exact order_nil

/-- The order of the diagram of a Gauss code is the number of its chords: the number of the
different names that occur in the code. -/
theorem order_mk_eq_card_names {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).order = (Finset.univ.biUnion fun c => (w c).toFinset).card := by
  have hset : (Finset.univ.biUnion fun c => (w c).toFinset) = (flat w).toFinset := by
    ext a
    simp [mem_flat]
  rw [hset, List.card_toFinset, OnCircles.order_mk, ← length_flat, hw.length_flat]
  omega

/-- On one circle, the word `0, 1, …, n - 1, 0, 1, …, n - 1`, in which every two chords cross,
is a Gauss code. -/
theorem isCode_range_append_range (n : ℕ) :
    IsCode fun _ : Fin 1 => List.range n ++ List.range n := by
  intro c a ha
  have ha' : a ∈ List.range n := by
    rcases List.mem_append.mp ha with h | h <;> exact h
  rw [Fin.sum_univ_one, List.count_append, List.count_eq_one_of_mem List.nodup_range ha']

/-- The diagram of `n` chords on the circle of which every two cross has order `n`. -/
theorem order_range_append_range (n : ℕ) :
    (OnCircles.mk (fun _ : Fin 1 => List.range n ++ List.range n)
      (isCode_range_append_range n)).order = n := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, List.length_append, List.length_range]
  omega

/-- Adding a chord to a diagram raises its order by one: one foot of the new chord is put at
any place of any circle and the other at the start of any circle. -/
theorem order_insertAt_insertAt {w : Fin k → List ℕ} (hw : IsCode w) (c c' : Fin k) {i b : ℕ}
    (hi : i ≤ (w c).length) (h' : IsCode (insertAt (insertAt w c i b) c' 0 b)) :
    (OnCircles.mk (insertAt (insertAt w c i b) c' 0 b) h').order
      = (OnCircles.mk w hw).order + 1 := by
  rw [OnCircles.order_mk, OnCircles.order_mk, ← length_flat, ← length_flat,
    length_flat_insertAt _ c' (Nat.zero_le _), length_flat_insertAt w c hi, hw.length_flat]
  omega

/-- One chord that joins two circles: each circle carries one foot, and the order is one. -/
theorem order_chord_between_circles : (OnCircles.mk ![[0], [0]] (by decide)).order = 1 := by
  decide

/-- The only chord diagram of order one on the circle is the circle with one chord. -/
theorem order_eq_one_iff (D : OnCircles 1) :
    D.order = 1 ↔ D = OnCircles.mk ![[0, 0]] (by decide) := by
  have h : OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} := by decide
  rw [← OnCircles.mem_ofOrder, h, Finset.mem_singleton]

/-- There are finitely many chord diagrams of each order on `k` circles. -/
theorem finite_order (m : ℕ) : {D : OnCircles k | D.order = m}.Finite :=
  OnCircles.finite_order k m

end CirclesSanity
end ChordDiagram
