/-
The generators of two minima below the leftmost points, in either order.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.States
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# The generators of two minima

The minimum at `3` with the leftmost minimum below it and two leftmost minima have the same
generators: in both products a generator is given by the state above both pieces, which leaves
the intervals `1` and `3` free and occupies two of the intervals `0`, `2` and `4`.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.upperMinima`, `BorderedKnot.lowerMinima`: the two products.
* `BorderedKnot.IsTwiceCupped`: the states above both pieces.
* `BorderedKnot.minimaEquiv`: the correspondence of the generators.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations MinimumQuotient

variable {m k : ℕ} {S : Finset ℕ}

/-- The product of a minimum at `3` with a leftmost minimum below it, the upward points at the
bottom written as those below two leftmost minima. -/
noncomputable abbrev upperMinima (m k : ℕ) (S : Finset ℕ) :
    DAOperations (m - 2 - 2) (k - 1 - 1) (minimumPoints 1 (minimumPoints 1 S)) m k S :=
  (reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1 (minimumPoints 3 S)).box
    (reducedMinimumOver m k (minimumPoints 3 S) 3 S)

/-- The product of two leftmost minima. -/
noncomputable abbrev lowerMinima (m k : ℕ) (S : Finset ℕ) :
    DAOperations (m - 2 - 2) (k - 1 - 1) (minimumPoints 1 (minimumPoints 1 S)) m k S :=
  (firstMinimum (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) (minimumPoints 1 S)).box
    (firstMinimum m k (minimumPoints 1 S) S)

/-- The upward points below the two minima do not depend on their order. -/
theorem minimumPoints_minimumPoints_three (S : Finset ℕ) :
    minimumPoints 1 (minimumPoints 3 S) = minimumPoints 1 (minimumPoints 1 S) := by
  ext t
  rw [mem_minimumPoints, mem_minimumPoints, mem_minimumPoints, mem_minimumPoints]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rfl
  · rw [show shiftUp 1 t = t + 2 by unfold shiftUp; split_ifs <;> omega,
      show shiftUp 3 (t + 2) = shiftUp 1 (t + 2) by unfold shiftUp; split_ifs <;> omega]

/-- The intervals `1` and `3` are free and two of `0`, `2` and `4` are occupied. -/
def IsTwiceCupped (z : Finset ℕ) : Prop :=
  1 ∉ z ∧ 3 ∉ z ∧ (0 ∈ z ∧ 2 ∈ z ∨ 0 ∈ z ∧ 4 ∈ z ∨ 2 ∈ z ∧ 4 ∈ z)

/-- The intervals below a minimum at `3`. -/
theorem mem_belowMinimum_three {z : IdemState m k} (h : IsPreferred m 3 z.1) (t : ℕ) :
    t ∈ (belowMinimum z h).1 ↔
      if t < 2 then t ∈ z.1 else if t = 2 then 2 ∈ z.1 ∧ 4 ∈ z.1 else t + 2 ∈ z.1 := by
  have e : ∀ a, mergeInterval 3 a = if a < 2 then a else if a ≤ 4 then 2 else a - 2 := fun a => by
    unfold mergeInterval; split_ifs <;> omega
  obtain ⟨-, h3, h24⟩ := h
  simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, e]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    by_cases h4 : 4 ∈ z.1
    · rw [if_pos (show 3 + 1 ∈ z.1 from h4)] at hne
      split_ifs <;> grind
    · rw [if_neg (show 3 + 1 ∉ z.1 from h4)] at hne
      split_ifs <;> grind
  · intro ht
    split_ifs at ht with h1 h2
    · exact ⟨t, ⟨by split_ifs <;> omega, ht⟩, by simp [h1]⟩
    · exact ⟨2, ⟨by rw [if_pos (show 3 + 1 ∈ z.1 from ht.2)]; omega, ht.1⟩, by simp [h2]⟩
    · exact ⟨t + 2, ⟨by split_ifs <;> omega, ht⟩, by
        rw [if_neg (by omega), if_neg (by omega)]; omega⟩

/-- A minimum at `3` leaves a leftmost minimum preferred exactly at such states. -/
theorem isPreferred_belowMinimum_three {z : IdemState m k} (h : IsPreferred m 3 z.1) :
    IsPreferred (m - 2) 1 (belowMinimum z h).1 ↔ IsTwiceCupped z.1 := by
  have h0 := mem_belowMinimum_three h 0
  have h1 := mem_belowMinimum_three h 1
  have h2 := mem_belowMinimum_three h 2
  have hm := h.1.2
  have h3 := h.2.1
  have h24 := h.2.2
  simp only [Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h0 h1 h2
  simp only [IsPreferred, IsTwiceCupped, Nat.reduceAdd, Nat.reduceSub, h0, h1, h2] at h24 ⊢
  grind

/-- A leftmost minimum leaves another one preferred exactly at such states. -/
theorem isPreferred_belowMinimum_one (hm : 4 ≤ m) (z : MinGen m k) :
    IsPreferred (m - 2) 1 (belowMinimum z.1 z.2).1 ↔ IsTwiceCupped z.1.1 := by
  have h0 := zero_mem_belowMinimum z
  have h1 := mem_belowMinimum_succ z (t := 1) le_rfl
  have h2 := mem_belowMinimum_succ z (t := 2) (by omega)
  obtain ⟨-, h, h02⟩ := z.2
  simp only [IsPreferred, IsTwiceCupped, Nat.reduceAdd, Nat.reduceSub, h0, h1, h2] at h02 ⊢
  grind

/-- The state above a generator of the minimum at `3` above a leftmost one. -/
theorem upperMinima_right (p : (upperMinima m k S).Gen) :
    4 ≤ m ∧ IsTwiceCupped ((upperMinima m k S).right p).1 := by
  refine ⟨(p.1.2.2 : IsPreferred m 3 _).1.2, (isPreferred_belowMinimum_three p.1.2.2).1 ?_⟩
  have e : p.1.1.1 = belowMinimum p.1.2.1 p.1.2.2 := p.2
  exact e ▸ p.1.1.2

/-- The state above a generator of two leftmost minima. -/
theorem lowerMinima_right (q : (lowerMinima m k S).Gen) :
    4 ≤ m ∧ IsTwiceCupped ((lowerMinima m k S).right q).1 := by
  have h := (q.1.1.2 : IsPreferred (m - 2) 1 _).1.2
  refine ⟨by omega, (isPreferred_belowMinimum_one (by omega) q.1.2).1 ?_⟩
  have e : q.1.1.1 = belowMinimum q.1.2.1 q.1.2.2 := q.2
  exact e ▸ q.1.1.2

/-- A generator of the minimum at `3` above a leftmost one is given by the state above both. -/
theorem upperMinima_right_injective : Function.Injective (upperMinima m k S).right := by
  intro p q e
  have h : p.1.2 = q.1.2 := Subtype.ext e
  exact Subtype.ext (Prod.ext (Subtype.ext (p.2.trans (h ▸ q.2.symm))) h)

/-- A generator of two leftmost minima is given by the state above both. -/
theorem lowerMinima_right_injective : Function.Injective (lowerMinima m k S).right := by
  intro p q e
  have h : p.1.2 = q.1.2 := Subtype.ext e
  exact Subtype.ext (Prod.ext (Subtype.ext (p.2.trans (h ▸ q.2.symm))) h)

/-- Each such state is above a generator of the minimum at `3` above a leftmost one. -/
theorem exists_upperMinima (hm : 4 ≤ m) {z : IdemState m k} (hz : IsTwiceCupped z.1) :
    ∃ p : (upperMinima m k S).Gen, (upperMinima m k S).right p = z := by
  have h : IsPreferred m 3 z.1 := ⟨⟨by omega, hm⟩, hz.2.1, by
    obtain ⟨-, -, h | h | h⟩ := hz <;> simp [h]⟩
  exact ⟨⟨(⟨belowMinimum z h, (isPreferred_belowMinimum_three h).2 hz⟩, ⟨z, h⟩), rfl⟩, rfl⟩

/-- Each such state is above a generator of two leftmost minima. -/
theorem exists_lowerMinima (hm : 4 ≤ m) {z : IdemState m k} (hz : IsTwiceCupped z.1) :
    ∃ q : (lowerMinima m k S).Gen, (lowerMinima m k S).right q = z := by
  have h : IsPreferred m 1 z.1 := ⟨⟨le_rfl, by omega⟩, hz.1, by
    obtain ⟨-, -, h | h | h⟩ := hz <;> simp [h]⟩
  exact ⟨⟨(⟨belowMinimum z h, (isPreferred_belowMinimum_one hm ⟨z, h⟩).2 hz⟩, ⟨z, h⟩), rfl⟩, rfl⟩

/-- The correspondence of the generators: the same state above both pieces. -/
noncomputable def minimaEquiv (m k : ℕ) (S : Finset ℕ) :
    (upperMinima m k S).Gen ≃ (lowerMinima m k S).Gen :=
  Equiv.ofBijective
    (fun p => (exists_lowerMinima (upperMinima_right p).1 (upperMinima_right p).2).choose) <| by
    have spec : ∀ p : (upperMinima m k S).Gen, (lowerMinima m k S).right
        (exists_lowerMinima (S := S) (upperMinima_right p).1 (upperMinima_right p).2).choose =
          (upperMinima m k S).right p := fun p =>
      (exists_lowerMinima (upperMinima_right p).1 (upperMinima_right p).2).choose_spec
    refine ⟨fun p q e => upperMinima_right_injective ?_, fun q => ?_⟩
    · rw [← spec p, ← spec q]
      exact congrArg _ e
    · obtain ⟨p, hp⟩ := exists_upperMinima (S := S) (lowerMinima_right q).1 (lowerMinima_right q).2
      exact ⟨p, lowerMinima_right_injective ((spec p).trans hp)⟩

/-- Corresponding generators have the same state above. -/
theorem minimaEquiv_right (p : (upperMinima m k S).Gen) :
    (lowerMinima m k S).right (minimaEquiv m k S p) = (upperMinima m k S).right p :=
  (exists_lowerMinima (upperMinima_right p).1 (upperMinima_right p).2).choose_spec

/-- Corresponding generators have the same state below. -/
theorem minimaEquiv_left (p : (upperMinima m k S).Gen) :
    (lowerMinima m k S).left (minimaEquiv m k S p) = (upperMinima m k S).left p := by
  have hm := (upperMinima_right p).1
  have hz := minimaEquiv_right p
  generalize minimaEquiv m k S p = q at hz ⊢
  obtain ⟨⟨u, v⟩, hq⟩ := q
  obtain ⟨⟨u', v'⟩, hp⟩ := p
  change u.1 = belowMinimum v.1 v.2 at hq
  change u'.1 = belowMinimum v'.1 v'.2 at hp
  change v.1 = v'.1 at hz
  change belowMinimum u.1 u.2 = belowMinimum u'.1 u'.2
  have mem : ∀ t, t ∈ u.1.1 ↔ t ∈ (belowMinimum v.1 v.2).1 := fun t => by rw [hq]
  have mem' : ∀ t, t ∈ u'.1.1 ↔ t ∈ (belowMinimum v'.1 v'.2).1 := fun t => by rw [hp]
  refine Subtype.ext (Finset.ext fun t => ?_)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mem_belowMinimum u, zero_mem_belowMinimum u', mem, mem, mem', mem',
      zero_mem_belowMinimum v, mem_belowMinimum_succ v (t := 2) (by omega),
      mem_belowMinimum_three v'.2 0, mem_belowMinimum_three v'.2 2, hz]
    simp [and_assoc]
  · rw [mem_belowMinimum_succ u ht, mem_belowMinimum_succ u' ht, mem, mem',
      mem_belowMinimum_succ v (t := t + 2) (by omega), mem_belowMinimum_three v'.2 (t + 2),
      if_neg (by omega), if_neg (by omega), hz]

end BorderedKnot
