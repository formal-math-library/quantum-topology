/-
A maximum passes a maximum away from it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.MaximumPush
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.ShortProducts

/-!
# Two maxima

The products of two maxima are the same in both orders: a state below both fixes the two states
between, and spreading past one maximum takes the differential of the other to its differential.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.CapsPast`: corresponding pairs of generators.

## Main results

* `BorderedKnot.maximum_past_maximum`: the two orders agree.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k a b : ℕ} {S : Finset ℕ} {up up' : Bool}

/-- The upward points below two maxima do not depend on their order. -/
theorem maximumPoints_comm (hab : a ≤ b) (S : Finset ℕ) (up up' : Bool) :
    maximumPoints a up (maximumPoints b up' S) =
      maximumPoints (b + 2) up' (maximumPoints a up S) := by
  simp only [maximumPoints, Finset.image_insert, Finset.image_image]
  rw [Finset.insert_comm]
  refine congrArg₂ insert ?_ (congrArg₂ insert ?_ (Finset.image_congr fun t _ => ?_))
  · cases up' <;> simp only [Bool.false_eq_true, if_true, if_false, shiftUp] <;> split_ifs <;> omega
  · cases up <;> simp only [Bool.false_eq_true, if_true, if_false, shiftUp] <;> split_ifs <;> omega
  · simp only [Function.comp_apply, shiftUp]
    split_ifs <;> omega

namespace SliceState

variable {x y w z : Finset ℕ}

/-- The left one of two maxima may be made last. -/
theorem MaxPair.allowed_left (ha : 1 ≤ a) (hab : a ≤ b) (h : MaxPair (b + 2) x y)
    (h' : MaxPair a y z) : a ∈ x ∧ ¬ (a - 1 ∈ x ∧ a + 1 ∈ x) := by
  obtain ⟨-, -, l₁, m₁, h₁⟩ := h
  obtain ⟨e₂, o₂, -, -, -⟩ := h'
  constructor <;> grind

/-- The right one of two maxima may be made last. -/
theorem MaxPair.allowed_right (ha : 1 ≤ a) (hab : a ≤ b) (h : MaxPair a x y)
    (h' : MaxPair b y z) : b + 2 ∈ x ∧ ¬ (b + 2 - 1 ∈ x ∧ b + 2 + 1 ∈ x) := by
  obtain ⟨-, -, l₁, m₁, h₁⟩ := h
  obtain ⟨e₂, o₂, -, -, -⟩ := h'
  constructor <;> grind

/-- The states between two maxima made in either order. -/
theorem MaxPair.comm_left (ha : 1 ≤ a) (hab : a ≤ b) (h : MaxPair (b + 2) x y)
    (h' : MaxPair a y z) (k : MaxPair a x w) : MaxPair b w z := by
  obtain ⟨e₁, o₁, l₁, m₁, h₁⟩ := h
  obtain ⟨e₂, o₂, l₂, m₂, h₂⟩ := h'
  obtain ⟨e₃, o₃, l₃, m₃, h₃⟩ := k
  constructor <;> grind

/-- The states between two maxima made in the other order. -/
theorem MaxPair.comm_right (ha : 1 ≤ a) (hab : a ≤ b) (h : MaxPair a x y)
    (h' : MaxPair b y z) (k : MaxPair (b + 2) x w) : MaxPair a w z := by
  obtain ⟨e₁, o₁, l₁, m₁, h₁⟩ := h
  obtain ⟨e₂, o₂, l₂, m₂, h₂⟩ := h'
  obtain ⟨e₃, o₃, l₃, m₃, h₃⟩ := k
  constructor <;> grind

end SliceState

/-- Two maxima made in either order over one state, down to one state. -/
structure CapsPast (Z : MaxGen (m + 2) (k + 1) (b + 2)) (z : MaxGen m k a)
    (Y : MaxGen (m + 2) (k + 1) a) (w : MaxGen m k b) : Prop where
  same : Z.1 = Y.1
  upper : aboveMaximum Z.1 Z.2 = z.1
  upper' : aboveMaximum Y.1 Y.2 = w.1
  top : aboveMaximum z.1 z.2 = aboveMaximum w.1 w.2

/-- The pairs in one order correspond to those in the other. -/
theorem exists_capsPast_left (hab : a ≤ b) (Z : MaxGen (m + 2) (k + 1) (b + 2))
    (z : MaxGen m k a) (h : aboveMaximum Z.1 Z.2 = z.1) :
    ∃ (Y : MaxGen (m + 2) (k + 1) a) (w : MaxGen m k b), CapsPast Z z Y w := by
  obtain ⟨ha, ham⟩ := z.2.1
  have P := h ▸ maxPair_aboveMaximum Z.1 Z.2
  have P' := maxPair_aboveMaximum z.1 z.2
  let Y : MaxGen (m + 2) (k + 1) a :=
    ⟨Z.1, ⟨ha, by omega⟩, P.allowed_left ha hab P'⟩
  have Q := P.comm_left ha hab P' (maxPair_aboveMaximum Y.1 Y.2)
  let w : MaxGen m k b := ⟨aboveMaximum Y.1 Y.2, ⟨by omega, by
    have := Z.2.1.2
    omega⟩, Q.mem, Q.one⟩
  exact ⟨Y, w, rfl, h, rfl, Subtype.ext (Q.upper_ext (maxPair_aboveMaximum w.1 w.2))⟩

/-- The pairs in the other order correspond to those in the first. -/
theorem exists_capsPast_right (hab : a ≤ b) (Y : MaxGen (m + 2) (k + 1) a)
    (w : MaxGen m k b) (h : aboveMaximum Y.1 Y.2 = w.1) :
    ∃ (Z : MaxGen (m + 2) (k + 1) (b + 2)) (z : MaxGen m k a), CapsPast Z z Y w := by
  obtain ⟨ha, -⟩ := Y.2.1
  obtain ⟨hb, hbm⟩ := w.2.1
  have P := h ▸ maxPair_aboveMaximum Y.1 Y.2
  have P' := maxPair_aboveMaximum w.1 w.2
  let Z : MaxGen (m + 2) (k + 1) (b + 2) :=
    ⟨Y.1, ⟨by omega, by omega⟩, P.allowed_right ha hab P'⟩
  have Q := P.comm_right ha hab P' (maxPair_aboveMaximum Z.1 Z.2)
  let z : MaxGen m k a := ⟨aboveMaximum Z.1 Z.2, ⟨ha, by omega⟩, Q.mem, Q.one⟩
  exact ⟨Z, z, rfl, rfl, h, Subtype.ext ((maxPair_aboveMaximum z.1 z.2).upper_ext Q)⟩

namespace CapsPast

variable {Z Z' : MaxGen (m + 2) (k + 1) (b + 2)} {z z' : MaxGen m k a}
  {Y Y' : MaxGen (m + 2) (k + 1) a} {w w' : MaxGen m k b}

/-- The counts at the two maxima. -/
theorem counts (hab : a ≤ b) (h : CapsPast Z z Y w) :
    countFrom Y.1.1 a = countFrom z.1.1 a + 1 ∧ countFrom Z.1.1 (b + 2) = countFrom w.1.1 b := by
  constructor
  · rw [← h.same, ← h.upper]
    exact (maxPair_aboveMaximum Z.1 Z.2).countFrom_low (by omega)
  · rw [h.same, ← h.upper']
    exact (maxPair_aboveMaximum Y.1 Y.2).countFrom_high hab

/-- The states between are equal when the count at the left maximum and the top are. -/
theorem left_iff (hab : a ≤ b) (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w') :
    z = z' ↔ countFrom Y.1.1 a = countFrom Y'.1.1 a ∧
      aboveMaximum w.1 w.2 = aboveMaximum w'.1 w'.2 := by
  rw [← h.top, ← h'.top, (h.counts hab).1, (h'.counts hab).1, add_left_inj]
  exact ⟨fun e => by subst e; exact ⟨rfl, rfl⟩, fun e => maxGen_ext e.2 e.1⟩

/-- The states between are equal when the count at the right maximum and the top are. -/
theorem right_iff (hab : a ≤ b) (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w') :
    w = w' ↔ countFrom Z.1.1 (b + 2) = countFrom Z'.1.1 (b + 2) ∧
      aboveMaximum z.1 z.2 = aboveMaximum z'.1 z'.2 := by
  rw [h.top, h'.top, (h.counts hab).2, (h'.counts hab).2]
  exact ⟨fun e => by subst e; exact ⟨rfl, rfl⟩, fun e => maxGen_ext e.2 e.1⟩

variable (hS : maximumPoints a up (maximumPoints b up' S) =
  maximumPoints (b + 2) up' (maximumPoints a up S))

/-- The differential of the right maximum, pushed past the left one. -/
theorem push_turned_right (hab : a ≤ b) (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w') :
    castAlgebra hS (pushTo up Y Y' (ofOption (turned S up' w w'))) =
      if z = z' then ofOption (turned (maximumPoints a up S) up' Z Z') else 0 := by
  by_cases e : z = z'
  · rw [if_pos e]
    obtain ⟨hc, ht⟩ := (h.left_iff hab h').1 e
    have hu : aboveMaximum Z.1 Z.2 = aboveMaximum Z'.1 Z'.2 := by rw [h.upper, h'.upper, e]
    have hiff : w = w' ↔ Z = Z' := ⟨fun ew => Subtype.ext (by
        rw [h.same, h'.same, maxGen_ext (by rw [h.upper', h'.upper', ew]) hc]), fun eZ => by
      rw [h.right_iff hab h', eZ, e]
      exact ⟨rfl, rfl⟩⟩
    unfold turned
    by_cases hw : w = w'
    · rw [if_pos hw, if_pos (hiff.1 hw), pushTo_ofData,
        if_pos ⟨hc, h.upper'.symm, h'.upper'.symm⟩, castAlgebra_ofData, ← h.same, ← h'.same]
      congr 2
      · funext t
        unfold maxEnds SlicePure.raise spreadAt
        cases up' <;> simp <;> split_ifs <;> omega
      · cases up' <;> simp [maxEnds, shiftUp, show ¬ b < a by omega, show ¬ b + 1 < a by omega]
    · rw [if_neg hw, if_neg fun eZ => hw (hiff.2 eZ), if_pos ht, if_pos hu, pushTo_ofData,
        if_pos ⟨hc, h.upper'.symm, h'.upper'.symm⟩, castAlgebra_ofData, ← h.same, ← h'.same]
      congr 2
      · funext t
        simp only [spreadAt]
        split_ifs <;> omega
  · rw [if_neg e]
    unfold turned
    by_cases hw : w = w'
    · rw [if_pos hw, pushTo_ofData, if_neg fun c => e ((h.left_iff hab h').2 ⟨c.1, hw ▸ rfl⟩),
        map_zero]
    · rw [if_neg hw]
      by_cases ht : aboveMaximum w.1 w.2 = aboveMaximum w'.1 w'.2
      · rw [if_pos ht, pushTo_ofData, if_neg fun c => e ((h.left_iff hab h').2 ⟨c.1, ht⟩),
          map_zero]
      · rw [if_neg ht]
        simp [ofOption]

/-- The differential of the left maximum, pushed past the right one. -/
theorem push_turned_left (hab : a ≤ b) (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w') :
    pushTo up' Z Z' (ofOption (turned S up z z')) =
      if w = w' then castAlgebra hS (ofOption (turned (maximumPoints b up' S) up Y Y')) else 0 := by
  by_cases e : w = w'
  · rw [if_pos e]
    obtain ⟨hc, ht⟩ := (h.right_iff hab h').1 e
    have hu : aboveMaximum Y.1 Y.2 = aboveMaximum Y'.1 Y'.2 := by rw [h.upper', h'.upper', e]
    have hiff : z = z' ↔ Y = Y' := ⟨fun ez => Subtype.ext (by
        rw [← h.same, ← h'.same, maxGen_ext (by rw [h.upper, h'.upper, ez]) hc]), fun eY => by
      rw [h.left_iff hab h', eY, e]
      exact ⟨rfl, rfl⟩⟩
    unfold turned
    by_cases hz : z = z'
    · rw [if_pos hz, if_pos (hiff.1 hz), pushTo_ofData,
        if_pos ⟨hc, h.upper.symm, h'.upper.symm⟩, castAlgebra_ofData, h.same, h'.same]
      congr 2
      · funext t
        unfold maxEnds SlicePure.raise spreadAt
        cases up <;> simp <;> split_ifs <;> omega
      · cases up <;>
          simp [maxEnds, shiftUp, show a < b + 2 by omega, show a + 1 < b + 2 by omega]
    · rw [if_neg hz, if_neg fun eY => hz (hiff.2 eY), if_pos ht, if_pos hu, pushTo_ofData,
        if_pos ⟨hc, h.upper.symm, h'.upper.symm⟩, castAlgebra_ofData, h.same, h'.same]
      congr 2
      · funext t
        simp only [spreadAt]
        split_ifs <;> omega
  · rw [if_neg e]
    unfold turned
    by_cases hz : z = z'
    · rw [if_pos hz, pushTo_ofData, if_neg fun c => e ((h.right_iff hab h').2 ⟨c.1, hz ▸ rfl⟩)]
    · rw [if_neg hz]
      by_cases ht : aboveMaximum z.1 z.2 = aboveMaximum z'.1 z'.2
      · rw [if_pos ht, pushTo_ofData, if_neg fun c => e ((h.right_iff hab h').2 ⟨c.1, ht⟩)]
      · rw [if_neg ht]
        simp [ofOption]

/-- An input pushed past both maxima. -/
theorem push_pushed (hab : a ≤ b) (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w')
    (p : PureElement m k S) :
    pushTo up' Z Z' (ofOption (pushed up z p z')) =
      castAlgebra hS (pushTo up Y Y' (ofOption (pushed up' w p w'))) := by
  obtain ⟨h₁, h₂⟩ := h.counts hab
  obtain ⟨h₁', h₂'⟩ := h'.counts hab
  have hc : ∀ (P : Prop), (countFrom z.1.1 a = countFrom z'.1.1 a ∧ P ∧
      countFrom Z.1.1 (b + 2) = countFrom Z'.1.1 (b + 2)) ↔
      (countFrom w.1.1 b = countFrom w'.1.1 b ∧ P ∧
        countFrom Y.1.1 a = countFrom Y'.1.1 a) := fun P => by
    rw [h₁, h₁', h₂, h₂', add_left_inj]
    tauto
  unfold pushed
  by_cases hP : p.left = aboveMaximum z.1 z.2 ∧ p.right = aboveMaximum z'.1 z'.2
  swap
  · rw [if_neg fun c => hP c.2,
      if_neg fun c => hP ⟨c.2.1.trans h.top.symm, c.2.2.trans h'.top.symm⟩]
    simp [ofOption]
  have hP' : p.left = aboveMaximum w.1 w.2 ∧ p.right = aboveMaximum w'.1 w'.2 :=
    ⟨hP.1.trans h.top, hP.2.trans h'.top⟩
  by_cases e : countFrom z.1.1 a = countFrom z'.1.1 a ∧
      countFrom w.1.1 b = countFrom w'.1.1 b
  · rw [if_pos ⟨e.1, hP⟩, if_pos ⟨e.2, hP'⟩, pushTo_ofData, pushTo_ofData,
      if_pos ⟨by rw [h₂, h₂', e.2], h.upper.symm, h'.upper.symm⟩,
      if_pos ⟨by rw [h₁, h₁', e.1], h.upper'.symm, h'.upper'.symm⟩, castAlgebra_ofData, h.same,
      h'.same]
    congr 2
    · funext t
      unfold spreadAt
      split_ifs <;> first | rfl | omega
    · rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun t _ => ?_
      simp only [Function.comp_apply, shiftUp]
      split_ifs <;> omega
  · rw [not_and_or] at e
    rcases e with e | e
    · rw [if_neg fun c => e c.1]
      split_ifs
      · rw [pushTo_ofData, if_neg fun c => e (by rw [h₁, h₁', add_left_inj] at c; exact c.1)]
        simp [ofOption]
      · simp [ofOption]
    · rw [if_neg fun c : countFrom w.1.1 b = _ ∧ _ => e c.1]
      split_ifs
      · rw [pushTo_ofData, if_neg fun c => e (by rw [h₂, h₂'] at c; exact c.1)]
        simp [ofOption]
      · simp [ofOption]

end CapsPast

/-- The terms of two maxima in either order agree on corresponding generators. -/
theorem CapsPast.terms_push {Z Z' : MaxGen (m + 2) (k + 1) (b + 2)} {z z' : MaxGen m k a}
    {Y Y' : MaxGen (m + 2) (k + 1) a} {w w' : MaxGen m k b} (hab : a ≤ b)
    (hS : maximumPoints a up (maximumPoints b up' S) =
      maximumPoints (b + 2) up' (maximumPoints a up S))
    (h : CapsPast Z z Y w) (h' : CapsPast Z' z' Y' w') (as : List (PureElement m k S)) :
    (if as = [] ∧ @Eq (maximum m k S a up).Gen z z' then
        (maximum (m + 2) (k + 1) (maximumPoints a up S) (b + 2) up').op Z [] Z' else 0) +
      extend (fun q => (maximum (m + 2) (k + 1) (maximumPoints a up S) (b + 2) up').op Z [q] Z')
        ((maximum m k S a up).op z as z') =
    castAlgebra hS ((if as = [] ∧ @Eq (maximum m k S b up').Gen w w' then
          (maximum (m + 2) (k + 1) (maximumPoints b up' S) a up).op Y [] Y' else 0) +
      extend (fun q => (maximum (m + 2) (k + 1) (maximumPoints b up' S) a up).op Y [q] Y')
        ((maximum m k S b up').op w as w')) := by
  rw [extend_maximum_op, extend_maximum_op, map_add, apply_ite (castAlgebra hS), map_zero]
  rcases as with _ | ⟨p, _ | ⟨q, r⟩⟩
  · rw [maximum_op_nil, maximum_op_nil, maximum_op_nil, maximum_op_nil,
      h.push_turned_left hS hab h', h.push_turned_right hS hab h']
    simp only [true_and]
    rw [add_comm (G := SliceAlgebra (m + 2 + 2) (k + 1 + 1) _)]
    congr 1 <;> exact if_congr Iff.rfl rfl rfl
  · rw [maximum_op_single, maximum_op_single, h.push_pushed hS hab h']
    simp
  · rw [maximum_op_long z z' (p :: q :: r) (by simp), maximum_op_long w w' (p :: q :: r) (by simp)]
    simp

/-- The products of two maxima agree in either order, up to the names of generators. -/
theorem maximum_past_maximum (hab : a ≤ b) :
    (((maximum (m + 2) (k + 1) (maximumPoints b up' S) a up).box
        (maximum m k S b up')).retarget (maximumPoints_comm hab S up up')).IsRelabelledTo
      ((maximum (m + 2) (k + 1) (maximumPoints a up S) (b + 2) up').box
        (maximum m k S a up)) := by
  let P := ((maximum (m + 2) (k + 1) (maximumPoints b up' S) a up).box (maximum m k S b up')).Gen
  let Q := ((maximum (m + 2) (k + 1) (maximumPoints a up S) (b + 2) up').box
    (maximum m k S a up)).Gen
  have hex : ∀ p : P, ∃ q : Q, CapsPast q.1.1 q.1.2 p.1.1 p.1.2 := fun p => by
    obtain ⟨Z, z, h⟩ := exists_capsPast_right hab p.1.1 p.1.2 p.2
    exact ⟨⟨(Z, z), h.upper⟩, h⟩
  choose f hf using hex
  have hbij : Function.Bijective f := by
    refine ⟨fun p p' e => ?_, fun q => ?_⟩
    · have h := hf p
      have h' := hf p'
      rw [← e] at h'
      have eY : p.1.1 = p'.1.1 := Subtype.ext (h.same.symm.trans h'.same)
      exact Subtype.ext (Prod.ext eY (Subtype.ext (h.upper'.symm.trans
        ((congrArg (fun v : MaxGen (m + 2) (k + 1) a => aboveMaximum v.1 v.2) eY).trans
          h'.upper'))))
    · obtain ⟨Y, w, h⟩ := exists_capsPast_left hab q.1.1 q.1.2 q.2
      refine ⟨⟨(Y, w), h.upper'⟩, ?_⟩
      have h' := hf ⟨(Y, w), h.upper'⟩
      have eZ : (f ⟨(Y, w), h.upper'⟩).1.1 = q.1.1 := Subtype.ext (h'.same.trans h.same.symm)
      exact Subtype.ext (Prod.ext eZ (Subtype.ext (h'.upper.symm.trans
        ((congrArg (fun v : MaxGen (m + 2) (k + 1) (b + 2) => aboveMaximum v.1 v.2) eZ).trans
          h.upper))))
  refine isRelabelledTo_retarget _ (Equiv.ofBijective f hbij) (fun p => (hf p).same)
    (fun p => (hf p).top) (fun _ => rfl) (fun _ => rfl) fun p as p' => ?_
  refine (box_op_of_length_one (fun g as g' h => maximum_op_long g g' as h) _ _ as).trans
    (Eq.trans ?_ (congrArg (castAlgebra _)
      (box_op_of_length_one (fun g as g' h => maximum_op_long g g' as h) p p' as)).symm)
  exact CapsPast.terms_push hab _ (hf p) (hf p') as

end BorderedKnot
