/-
The point next to a window: data and moves across it.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Commute

/-!
# The point next to a window

At a point next to a window the letter of weight one moves a particle across that point, so each
term of a matrix has at most one partner on either side, found by turning over the last bit of
the window.  A matrix commutes with the letters there when these partners pair up among the
products that survive in the window wider by that point.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DDWindow.commutesNear`: the condition on a matrix.
* `BorderedKnot.DDWindow.IsShift`: two states differ by one move.

## Main results

* `BorderedKnot.DDWindow.IsShift.isData`: a move carries the data of a letter of weight one.
* `BorderedKnot.DDWindow.isShift_of_place_ne_zero`: the letter of weight one joins such states.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

/-- The last bit of a window on one side, the right one for `true`. -/
def edgeBit (right : Bool) (w : ℕ) : ℕ := if right then w else 0

/-- The number of a point next to a window in the window wider by it. -/
def edgePoint (right : Bool) (w : ℕ) : ℕ := if right then w + 1 else 1

/-- One more bit next to a window. -/
def extendBits (right x : Bool) (b : List Bool) : List Bool := if right then b ++ [x] else x :: b

/-- The state with the bit `e` turned over. -/
def flipBit (w e : ℕ) (b : List Bool) : List Bool :=
  (List.range (w + 1)).map fun a => if a = e then !bit b a else bit b a

/-- The generator with the bit `e` of both states turned over. -/
def flipGen (w e : ℕ) (g : Gen) : Gen := ⟨g.corners, flipBit w e g.top, flipBit w e g.bot⟩

/-- Data with the letter of weight one at the point next to the window. -/
def besideData (right : Bool) (w : ℕ) (d : Data) : Data :=
  let p := edgePoint right w
  let back := if right then 0 else 1
  let wt := fun T : List ℕ =>
    (List.range (w + 1)).map fun s => if s + 1 = p then 1 else wtAt T (s + 1 - back)
  let gens := fun J : List Bool =>
    (List.range (w + 1)).map fun s => decide (s + 1 ≠ p) && genAt J (s + 1 - back)
  ⟨wt d.wt, gens d.gens, wt d.wt', gens d.gens'⟩

/-- Whether a term times the letter next to the window survives from a generator with the bit `x`
outside to one with the opposite bit. -/
def survivesBeside (right : Bool) (w : ℕ) (upA upB : List Bool) (x : Bool) (g h : Gen) (d : Data) :
    Bool :=
  let d' := besideData right w d
  isPure (w + 1) (extendBits right true upA) (extendBits right x g.bot)
      (extendBits right (!x) h.bot) d'.wt d'.gens &&
    isPure (w + 1) (extendBits right true upB) (extendBits right (!x) (complBits w g.top))
      (extendBits right x (complBits w h.top)) d'.wt' d'.gens'

/-- The surviving products of the letter next to the window with the terms of a matrix, from the
generator `i` with the bit `x` outside, on the left and on the right. -/
def nearRow (right : Bool) (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) (i : ℕ)
    (x : Bool) : List (ℕ × Data) :=
  let e := edgeBit right w
  let g := genNum G i
  let g' := flipGen w e g
  (if (bit g.top e == !x) && (bit g.bot e == !x) && decide (g' ∈ G) then
      (rowAt X (G.idxOf g')).filter fun t => survivesBeside right w upA upB x g (genNum H t.1) t.2
    else []) ++
  (rowAt X i).flatMap fun t =>
    let h' := genNum H t.1
    let h := flipGen w e h'
    if (bit h'.top e == !x) && (bit h'.bot e == !x) && decide (h ∈ H) &&
        decide (flipGen w e h = h') && survivesBeside right w upA upB x g h t.2 then
      [(H.idxOf h, t.2)]
    else []

/-- Whether a matrix commutes with the letters next to the window. -/
def commutesNear (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) : Bool :=
  [false, true].all fun right => (List.range G.length).all fun i => [false, true].all fun x =>
    (reduceRow (nearRow right w upA upB G H X i x)).isEmpty

/-- The point next to a window in the slice. -/
def besidePoint (right : Bool) (o w : ℕ) : ℕ := if right then o + w + 1 else o

/-- The interval next to a window. -/
def besideInterval (right : Bool) (o w : ℕ) : ℕ := if right then o + w + 1 else o - 1

/-- The start of the window wider by the point next to it. -/
def besideStart (right : Bool) (o : ℕ) : ℕ := if right then o else o - 1

/-- A particle moves between the intervals `I` and `E`. -/
structure IsShift (I E : ℕ) (x z : Finset ℕ) : Prop where
  off : ∀ a, a ≠ I → a ≠ E → (a ∈ x ↔ a ∈ z)
  exactly : E ∈ x ↔ I ∉ x
  outer : I ∈ z ↔ I ∉ x
  inner : E ∈ z ↔ E ∉ x

/-- A particle moves back as well. -/
theorem IsShift.symm {I E : ℕ} {x z : Finset ℕ} (h : IsShift I E x z) : IsShift I E z x where
  off a h1 h2 := (h.off a h1 h2).symm
  exactly := by
    have := h.exactly
    have := h.outer
    have := h.inner
    tauto
  outer := by
    have := h.outer
    tauto
  inner := by
    have := h.inner
    tauto

/-- Purity reads the directions only where there are exterior generators. -/
theorem isPure_congr_up {w : ℕ} {up up' x y : List Bool} {T : List ℕ} {J : List Bool}
    (h : ∀ s < w, genAt J (s + 1) = true → genAt up (s + 1) = genAt up' (s + 1)) :
    isPure w up x y T J = isPure w up' x y T J := by
  have key : ∀ {u v : List Bool},
      (∀ s < w, genAt J (s + 1) = true → genAt u (s + 1) = genAt v (s + 1)) →
        isPure w u x y T J = true → isPure w v x y T J = true := by
    intro u v huv hp
    simp only [isPure, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hp ⊢
    refine ⟨⟨hp.1.1, fun s hs => ⟨(hp.1.2 s hs).1, ?_⟩⟩, hp.2⟩
    by_cases hg : genAt J (s + 1) = true
    · exact Or.inr (huv s hs hg ▸ (hp.1.2 s hs).2.resolve_left (by simp [hg]))
    · exact Or.inl (by simpa using hg)
  exact Bool.eq_iff_iff.2 ⟨key h, key fun s hs hg => (h s hs hg).symm⟩

/-- Purity of the letter of weight one: the two bits are opposite and change places. -/
theorem bits_of_isPure_shift {up : List Bool} {a b a' b' : Bool}
    (h : isPure 1 up [a, b] [a', b'] [1] [false] = true) : b = !a ∧ a' = !a ∧ b' = a := by
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h Bool.false_ne_true

/-- Purity of the letter of weight two: the bits are the same. -/
theorem bits_of_isPure_double {up : List Bool} {a b a' b' u : Bool}
    (h : isPure 1 up [a, b] [a', b'] [2] [u] = true) : a' = a ∧ b' = b := by
  cases u <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h Bool.false_ne_true

/-- The letter of weight one fits between two states with opposite bits. -/
theorem fitsData_shift (up : List Bool) (a : Bool) :
    fitsData 1 up [a, !a] [!a, a] [1] [false] = true := by
  cases a <;> rfl

/-- The letter of weight two fits between equal states. -/
theorem fitsData_double {u c : Bool} (h : c = true → u = true) (a b : Bool) :
    fitsData 1 [u] [a, b] [a, b] [2] [c] = true := by
  cases c <;> cases u <;> cases a <;> cases b <;> first | rfl | exact absurd (h rfl) (by decide)

variable {m k o w : ℕ} {S S₂ : Finset ℕ} {right : Bool}

/-- The bits of the window wider by the point next to it. -/
theorem bitsAt_beside (hok : right = false → 1 ≤ o) (u : Finset ℕ) :
    bitsAt (besideStart right o) (w + 1) u =
      extendBits right (decide (besideInterval right o w ∈ u)) (bitsAt o w u) := by
  cases right
  · have := hok rfl
    simp only [bitsAt, besideStart, besideInterval, extendBits, Bool.false_eq_true, if_false]
    rw [List.range_succ_eq_map (n := w + 1), List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    rw [show o - 1 + a.succ = o + a by omega]
  · simp only [bitsAt, besideStart, besideInterval, extendBits, if_true]
    rw [List.range_succ (n := w + 1), List.map_append]
    rfl

/-- The upward points of the window wider by the point next to it. -/
theorem upAt_beside (hok : right = false → 1 ≤ o) :
    upAt (besideStart right o) (w + 1) S =
      extendBits right (decide (besidePoint right o w ∈ S)) (upAt o w S) := by
  cases right
  · have := hok rfl
    simp only [upAt, besideStart, besidePoint, extendBits, Bool.false_eq_true, if_false]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by rw [show o - 1 + 0 + 1 = o by omega])
      (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    rw [show o - 1 + a.succ + 1 = o + a + 1 by omega]
  · simp only [upAt, besideStart, besidePoint, extendBits, if_true]
    rw [List.range_succ, List.map_append]
    rfl

/-- Purity with the letter does not read the direction of its point. -/
theorem isPure_beside (hok : right = false → 1 ≤ o) (x y : List Bool) (T : List ℕ)
    (J : List Bool) :
    isPure (w + 1) (upAt (besideStart right o) (w + 1) S) x y T
        ((List.range (w + 1)).map fun s => decide (s + 1 ≠ edgePoint right w) &&
          genAt J (s + 1 - if right then 0 else 1)) =
      isPure (w + 1) (extendBits right true (upAt o w S)) x y T
        ((List.range (w + 1)).map fun s => decide (s + 1 ≠ edgePoint right w) &&
          genAt J (s + 1 - if right then 0 else 1)) := by
  rw [upAt_beside hok]
  refine isPure_congr_up fun s hs hg => ?_
  rw [genAt_map_range _ (by omega) (by omega), Nat.add_sub_cancel, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  cases right <;>
    simp only [edgePoint, extendBits, Bool.false_eq_true, if_false, if_true] at hg ⊢
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by have := hg.1; omega⟩
    simp [genAt]
  · have : s < w := by have := hg.1; omega
    simp [genAt, List.getD_eq_getElem?_getD, List.getElem?_append_left, this, upAt]

/-- The weights of data with the letter next to the window. -/
theorem spreadWt_beside (hok : right = false → 1 ≤ o) (T : List ℕ) :
    spreadWt (besideStart right o) (w + 1) ((List.range (w + 1)).map fun s =>
        if s + 1 = edgePoint right w then 1 else wtAt T (s + 1 - if right then 0 else 1)) =
      fun u => (if u = besidePoint right o w then 1 else 0) + spreadWt o w T u := by
  funext u
  cases right <;> simp only [spreadWt, besideStart, besidePoint, edgePoint, Bool.false_eq_true,
    if_false, if_true]
  · have := hok rfl
    by_cases hu : o - 1 < u ∧ u ≤ o - 1 + (w + 1)
    · rw [if_pos hu, wtAt_map_range _ (by omega) (by omega),
        show u - (o - 1) - 1 + 1 - 1 = u - o by omega]
      by_cases he : u = o
      · simp [he, show o - (o - 1) = 1 by omega]
      · simp [he, show u - (o - 1) - 1 ≠ 0 by omega, show o < u ∧ u ≤ o + w by omega]
    · simp [hu, show u ≠ o by omega, show ¬ (o < u ∧ u ≤ o + w) by omega]
  · by_cases hu : o < u ∧ u ≤ o + (w + 1)
    · rw [if_pos hu, wtAt_map_range _ (by omega) (by omega), Nat.sub_zero,
        show u - o - 1 + 1 = u - o by omega]
      by_cases he : u = o + w + 1
      · simp [he, show o + w + 1 - o = w + 1 by omega]
      · simp [he, show u - o ≠ w + 1 by omega, show o < u ∧ u ≤ o + w by omega]
    · simp [hu, show u ≠ o + w + 1 by omega, show ¬ (o < u ∧ u ≤ o + w) by omega]

/-- The exterior generators of data with the letter next to the window. -/
theorem spreadGens_beside (hok : right = false → 1 ≤ o) (J : List Bool) :
    spreadGens (besideStart right o) (w + 1) ((List.range (w + 1)).map fun s =>
        decide (s + 1 ≠ edgePoint right w) && genAt J (s + 1 - if right then 0 else 1)) =
      spreadGens o w J := by
  ext u
  simp only [mem_spreadGens]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [genAt_map_range _ (by omega) (by omega), Bool.and_eq_true, decide_eq_true_eq] at h3
    cases right <;> simp only [besideStart, edgePoint, Bool.false_eq_true, if_false, if_true,
      Nat.sub_zero] at h1 h2 h3
    · have := hok rfl
      rw [show u - (o - 1) - 1 + 1 - 1 = u - o by omega] at h3
      exact ⟨by omega, by omega, h3.2⟩
    · rw [show u - o - 1 + 1 = u - o by omega] at h3
      exact ⟨by omega, by omega, h3.2⟩
  · rintro ⟨h1, h2, h3⟩
    cases right <;> simp only [besideStart, edgePoint, Bool.false_eq_true, if_false, if_true]
    · have := hok rfl
      refine ⟨by omega, by omega, ?_⟩
      rw [genAt_map_range _ (by omega) (by omega),
        show u - (o - 1) - 1 + 1 - 1 = u - o by omega, h3, Bool.and_true, decide_eq_true_eq]
      omega
    · refine ⟨by omega, by omega, ?_⟩
      rw [genAt_map_range _ (by omega) (by omega), Nat.sub_zero,
        show u - o - 1 + 1 = u - o by omega, h3, Bool.and_true, decide_eq_true_eq]
      omega

/-- The weights of a letter. -/
theorem spreadWt_point {t : ℕ} (ht : 1 ≤ t) (v : ℕ) :
    spreadWt (t - 1) 1 [v] = fun u => if u = t then v else 0 := by
  funext u
  by_cases hu : u = t
  · simp [spreadWt, wtAt, hu, show t - (t - 1) = 1 by omega, show t - 1 < t by omega,
      show t ≤ t - 1 + 1 by omega]
  · simp [spreadWt, hu, show ¬ (t - 1 < u ∧ u ≤ t - 1 + 1) by omega]

/-- The exterior generators of a letter are at its point. -/
theorem eq_of_mem_spreadGens_point {t : ℕ} (ht : 1 ≤ t) {b : Bool} {u : ℕ}
    (h : u ∈ spreadGens (t - 1) 1 [b]) : u = t := by
  obtain ⟨h1, h2, -⟩ := mem_spreadGens.1 h
  omega

/-- The letter of weight one has no exterior generator. -/
theorem spreadGens_shift (t : ℕ) : spreadGens (t - 1) 1 [false] = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨h1, h2, h3⟩ := mem_spreadGens.1 hu
  rw [show u - (t - 1) = 1 by omega] at h3
  simp [genAt] at h3

/-- The interval next to the window and the last one inside are those of the point. -/
theorem beside_intervals (hok : right = false → 1 ≤ o) :
    (besideInterval right o w = besidePoint right o w - 1 ∧
        o + edgeBit right w = besidePoint right o w) ∨
      (besideInterval right o w = besidePoint right o w ∧
        o + edgeBit right w = besidePoint right o w - 1) := by
  cases right
  · exact Or.inl ⟨by simp [besideInterval, besidePoint], by simp [edgeBit, besidePoint]⟩
  · exact Or.inr ⟨by simp [besideInterval, besidePoint], by simp [edgeBit, besidePoint]⟩

/-- States that differ at one move agree outside its point. -/
theorem IsShift.sameOutside_point (hok : right = false → 1 ≤ o) {x z : Finset ℕ}
    (h : IsShift (besideInterval right o w) (o + edgeBit right w) x z) :
    SameOutside (besidePoint right o w - 1) 1 x z := fun a ha => by
  rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    exact h.off a (by omega) (by omega)

/-- A move carries the data of a letter of weight one. -/
theorem IsShift.isData {l : ℕ} {S' : Finset ℕ} (hok : right = false → 1 ≤ o)
    (hle : besidePoint right o w ≤ m) {x z : IdemState m l}
    (h : IsShift (besideInterval right o w) (o + edgeBit right w) x.1 z.1) :
    IsData S' x z (spreadWt (besidePoint right o w - 1) 1 [1])
      (spreadGens (besidePoint right o w - 1) 1 [false]) := by
  have ht : 1 ≤ besidePoint right o w := by
    cases right
    · exact hok rfl
    · simp [besidePoint]
  refine ((h.sameOutside_point hok).isData_iff (by omega) _ _).2 ?_
  rw [bitsAt_point _ ht, bitsAt_point _ ht]
  have key : ∀ a : Bool, decide (besidePoint right o w - 1 ∈ x.1) = a →
      decide (besidePoint right o w ∈ x.1) = !a ∧ decide (besidePoint right o w - 1 ∈ z.1) = !a ∧
        decide (besidePoint right o w ∈ z.1) = a := by
    rintro a rfl
    rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      (have h1 := h.exactly; have h2 := h.outer; have h3 := h.inner
       simp only [e1, e2] at h1 h2 h3
       simp only [decide_eq_decide, ← decide_not]
       tauto)
  obtain ⟨k1, k2, k3⟩ := key _ rfl
  rw [k1, k2, k3]
  exact fitsData_shift _ _

/-- A letter of weight one joins states that differ by a move. -/
theorem isShift_of_place_ne_zero {l : ℕ} {S' : Finset ℕ} (hok : right = false → 1 ≤ o)
    (hle : besidePoint right o w ≤ m) {x z : IdemState m l}
    (hne : (place (besidePoint right o w - 1) 1 x z [1] [false] : SliceAlgebra m l S') ≠ 0) :
    IsShift (besideInterval right o w) (o + edgeBit right w) x.1 z.1 := by
  set t := besidePoint right o w with ht_def
  have ht : 1 ≤ t := by
    cases right
    · exact hok rfl
    · simp [ht_def, besidePoint]
  have hso := sameOutside_of_place_ne_zero hne
  have hp : isPure 1 (upAt (t - 1) 1 S') (bitsAt (t - 1) 1 x.1) (bitsAt (t - 1) 1 z.1) [1] [false] =
      true := by
    by_contra hp
    refine hne (place_eq_zero_of_not_isPure hso (by omega) (fun u => ?_) (Bool.eq_false_iff.2 hp))
    simp [spreadGens_shift]
  rw [bitsAt_point _ ht, bitsAt_point _ ht] at hp
  obtain ⟨h1, h2, h3⟩ := bits_of_isPure_shift hp
  simp only [← decide_not, decide_eq_decide] at h1 h2 h3
  rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    exact ⟨fun a ha ha' => hso a (by omega), by rw [e1, e2]; tauto, by rw [e1]; tauto,
      by rw [e2]; tauto⟩

end BorderedKnot.DDWindow
