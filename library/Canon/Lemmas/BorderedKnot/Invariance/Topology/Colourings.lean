/-
Colourings of the strands of a word of pieces.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Lines
import Mathlib.Data.Multiset.Bind

/-!
# Colourings of words of pieces

A colouring gives one of two colours to each strand of a word of pieces.  On the lines it is
carried like a line of directions, except that the two ends at a turn have the same colour.  The
colours that appear below a word, counted with multiplicity, do not change under the moves of
pieces, so the number of components does not change.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.colourEnds_eq_of_windowEquiv`: moves keep the colourings.
* `BorderedKnot.card_colourTraces`, `BorderedKnot.nodup_colourTraces`: each colouring is counted
  once.
-/

namespace BorderedKnot

open Diagram

/-- The colours that may appear below a piece with the given colours above it. -/
def pieceColours : Piece → List Bool → Multiset (List Bool)
  | (.max, c, _), l =>
    if 1 ≤ c ∧ c ≤ l.length + 1 then
      ↑[l.take (c - 1) ++ false :: false :: l.drop (c - 1),
        l.take (c - 1) ++ true :: true :: l.drop (c - 1)]
    else 0
  | (.min, c, _), l =>
    match l.drop (c - 1) with
    | a :: b :: rest => if 1 ≤ c ∧ a = b then {l.take (c - 1) ++ rest} else 0
    | _ => 0
  | (.crossPos, c, _), l | (.crossNeg, c, _), l =>
    match l.drop (c - 1) with
    | a :: b :: rest => if 1 ≤ c then {l.take (c - 1) ++ b :: a :: rest} else 0
    | _ => 0
  | (.id, _, _), _ => 0

/-- The colours below a word of pieces, once for each colouring. -/
def colourEnds : List Piece → List Bool → Multiset (List Bool)
  | [], l => {l}
  | x :: w, l => (pieceColours x l).bind (colourEnds w)

/-- The colours of the lines below the pieces of a word, for each colouring. -/
def colourTraces : List Piece → List Bool → Multiset (List (List Bool))
  | [], _ => {[]}
  | x :: w, l => (pieceColours x l).bind fun m => (colourTraces w m).map (m :: ·)

/-- The colours below two words. -/
theorem colourEnds_append (v w : List Piece) (l : List Bool) :
    colourEnds (v ++ w) l = (colourEnds v l).bind (colourEnds w) := by
  induction v generalizing l with
  | nil => simp [colourEnds]
  | cons x v ih => simp [colourEnds, ih, Multiset.bind_assoc]

/-- The colourings of two words. -/
theorem mem_colourTraces_append {v w : List Piece} {l : List Bool} {t : List (List Bool)} :
    t ∈ colourTraces (v ++ w) l ↔ ∃ t₁ ∈ colourTraces v l,
      ∃ t₂ ∈ colourTraces w (t₁.getLastD l), t = t₁ ++ t₂ := by
  induction v generalizing l t with
  | nil => simp [colourTraces]
  | cons x v ih =>
    simp only [List.cons_append, colourTraces, Multiset.mem_bind, Multiset.mem_map, ih]
    constructor
    · rintro ⟨m, hm, _, ⟨t₁, h₁, t₂, h₂, rfl⟩, rfl⟩
      refine ⟨m :: t₁, ⟨m, hm, t₁, h₁, rfl⟩, t₂, ?_, rfl⟩
      rwa [List.getLastD_cons]
    · rintro ⟨_, ⟨m, hm, t₁, h₁, rfl⟩, t₂, h₂, rfl⟩
      exact ⟨m, hm, _, ⟨t₁, h₁, t₂, by rwa [List.getLastD_cons] at h₂, rfl⟩, rfl⟩

/-- Each colouring gives one of the colours at the end. -/
theorem card_colourTraces (w : List Piece) (l : List Bool) :
    (colourTraces w l).card = (colourEnds w l).card := by
  induction w generalizing l with
  | nil => rfl
  | cons x w ih => simp [colourTraces, colourEnds, Multiset.card_bind, ih]

/-- The colours below one piece are distinct. -/
theorem nodup_pieceColours (x : Piece) (l : List Bool) : (pieceColours x l).Nodup := by
  obtain ⟨e, c, u⟩ := x
  cases e with
  | max =>
    simp only [pieceColours]
    split <;> simp
  | id => simp [pieceColours]
  | min | crossPos | crossNeg =>
    simp only [pieceColours]
    split
    · split <;> simp
    · simp

/-- No colouring is counted twice. -/
theorem nodup_colourTraces (w : List Piece) (l : List Bool) : (colourTraces w l).Nodup := by
  induction w generalizing l with
  | nil => simp [colourTraces]
  | cons x w ih =>
    rw [colourTraces, Multiset.nodup_bind]
    refine ⟨fun m _ => (ih m).map (List.cons_injective), ?_⟩
    refine (nodup_pieceColours x l).pairwise fun a _ b _ hab => ?_
    rw [Function.onFun, Multiset.disjoint_left]
    rintro _ ha hb
    simp only [Multiset.mem_map] at ha hb
    obtain ⟨s, -, rfl⟩ := ha
    obtain ⟨t, -, h⟩ := hb
    exact hab (by simpa using (List.cons.inj h).1.symm)

/-! ### Pieces between passive strands -/

/-- A piece that fits has a place, and changes the length of the line by its ends. -/
theorem Piece.bounds_of_nextLine {x : Piece} {l m : List Bool} (h : x.nextLine l = some m) :
    x.1 ≠ .id ∧ 1 ≤ x.2.1 ∧ x.2.1 - 1 + x.1.ends true ≤ l.length ∧
      m.length + x.1.ends true = l.length + x.1.ends false := by
  obtain ⟨e, c, u⟩ := x
  cases e with
  | id => simp [Piece.nextLine] at h
  | max =>
    simp only [Piece.nextLine, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hc, rfl⟩ := h
    simp [Elementary.ends]
    omega
  | min | crossPos | crossNeg =>
    simp only [Piece.nextLine] at h
    split at h
    · rename_i a b rest hr
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨hc, rfl⟩ := h
      have := congrArg List.length hr
      simp only [List.length_drop, List.length_cons] at this
      simp [Elementary.ends]
      omega
    · simp at h

/-- The colours below a piece between passive strands. -/
theorem pieceColours_split {e : Elementary} (he : e ≠ .id) (u : Bool) (A P B : List Bool)
    (hP : P.length = e.ends true) :
    pieceColours (e, A.length + 1, u) (A ++ (P ++ B)) =
      (pieceColours (e, 1, u) P).map fun q => A ++ (q ++ B) := by
  cases e with
  | id => exact absurd rfl he
  | max =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 hP
    simp [pieceColours]
  | min =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, P = [a, b] := List.length_eq_two.1 hP
    by_cases h : a = b <;> simp [pieceColours, h]
  | crossPos | crossNeg =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, P = [a, b] := List.length_eq_two.1 hP
    simp [pieceColours]

/-- The number of the colours below one piece. -/
theorem length_of_mem_pieceColours_base {e : Elementary} (he : e ≠ .id) {u : Bool}
    {P q : List Bool} (hP : P.length = e.ends true) (h : q ∈ pieceColours (e, 1, u) P) :
    q.length = e.ends false := by
  cases e with
  | id => exact absurd rfl he
  | max =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 hP
    simp [pieceColours] at h
    rcases h with rfl | rfl <;> rfl
  | min =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, P = [a, b] := List.length_eq_two.1 hP
    simp [pieceColours] at h
    split at h <;> simp at h
    simp [h, Elementary.ends]
  | crossPos | crossNeg =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, P = [a, b] := List.length_eq_two.1 hP
    simp [pieceColours] at h
    subst h
    rfl

private theorem exists_split (c : List Bool) {k n : ℕ} (h : k + n ≤ c.length) :
    ∃ A P B, c = A ++ (P ++ B) ∧ A.length = k ∧ P.length = n :=
  ⟨c.take k, (c.drop k).take n, (c.drop k).drop n,
    by rw [List.take_append_drop, List.take_append_drop],
    by simp; omega, by simp; omega⟩

/-- Colours below a piece moved to the right, and their number. -/
theorem pieceColours_shift {x : Piece} {l m c : List Bool} (h : x.nextLine l = some m)
    (hc : c.length = l.length) (A B : List Bool) :
    pieceColours (x.1, A.length + x.2.1, x.2.2) (A ++ (c ++ B)) =
        (pieceColours x c).map (fun q => A ++ (q ++ B)) ∧
      ∀ q ∈ pieceColours x c, q.length = m.length := by
  obtain ⟨e, i, u⟩ := x
  obtain ⟨he, hi, hil, hm⟩ := Piece.bounds_of_nextLine h
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp only at hi; omega⟩
  simp only [Nat.add_sub_cancel] at hil
  obtain ⟨C, P, D, rfl, hC, hP⟩ := exists_split c (k := j) (n := e.ends true) (by omega)
  subst hC
  have h1 : A ++ ((C ++ (P ++ D)) ++ B) = (A ++ C) ++ (P ++ (D ++ B)) := by simp
  have h2 : A.length + (C.length + 1) = (A ++ C).length + 1 := by simp; omega
  refine ⟨?_, fun q hq => ?_⟩
  · rw [h1]
    simp only [h2, pieceColours_split he u _ P _ hP, Multiset.map_map]
    simp [List.append_assoc]
  · rw [pieceColours_split he u C P D hP] at hq
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
    have h3 := length_of_mem_pieceColours_base he hP hq'
    simp only [List.length_append] at hc h3 hm ⊢
    omega

/-- Colours below a word moved to the right. -/
theorem colourEnds_shift {w : List Piece} {l m c : List Bool} (h : lineAfter w l = some m)
    (hc : c.length = l.length) (A B : List Bool) :
    colourEnds (w.map fun x => (x.1, A.length + x.2.1, x.2.2)) (A ++ (c ++ B)) =
        (colourEnds w c).map (fun q => A ++ (q ++ B)) ∧
      ∀ q ∈ colourEnds w c, q.length = m.length := by
  induction w generalizing l c with
  | nil =>
    obtain rfl : l = m := by simpa using h
    simp [colourEnds, hc]
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hw⟩ := h
    obtain ⟨h1, h2⟩ := pieceColours_shift hn hc A B
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [List.map_cons, colourEnds, h1, Multiset.bind_map, Multiset.map_bind]
      exact Multiset.bind_congr fun q hq => (ih hw (h2 q hq)).1
    · obtain ⟨p, hp, hq⟩ := Multiset.mem_bind.1 hq
      exact (ih hw (h2 p hp)).2 q hq

private theorem colourEnds_window {x y : List Piece} {n : ℕ} (lx mx ly my : List Bool)
    (hx : lineAfter x lx = some mx) (hy : lineAfter y ly = some my) (hlx : lx.length = n)
    (hly : ly.length = n) (hbase : ∀ P : List Bool, P.length = n → colourEnds x P = colourEnds y P)
    {k : ℕ} {c : List Bool} (hk : k + n ≤ c.length) :
    colourEnds (x.map fun z => (z.1, k + z.2.1, z.2.2)) c =
      colourEnds (y.map fun z => (z.1, k + z.2.1, z.2.2)) c := by
  obtain ⟨A, P, B, rfl, rfl, hP⟩ := exists_split c hk
  rw [(colourEnds_shift hx (hP.trans hlx.symm) A B).1,
    (colourEnds_shift hy (hP.trans hly.symm) A B).1, hbase P hP]

private theorem bounds_of_pair {x x' : Piece} {l m : List Bool}
    (h : lineAfter [x, x'] l = some m) :
    (x.1 ≠ .id ∧ 1 ≤ x.2.1 ∧ x.2.1 - 1 + x.1.ends true ≤ l.length) ∧
      x'.2.1 - 1 + x'.1.ends true + x.1.ends true ≤ l.length + x.1.ends false := by
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, hw⟩ := h
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hw
  obtain ⟨n', hn', -⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := Piece.bounds_of_nextLine hn
  obtain ⟨-, -, h5, -⟩ := Piece.bounds_of_nextLine hn'
  exact ⟨⟨h1, h2, h3⟩, by omega⟩

private theorem colourEnds_commute (e e' : Elementary) (u u' : Bool) (he : e ≠ .id)
    (he' : e' ≠ .id) (A P M Q B : List Bool) (hP : P.length = e.ends true)
    (hQ : Q.length = e'.ends true) :
    colourEnds [(e, A.length + 1, u), (e', A.length + e.ends false + M.length + 1, u')]
        (A ++ (P ++ (M ++ (Q ++ B)))) =
      colourEnds [(e', A.length + e.ends true + M.length + 1, u'), (e, A.length + 1, u)]
        (A ++ (P ++ (M ++ (Q ++ B)))) := by
  have hl : (A ++ (P ++ (M ++ (Q ++ B)))) = (A ++ (P ++ M)) ++ (Q ++ B) := by simp
  have h1 : ∀ s : Multiset (List Bool), (s.bind fun x => {x}) = s := fun s =>
    (Multiset.bind_singleton s id).trans (Multiset.map_id s)
  simp only [colourEnds, h1, pieceColours_split he u A P _ hP, Multiset.bind_map]
  rw [hl, show A.length + e.ends true + M.length + 1 = (A ++ (P ++ M)).length + 1 by simp; omega,
    pieceColours_split he' u' (A ++ (P ++ M)) Q B hQ, Multiset.bind_map]
  calc ((pieceColours (e, 1, u) P).bind fun q =>
        pieceColours (e', A.length + e.ends false + M.length + 1, u')
          (A ++ (q ++ (M ++ (Q ++ B))))) =
      (pieceColours (e, 1, u) P).bind fun q =>
        (pieceColours (e', 1, u') Q).map fun q' => A ++ (q ++ (M ++ (q' ++ B))) := by
        refine Multiset.bind_congr fun q hq => ?_
        rw [show A ++ (q ++ (M ++ (Q ++ B))) = (A ++ (q ++ M)) ++ (Q ++ B) by simp,
          show A.length + e.ends false + M.length + 1 = (A ++ (q ++ M)).length + 1 by
            simp [length_of_mem_pieceColours_base he hP hq]; omega,
          pieceColours_split he' u' _ Q B hQ]
        simp
    _ = (pieceColours (e', 1, u') Q).bind fun q' =>
        (pieceColours (e, 1, u) P).map fun q => A ++ (q ++ (M ++ (q' ++ B))) :=
        Multiset.bind_map_comm ..
    _ = _ := by
        refine Multiset.bind_congr fun q' _ => ?_
        rw [show A ++ (P ++ M) ++ (q' ++ B) = A ++ (P ++ (M ++ (q' ++ B))) by simp,
          pieceColours_split he u A P _ hP]

/-- A move keeps the colours below, with their numbers. -/
theorem colourEnds_eq_of_pieceMove {x y : List Piece} (h : PieceMove x y) {l m c : List Bool}
    (hx : lineAfter x l = some m) (hc : c.length = l.length) :
    colourEnds x c = colourEnds y c := by
  cases h with
  | commute e e' i d u u' hd he he' =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    simp only at hi hil hd'
    obtain ⟨A, P, C, rfl, hA, hP⟩ := exists_split c (k := i - 1) (n := e.ends true) (by omega)
    simp only [List.length_append] at hc
    obtain ⟨M, Q, B, rfl, hM, hQ⟩ := exists_split C (k := d - (i + e.ends false))
      (n := e'.ends true) (by omega)
    have h := colourEnds_commute e e' u u' he he' A P M Q B hP hQ
    rwa [show A.length + 1 = i by omega,
      show A.length + e.ends false + M.length + 1 = d by omega,
      show A.length + e.ends true + M.length + 1 = d + e.ends true - e.ends false by omega] at h
  | zig i u =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    simp only [Elementary.ends] at hi hil hd'
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by
      have := hx
      cases i with
      | zero =>
        rw [lineAfter_cons, Option.bind_eq_some_iff] at this
        obtain ⟨n, -, hn⟩ := this
        rw [lineAfter_cons, Option.bind_eq_some_iff] at hn
        obtain ⟨n', hn', -⟩ := hn
        exact absurd (Piece.bounds_of_nextLine hn').2.1 (by simp)
      | succ i => simp⟩
    exact colourEnds_window (x := [(.max, 2, u), (.min, 1, false)]) (y := []) [!u] [!u] [u] [u]
      (by cases u <;> rfl) rfl rfl rfl
      (fun P hP => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hP; cases a <;> cases u <;> decide)
      (k := k) (n := 1) (c := c) (by omega)
  | zag i u =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    simp only [Elementary.ends] at hi hil hd'
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact colourEnds_window (x := [(.max, 1, u), (.min, 2, false)]) (y := []) [u] [u] [u] [u]
      (by cases u <;> rfl) rfl rfl rfl
      (fun P hP => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hP; cases a <;> cases u <;> decide)
      (k := k) (n := 1) (c := c) (by omega)
  | tridentMax p i u =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by
      cases i with
      | zero =>
        rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
        obtain ⟨n, -, hn⟩ := hx
        rw [lineAfter_cons, Option.bind_eq_some_iff] at hn
        obtain ⟨n', hn', -⟩ := hn
        exact absurd (Piece.bounds_of_nextLine hn').2.1 (by simp [Piece.crossing])
      | succ i => simp⟩
    cases p <;> simp only [Piece.crossing, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, Elementary.ends] at hi hil hd' ⊢
    · exact colourEnds_window (x := [(.max, 2, u), (.crossNeg, 1, false)])
        (y := [(.max, 1, u), (.crossPos, 2, false)]) [u] _ [u] _ rfl rfl rfl rfl
        (fun P hP => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hP; cases a <;> cases u <;> decide)
        (k := k) (n := 1) (c := c) (by omega)
    · exact colourEnds_window (x := [(.max, 2, u), (.crossPos, 1, false)])
        (y := [(.max, 1, u), (.crossNeg, 2, false)]) [u] _ [u] _ rfl rfl rfl rfl
        (fun P hP => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hP; cases a <;> cases u <;> decide)
        (k := k) (n := 1) (c := c) (by omega)
  | tridentMin p i =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    cases p <;> simp only [Piece.crossing, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, Elementary.ends] at hi hil hd' ⊢
    all_goals obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    · exact colourEnds_window (x := [(.crossNeg, 1, false), (.min, 2, false)])
        (y := [(.crossPos, 2, false), (.min, 1, false)]) [true, true, false] _
        [true, true, false] _ rfl rfl rfl rfl
        (fun P hP => by
          obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hP
          cases a <;> cases b <;> cases d <;> decide)
        (k := k) (n := 3) (c := c) (by omega)
    · exact colourEnds_window (x := [(.crossPos, 1, false), (.min, 2, false)])
        (y := [(.crossNeg, 2, false), (.min, 1, false)]) [true, true, false] _
        [true, true, false] _ rfl rfl rfl rfl
        (fun P hP => by
          obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hP
          cases a <;> cases b <;> cases d <;> decide)
        (k := k) (n := 3) (c := c) (by omega)
  | curl p i u =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    cases p <;> simp only [Piece.crossing, if_true, if_false, Bool.false_eq_true,
      Elementary.ends] at hi hil hd' ⊢
    all_goals obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    · exact colourEnds_window (x := [(.max, 1, u), (.crossNeg, 1, false)])
        (y := [(.max, 1, !u)]) [] _ [] _ rfl rfl rfl rfl
        (fun P hP => by obtain rfl := List.length_eq_zero_iff.1 hP; rfl)
        (k := k) (n := 0) (c := c) (by omega)
    · exact colourEnds_window (x := [(.max, 1, u), (.crossPos, 1, false)])
        (y := [(.max, 1, !u)]) [] _ [] _ rfl rfl rfl rfl
        (fun P hP => by obtain rfl := List.length_eq_zero_iff.1 hP; rfl)
        (k := k) (n := 0) (c := c) (by omega)
  | cancel p i =>
    obtain ⟨⟨-, hi, hil⟩, hd'⟩ := bounds_of_pair hx
    cases p <;> simp only [Piece.crossing, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, Elementary.ends] at hi hil hd' ⊢
    all_goals obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    · exact colourEnds_window (x := [(.crossNeg, 1, false), (.crossPos, 1, false)]) (y := [])
        [true, true] _ [true, true] _ rfl rfl rfl rfl
        (fun P hP => by
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hP
          cases a <;> cases b <;> decide)
        (k := k) (n := 2) (c := c) (by omega)
    · exact colourEnds_window (x := [(.crossPos, 1, false), (.crossNeg, 1, false)]) (y := [])
        [true, true] _ [true, true] _ rfl rfl rfl rfl
        (fun P hP => by
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hP
          cases a <;> cases b <;> decide)
        (k := k) (n := 2) (c := c) (by omega)
  | braid i =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n, hn, hx⟩ := hx
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n', hn', -⟩ := hx
    obtain ⟨-, hi, -, h1⟩ := Piece.bounds_of_nextLine hn
    obtain ⟨-, -, h2, -⟩ := Piece.bounds_of_nextLine hn'
    simp only [Piece.crossing, if_true, Elementary.ends] at hi h1 h2 ⊢
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact colourEnds_window
      (x := [(.crossPos, 1, false), (.crossPos, 2, false), (.crossPos, 1, false)])
      (y := [(.crossPos, 2, false), (.crossPos, 1, false), (.crossPos, 2, false)])
      [true, true, true] _ [true, true, true] _ rfl rfl rfl rfl
      (fun P hP => by
        obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hP
        cases a <;> cases b <;> cases d <;> decide)
      (k := k) (n := 3) (c := c) (by omega)

/-- **Moves keep the colourings.** -/
theorem colourEnds_eq_of_windowEquiv {l m : List Bool} {w w' : List Piece}
    (h : WindowEquiv l m w w') {c : List Bool} (hc : c.length = l.length) :
    colourEnds w c = colourEnds w' c := by
  induction h with
  | rel v v' hv =>
    obtain ⟨h1, -, p, x, y, q, hxy, rfl, rfl⟩ := hv
    rw [List.append_assoc, lineAfter_append, Option.bind_eq_some_iff] at h1
    obtain ⟨n, hp, h1⟩ := h1
    rw [lineAfter_append, Option.bind_eq_some_iff] at h1
    obtain ⟨n', hx, -⟩ := h1
    simp only [List.append_assoc, colourEnds_append]
    refine Multiset.bind_congr fun d hd => ?_
    rw [colourEnds_eq_of_pieceMove hxy hx ((colourEnds_shift hp hc [] []).2 d hd)]
  | refl v => rfl
  | symm v v' _ ih => exact ih.symm
  | trans v v' v'' _ _ ih ih' => exact ih.trans ih'

end BorderedKnot
