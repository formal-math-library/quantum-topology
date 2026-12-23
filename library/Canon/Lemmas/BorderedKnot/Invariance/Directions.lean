/-
The directions on the lines of a word of pieces, as functions of the position.
-/
import Canon.Lemmas.BorderedKnot.Euler.Rows
import Canon.Lemmas.BorderedKnot.Invariance.Colourings
import Canon.Lemmas.BorderedKnot.Invariance.Lines

/-!
# Directions below pieces

The line below a piece that fits is read off from the line above it position by position, in the
same terms as colourings.  So the two sides of a local move lead to the same line, and the upward
points below a piece are those of the bimodule of its row.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.lineDirections`, `BorderedKnot.Piece.directionStep`.

## Main results

* `BorderedKnot.Piece.nextLine_spec`: the line below a piece that fits.
* `BorderedKnot.PieceMove.line_eq`: local moves keep the line below.
* `BorderedKnot.image_swap_of_nextLine`, `BorderedKnot.maximumPoints_of_nextLine`,
  `BorderedKnot.minimumPoints_of_nextLine`: the upward points below a piece.
-/

namespace BorderedKnot

open Diagram Finset

/-- The direction at a position of a line, upwards being `true`. -/
def lineDirections (l : List Bool) (t : ℕ) : Bool :=
  (false :: l).getD t false

/-- The directions below a piece from those above it. -/
def Piece.directionStep : Piece → (ℕ → Bool) → ℕ → Bool
  | (.max, c, u), δ => fillEnds c u (!u) δ
  | (.min, c, _), δ => δ ∘ shiftUp c
  | (.crossPos, c, _), δ | (.crossNeg, c, _), δ => δ ∘ Equiv.swap c (c + 1)
  | (.id, _, _), δ => δ

/-- The upward points are those with an upward direction. -/
theorem mem_upwardPoints_lineDirections {l : List Bool} {t : ℕ} :
    t ∈ upwardPoints l ↔ lineDirections l t = true := by
  rw [mem_upwardPoints, lineDirections]
  rcases t with _ | t <;> simp

/-- A line is determined by its length and its directions. -/
theorem eq_of_lineDirections_eq {l m : List Bool} (h : l.length = m.length)
    (h' : lineDirections l = lineDirections m) : l = m := by
  refine List.ext_getElem h fun i h₁ h₂ => ?_
  simpa [lineDirections, h₁, h₂] using congrFun h' (i + 1)

private theorem nextLine_min_aux {l m : List Bool} {c : ℕ}
    (h : (match l.drop (c - 1) with
      | a :: b :: rest => if 1 ≤ c ∧ b = !a then some (l.take (c - 1) ++ rest) else none
      | _ => none) = some m) :
    ∃ a b rest, l.drop (c - 1) = a :: b :: rest ∧ (1 ≤ c ∧ b = !a) ∧
      m = l.take (c - 1) ++ rest := by
  split at h
  · rename_i a b rest hr
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨a, b, rest, hr, hc, (Option.some.inj h).symm⟩
  · simp at h

private theorem nextLine_crossing_aux {l m : List Bool} {c : ℕ}
    (h : (match l.drop (c - 1) with
      | a :: b :: rest => if 1 ≤ c then some (l.take (c - 1) ++ b :: a :: rest) else none
      | _ => none) = some m) :
    ∃ a b rest, l.drop (c - 1) = a :: b :: rest ∧ 1 ≤ c ∧
      m = l.take (c - 1) ++ b :: a :: rest := by
  split at h
  · rename_i a b rest hr
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨a, b, rest, hr, hc, (Option.some.inj h).symm⟩
  · simp at h

private theorem exists_prefix_of_drop {l r : List Bool} {a : Bool} {n : ℕ}
    (hr : l.drop n = a :: r) : ∃ pre, l = pre ++ a :: r ∧ pre.length = n := by
  refine ⟨l.take n, by rw [← hr, List.take_append_drop], List.length_take_of_le ?_⟩
  by_contra hlt
  simp [List.drop_eq_nil_of_le (by omega : l.length ≤ n)] at hr

/-- The directions left of a cut. -/
theorem lineDirections_append_left {pre q : List Bool} {t : ℕ} (ht : t ≤ pre.length) :
    lineDirections (pre ++ q) t = lineDirections pre t := by
  rcases t with _ | t
  · rfl
  · simp [lineDirections, List.getElem?_append_left (show t < pre.length by omega)]

/-- The directions right of a cut. -/
theorem lineDirections_append_right (pre q : List Bool) (i : ℕ) :
    lineDirections (pre ++ q) (pre.length + 1 + i) = q.getD i false := by
  simp [lineDirections, show pre.length + 1 + i = pre.length + i + 1 by omega,
    List.getElem?_append_right]

/-- The line below a piece that fits. -/
theorem Piece.nextLine_spec {x : Piece} {l m : List Bool} (h : x.nextLine l = some m) :
    x.1 ≠ .id ∧ 1 ≤ x.2.1 ∧ x.2.1 + x.1.ends true ≤ l.length + 1 ∧
      m.length + x.1.ends true = l.length + x.1.ends false ∧
      lineDirections m = x.directionStep (lineDirections l) ∧
      (x.1 = .min → lineDirections l (x.2.1 + 1) = !lineDirections l x.2.1) := by
  obtain ⟨e, c, u⟩ := x
  cases e with
  | id => simp [Piece.nextLine] at h
  | max =>
    simp only [Piece.nextLine, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hc, hcl⟩, rfl⟩ := h
    obtain ⟨pre, post, rfl, hpre⟩ : ∃ pre post, l = pre ++ post ∧ pre.length = c - 1 :=
      ⟨l.take (c - 1), l.drop (c - 1), (List.take_append_drop _ _).symm,
        List.length_take_of_le (by omega)⟩
    rw [List.take_left' hpre, List.drop_left' hpre]
    obtain rfl : c = pre.length + 1 := by omega
    refine ⟨by simp, hc, by simp [Elementary.ends], by simp [Elementary.ends]; omega,
      funext fun t => ?_, by simp⟩
    simp only [Piece.directionStep, fillEnds]
    rcases Nat.lt_or_ge t (pre.length + 1) with ht | ht
    · rw [if_neg (by omega), if_neg (by omega), dropEnds, if_pos ht,
        lineDirections_append_left (by omega), lineDirections_append_left (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, t = pre.length + 1 + i := ⟨t - (pre.length + 1), by omega⟩
      rw [lineDirections_append_right]
      rcases i with _ | _ | i
      · simp
      · simp
      · rw [if_neg (by omega), if_neg (by omega), dropEnds, if_neg (by omega),
          show pre.length + 1 + (i + 2) - 2 = pre.length + 1 + i by omega,
          lineDirections_append_right]
        simp
  | min =>
    simp only [Piece.nextLine] at h
    obtain ⟨a, b, rest, hr, ⟨hc, hb⟩, rfl⟩ := nextLine_min_aux h
    obtain ⟨pre, rfl, hpre⟩ := exists_prefix_of_drop hr
    obtain rfl : c = pre.length + 1 := by omega
    rw [List.take_left' (by omega)]
    refine ⟨by simp, hc, by simp [Elementary.ends], by simp [Elementary.ends]; omega,
      funext fun t => ?_, fun _ => ?_⟩
    · simp only [Piece.directionStep, Function.comp_apply, shiftUp]
      rcases Nat.lt_or_ge t (pre.length + 1) with ht | ht
      · rw [if_pos ht, lineDirections_append_left (by omega),
          lineDirections_append_left (by omega)]
      · obtain ⟨i, rfl⟩ : ∃ i, t = pre.length + 1 + i := ⟨t - (pre.length + 1), by omega⟩
        rw [if_neg (by omega), show pre.length + 1 + i + 2 = pre.length + 1 + (i + 2) by omega,
          lineDirections_append_right, lineDirections_append_right]
        simp
    · show lineDirections _ (pre.length + 1 + 1) = !lineDirections _ (pre.length + 1 + 0)
      rw [lineDirections_append_right, lineDirections_append_right]
      simpa using hb
  | crossPos | crossNeg =>
    simp only [Piece.nextLine] at h
    obtain ⟨a, b, rest, hr, hc, rfl⟩ := nextLine_crossing_aux h
    obtain ⟨pre, rfl, hpre⟩ := exists_prefix_of_drop hr
    obtain rfl : c = pre.length + 1 := by omega
    rw [List.take_left' (by omega)]
    refine ⟨by simp, hc, by simp [Elementary.ends], by simp [Elementary.ends],
      funext fun t => ?_, by simp⟩
    simp only [Piece.directionStep, Function.comp_apply]
    rcases Nat.lt_or_ge t (pre.length + 1) with ht | ht
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        lineDirections_append_left (by omega), lineDirections_append_left (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, t = pre.length + 1 + i := ⟨t - (pre.length + 1), by omega⟩
      rcases i with _ | _ | i
      · rw [show pre.length + 1 + 0 = pre.length + 1 from rfl, Equiv.swap_apply_left,
          lineDirections_append_right]
        exact (lineDirections_append_right pre _ 0).trans rfl
      · rw [show pre.length + 1 + (0 + 1) = pre.length + 1 + 1 from rfl, Equiv.swap_apply_right,
          lineDirections_append_right]
        exact (lineDirections_append_right pre (a :: b :: rest) 0).symm
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), lineDirections_append_right,
          lineDirections_append_right]
        simp

/-- The directions below a word that fits. -/
theorem lineAfter_spec : ∀ {w : List Piece} {l m : List Bool}, lineAfter w l = some m →
    lineDirections m = w.foldl (fun δ x => x.directionStep δ) (lineDirections l) ∧
      m.length + (w.map fun x => x.1.ends true).sum =
        l.length + (w.map fun x => x.1.ends false).sum
  | [], l, m, h => by obtain rfl : l = m := Option.some.inj h; simp
  | x :: w, l, m, h => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨-, -, -, h₁, h₂, -⟩ := Piece.nextLine_spec hn
    obtain ⟨h₃, h₄⟩ := lineAfter_spec h
    refine ⟨by rw [h₃, h₂, List.foldl_cons], ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

open Positions in
/-- The two sides of a local move that fit lead to the same line. -/
theorem PieceMove.line_eq {x y : List Piece} (h : PieceMove x y) {l m m' : List Bool}
    (hx : lineAfter x l = some m) (hy : lineAfter y l = some m') : m = m' := by
  obtain ⟨hx₁, hx₂⟩ := lineAfter_spec hx
  obtain ⟨hy₁, hy₂⟩ := lineAfter_spec hy
  refine eq_of_lineDirections_eq ?_ ?_
  · cases h <;> simp [Elementary.ends, Piece.crossing] at hx₂ hy₂ <;>
      (try (rename_i p _; cases p <;> simp at hx₂ hy₂)) <;>
      (try (rename_i p _ _; cases p <;> simp at hx₂ hy₂)) <;> omega
  rw [hx₁, hy₁]
  cases h with
  | commute e e' c d u u' hd he he' =>
    simp only [List.foldl_cons, List.foldl_nil]
    generalize lineDirections l = δ
    cases e <;> cases e' <;> simp [Elementary.ends] at he he' hd ⊢ <;>
      simp only [Piece.directionStep]
    case max.max =>
      rw [fillEnds_fillEnds δ _ _ _ _ (show c ≤ d - 2 by omega), Nat.sub_add_cancel (by omega)]
    case max.min =>
      rw [shiftUp_fillEnds δ _ _ (show c ≤ d - 2 by omega), Nat.sub_add_cancel (by omega)]
    case max.crossPos | max.crossNeg =>
      rw [swap_fillEnds δ _ _ (show c ≤ d - 2 by omega), Nat.sub_add_cancel (by omega)]
    case min.max =>
      rw [fillEnds_shiftUp δ _ _ (show c + 2 ≤ d + 2 by omega), Nat.add_sub_cancel]
    case min.min =>
      rw [shiftUp_shiftUp δ (show c + 2 ≤ d + 2 by omega), Nat.add_sub_cancel]
    case min.crossPos | min.crossNeg =>
      rw [swap_shiftUp δ (show c + 2 ≤ d + 2 by omega), Nat.add_sub_cancel]
    case crossPos.max | crossNeg.max => rw [fillEnds_swap δ _ _ hd]
    case crossPos.min | crossNeg.min => rw [shiftUp_swap δ hd]
    all_goals rw [swap_swap δ hd]
  | zig c u =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n, hn, hx⟩ := hx
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n', hn', -⟩ := hx
    have hm := (Piece.nextLine_spec hn').2.2.2.2.2 rfl
    rw [(Piece.nextLine_spec hn).2.2.2.2.1] at hm
    generalize lineDirections l = δ at hm ⊢
    simp [Piece.directionStep, fillEnds, dropEnds, show c ≠ c + 1 + 1 by omega] at hm
    funext t
    simp only [List.foldl_cons, List.foldl_nil, Piece.directionStep, Function.comp_apply,
      shiftUp, fillEnds, dropEnds]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega) | (subst_vars; simp_all)
  | zag c u =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n, hn, hx⟩ := hx
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨n', hn', -⟩ := hx
    have hm := (Piece.nextLine_spec hn').2.2.2.2.2 rfl
    rw [(Piece.nextLine_spec hn).2.2.2.2.1] at hm
    generalize lineDirections l = δ at hm ⊢
    simp [Piece.directionStep, fillEnds, dropEnds, show c + 1 + 1 ≠ c by omega,
      show ¬ c + 1 + 1 < c by omega] at hm
    funext t
    simp only [List.foldl_cons, List.foldl_nil, Piece.directionStep, Function.comp_apply,
      shiftUp, fillEnds, dropEnds]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega) | (subst_vars; simp_all)
  | tridentMax p c u =>
    generalize lineDirections l = δ
    funext t
    cases p <;> simp only [List.foldl_cons, List.foldl_nil, Piece.crossing, Piece.directionStep,
      Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, Function.comp_apply,
      Equiv.swap_apply_def, fillEnds, dropEnds] <;>
      split_ifs <;> first | rfl | omega
  | tridentMin p c =>
    generalize lineDirections l = δ
    funext t
    cases p <;> simp only [List.foldl_cons, List.foldl_nil, Piece.crossing, Piece.directionStep,
      Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, Function.comp_apply,
      Equiv.swap_apply_def, shiftUp] <;>
      split_ifs <;> first | rfl | omega
  | curl p c u =>
    generalize lineDirections l = δ
    funext t
    cases p <;> simp only [List.foldl_cons, List.foldl_nil, Piece.crossing, Piece.directionStep,
      if_true, Bool.false_eq_true, if_false, Function.comp_apply,
      Equiv.swap_apply_def, fillEnds, dropEnds] <;>
      split_ifs <;> first | rfl | omega | exact congrArg _ (by omega) | simp
  | cancel p c =>
    generalize lineDirections l = δ
    cases p <;> simp [Piece.crossing, Piece.directionStep, Function.comp_def]
  | braid c =>
    generalize lineDirections l = δ
    simp only [List.foldl_cons, List.foldl_nil, Piece.crossing, Piece.directionStep, if_true]
    funext t
    simp only [Function.comp_apply]
    obtain rfl | rfl | rfl | ⟨h₁, h₂, h₃⟩ :
        t = c ∨ t = c + 1 ∨ t = c + 1 + 1 ∨ t ≠ c ∧ t ≠ c + 1 ∧ t ≠ c + 1 + 1 := by omega
    · have h₁ : Equiv.swap t (t + 1) (t + 1 + 1) = t + 1 + 1 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have h₂ : Equiv.swap (t + 1) (t + 1 + 1) t = t :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simp [h₁, h₂]
    all_goals
      have h₄ : Equiv.swap c (c + 1) (c + 1 + 1) = c + 1 + 1 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have h₅ : Equiv.swap (c + 1) (c + 1 + 1) c = c :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simp [Equiv.swap_apply_of_ne_of_ne, *]

/-- The upward points below a crossing. -/
theorem image_swap_of_nextLine {e : Elementary} {c : ℕ} {u : Bool} {l m : List Bool}
    (he : e.isCross = true) (h : Piece.nextLine (e, c, u) l = some m) :
    (upwardPoints l).image (Equiv.swap c (c + 1)) = upwardPoints m := by
  obtain ⟨-, -, -, -, hd, -⟩ := Piece.nextLine_spec h
  ext t
  simp only [mem_upwardPoints_lineDirections, mem_image]
  have hd' : lineDirections m t = lineDirections l (Equiv.swap c (c + 1) t) := by
    cases e <;> first | (simp [Elementary.isCross] at he; done) | exact congrFun hd t
  rw [hd']
  exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, Equiv.swap_apply_self]; exact ha,
    fun h => ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩

/-- The upward points below a maximum. -/
theorem maximumPoints_of_nextLine {c : ℕ} {u : Bool} {l m : List Bool}
    (h : Piece.nextLine (.max, c, u) l = some m) :
    maximumPoints c u (upwardPoints l) = upwardPoints m := by
  obtain ⟨-, -, -, -, hd, -⟩ := Piece.nextLine_spec h
  ext t
  simp only [maximumPoints, mem_insert, mem_image, mem_upwardPoints_lineDirections, hd,
    Piece.directionStep, fillEnds]
  by_cases h₁ : t = c
  · subst h₁
    cases u <;> simp [(shiftUp_ne t _).1]
  by_cases h₂ : t = c + 1
  · subst h₂
    cases u <;> simp [(shiftUp_ne c _).2]
  rw [if_neg h₁, if_neg h₂]
  refine ⟨?_, fun h => Or.inr ⟨_, h, shiftUp_dropEnds h₁ h₂⟩⟩
  rintro (rfl | ⟨a, ha, rfl⟩)
  · split_ifs at h₁ h₂ <;> omega
  · rwa [dropEnds_shiftUp]

/-- The upward points at and below a minimum. -/
theorem minimumPoints_of_nextLine {c : ℕ} {u : Bool} {l m : List Bool}
    (h : Piece.nextLine (.min, c, u) l = some m) :
    minimumPoints c (upwardPoints l) = upwardPoints m ∧
      (c ∈ upwardPoints l ↔ c + 1 ∉ upwardPoints l) := by
  obtain ⟨-, -, -, -, hd, hm⟩ := Piece.nextLine_spec h
  refine ⟨?_, ?_⟩
  · ext t
    simp only [minimumPoints_eq_image, mem_image, mem_erase, mem_upwardPoints_lineDirections, hd,
      Piece.directionStep, Function.comp_apply]
    refine ⟨fun ⟨a, ⟨h₁, h₂, ha⟩, e⟩ => ?_, fun h => ⟨shiftUp c t, ⟨(shiftUp_ne c t).2,
      (shiftUp_ne c t).1, h⟩, dropEnds_shiftUp c t⟩⟩
    rwa [← e, show (if a < c then a else a - 2) = dropEnds c a from rfl,
      shiftUp_dropEnds h₂ h₁]
  · simp only [mem_upwardPoints_lineDirections]
    have := hm rfl
    simp only at this
    rw [this]
    simp

end BorderedKnot
