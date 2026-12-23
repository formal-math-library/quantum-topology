/-
Every move follows from the basic moves.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Commutations

/-!
# The moves with minima

The cancellation with a maximum to its right holds at every place by induction from the first one.
The curl, the cancellation with a maximum to its left and the trident move follow from it and from
minima and pieces that change their heights, so every move of pieces between two lines is a chain
of basic moves.

## Main results

* `BorderedKnot.trident_cup`, `BorderedKnot.curl_cup`, `BorderedKnot.zig_cup`,
  `BorderedKnot.zag_cup`: the moves on a window.
* `BorderedKnot.PieceMove.basicEquiv`: every move is a chain of basic moves.
-/

namespace BorderedKnot

open Diagram

/-! ### Moves on windows -/

/-- A maximum and a minimum to its left cancel. -/
theorem zig_cup : ∀ (k : ℕ) (u : Bool),
    HoldsAt k [!u] [!u] [Piece.cap 2 u, Piece.cup 1] []
  | 0, u => HoldsAt.of_first (.zigFirst u) (by cases u <;> rfl) rfl
  | k + 1, u => HoldsAt.succ fun e => by
    show HoldsAt k [e, !u] [e, !u] [Piece.cap 3 u, Piece.cup 2] []
    refine .trans (((HoldsAt.step (k := k) (!u) e).symm.widen [] [!u]).context
      [Piece.cap 3 u] [] (by cases e <;> cases u <;> rfl) rfl) ?_
    refine .trans (.symm (HoldsAt.other_in [] [Piece.crossing true 2, Piece.cup 1]
      (PieceMove.commute .crossPos .max 1 3 false u (by decide) (by decide) (by decide))
      (by simp) (by cases e <;> cases u <;> rfl) (by cases e <;> cases u <;> rfl))) ?_
    refine .trans (HoldsAt.other_in [Piece.crossing true 1] [Piece.cup 1]
      (PieceMove.tridentMax true 2 u) (by simp [Piece.crossing])
      (by cases e <;> cases u <;> rfl) (by cases e <;> cases u <;> rfl)) ?_
    refine .trans ((crossing_past_cup false k (!u) e (!u) []).context
      [Piece.crossing true 1, Piece.cap 2 u] [] (by cases e <;> cases u <;> rfl) rfl) ?_
    refine .trans (((zig_cup k u).widen [] [e]).context [Piece.crossing true 1]
      [Piece.crossing false 1] (by cases e <;> cases u <;> rfl) (m₀ := [e, !u])
      (by cases e <;> cases u <;> rfl)) ?_
    exact HoldsAt.other_in [] [] (PieceMove.cancel true 1) (by simp [Piece.crossing])
      (by cases e <;> cases u <;> rfl) (by cases e <;> cases u <;> rfl)

/-- A positive curl at a minimum with a maximum to its left cancels. -/
theorem zag_curl_cup (k : ℕ) (u : Bool) :
    HoldsAt k [u] [u] [Piece.cap 1 u, Piece.crossing true 2, Piece.cup 2] [] := by
  refine .trans ((HoldsAt.step (k := k) u u).symm.context [Piece.cap 1 u, Piece.crossing true 2] []
    (by cases u <;> rfl) rfl) ?_
  refine .trans (.symm (HoldsAt.other_in [Piece.cap 1 u] [Piece.cup 1] (PieceMove.braid 1)
    (by simp [Piece.crossing]) (by cases u <;> rfl) (by cases u <;> rfl))) ?_
  refine .trans (HoldsAt.other_in [] [Piece.crossing true 2, Piece.crossing true 1, Piece.cup 1]
    (PieceMove.curl true 1 u) (by simp [Piece.crossing])
    (by cases u <;> rfl) (by cases u <;> rfl)) ?_
  refine .trans (.symm (HoldsAt.other_in [] [Piece.crossing true 1, Piece.cup 1]
    (PieceMove.tridentMax false 1 (!u)) (by simp [Piece.crossing])
    (by cases u <;> rfl) (by cases u <;> rfl))) ?_
  refine .trans (HoldsAt.other_in [Piece.cap 2 (!u)] [Piece.cup 1] (PieceMove.cancel false 1)
    (by simp [Piece.crossing]) (by cases u <;> rfl) (by cases u <;> rfl)) ?_
  cases u
  · exact zig_cup k true
  · exact zig_cup k false

/-- A minimum is itself with a positive curl: both cancel a maximum, the one to its right and the
other to its left, and two minima may change their heights. -/
theorem curl_cup_pos (k : ℕ) (a : Bool) :
    HoldsAt k [a, !a] [] [Piece.cup 1] [Piece.crossing true 1, Piece.cup 1] := by
  have hzag : HoldsAt k [a, !a] [a, !a]
      [Piece.cap 2 (!a), Piece.crossing true 3, Piece.cup 3] [] :=
    (zag_curl_cup (k + 1) (!a)).widen [a] []
  have hminima : HoldsAt k [a, !a, !a, a] [] [Piece.cup 1, Piece.cup 1]
      [Piece.cup 3, Piece.cup 1] := by
    have := cup_past_adjacent k a (!a)
    cases a <;> exact this
  have hzig : HoldsAt k [a, !a] [a, !a] [Piece.cap 2 (!a), Piece.cup 1] [] := by
    have := (zig_cup k (!a)).widen [] [!a]
    cases a <;> exact this
  have hpast : HoldsAt k [a, !a, a, !a] [!a, a] [Piece.crossing true 3, Piece.cup 1]
      [Piece.cup 1, Piece.crossing true 1] := crossing_past_cup true k a (!a) a []
  refine .trans (hzag.symm.context [] [Piece.cup 1] rfl (by cases a <;> rfl)) ?_
  refine .trans (hminima.symm.context [Piece.cap 2 (!a), Piece.crossing true 3] []
    (by cases a <;> rfl) rfl) ?_
  refine .trans (hpast.context [Piece.cap 2 (!a)] [Piece.cup 1] (by cases a <;> rfl)
    (by cases a <;> rfl)) ?_
  exact hzig.context [] [Piece.crossing true 1, Piece.cup 1] rfl (by cases a <;> rfl)

/-- A negative curl at a minimum is taken away. -/
theorem curl_cup (k : ℕ) (a : Bool) :
    HoldsAt k [a, !a] [] [Piece.crossing false 1, Piece.cup 1] [Piece.cup 1] := by
  have hpos : HoldsAt k [!a, a] [] [Piece.cup 1] [Piece.crossing true 1, Piece.cup 1] := by
    have := curl_cup_pos k (!a)
    cases a <;> exact this
  refine .trans (hpos.context [Piece.crossing false 1] [] (by cases a <;> rfl) rfl) ?_
  exact HoldsAt.other_in [] [Piece.cup 1] (PieceMove.cancel false 1) (by simp [Piece.crossing])
    (by cases a <;> rfl) (by cases a <;> rfl)

/-- A maximum and a minimum to its right cancel. -/
theorem zag_cup (k : ℕ) (u : Bool) :
    HoldsAt k [u] [u] [Piece.cap 1 u, Piece.cup 2] [] := by
  refine .trans ((HoldsAt.step (k := k) (!u) u).symm.context [Piece.cap 1 u] []
    (by cases u <;> rfl) rfl) ?_
  refine .trans (HoldsAt.other_in [] [Piece.crossing true 2, Piece.cup 1]
    (PieceMove.curl true 1 u) (by simp [Piece.crossing])
    (by cases u <;> rfl) (by cases u <;> rfl)) ?_
  refine .trans (.symm (HoldsAt.other_in [] [Piece.cup 1]
    (PieceMove.tridentMax false 1 (!u)) (by simp [Piece.crossing])
    (by cases u <;> rfl) (by cases u <;> rfl))) ?_
  refine .trans (((curl_cup k u).widen [] [u]).context [Piece.cap 2 (!u)] []
    (by cases u <;> rfl) (m₀ := [u]) (by cases u <;> rfl)) ?_
  cases u
  · exact zig_cup k true
  · exact zig_cup k false

/-- A positive crossing above a minimum passes to the other end: after a zigzag beside it the
crossing passes to a maximum. -/
theorem trident_cup_pos (k : ℕ) (a b : Bool) :
    HoldsAt k [a, b, !a] [b] [Piece.crossing true 1, Piece.cup 2]
      [Piece.crossing false 2, Piece.cup 1] := by
  have hzig : HoldsAt k [a, b, !a] [a, b, !a] [Piece.cap 2 (!a), Piece.cup 1] [] := by
    have := (zig_cup k (!a)).widen [] [b, !a]
    cases a <;> exact this
  have hpast : HoldsAt k [a, !a, a, b, !a] [b, a, !a] [Piece.crossing true 3, Piece.cup 1]
      [Piece.cup 1, Piece.crossing true 1] := (crossing_past_cup true k a b a []).widen [] [!a]
  have hminima : HoldsAt k [a, !a, b, a, !a] [b] [Piece.cup 1, Piece.cup 2]
      [Piece.cup 4, Piece.cup 1] := cup_past_cup k a a [b]
  have hcross : HoldsAt k [a, b, !a, a, !a] [a, !a, b] [Piece.crossing false 2, Piece.cup 4]
      [Piece.cup 4, Piece.crossing false 2] :=
    (cup_past_crossing false (k + 1) b (!a) a []).widen [a] []
  have hzag : HoldsAt k [a, b, !a] [a, b, !a] [Piece.cap 3 (!a), Piece.cup 4] [] :=
    (zag_cup (k + 2) (!a)).widen [a, b] []
  refine .trans (hzig.symm.context [] [Piece.crossing true 1, Piece.cup 2] rfl
    (by cases a <;> cases b <;> rfl)) ?_
  refine .trans (hpast.symm.context [Piece.cap 2 (!a)] [Piece.cup 2]
    (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)) ?_
  refine .trans (hminima.context [Piece.cap 2 (!a), Piece.crossing true 3] []
    (by cases a <;> cases b <;> rfl) rfl) ?_
  refine .trans (.symm (HoldsAt.other_in [] [Piece.cup 4, Piece.cup 1]
    (PieceMove.tridentMax false 2 (!a)) (by simp [Piece.crossing])
    (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))) ?_
  refine .trans (hcross.context [Piece.cap 3 (!a)] [Piece.cup 1]
    (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)) ?_
  exact hzag.context [] [Piece.crossing false 2, Piece.cup 1] rfl
    (by cases a <;> cases b <;> rfl)

/-- A crossing above a minimum passes to the other end. -/
theorem trident_cup (p : Bool) (k : ℕ) (a b : Bool) :
    HoldsAt k [a, b, !a] [b] [Piece.crossing p 1, Piece.cup 2]
      [Piece.crossing (!p) 2, Piece.cup 1] := by
  cases p
  swap
  · exact trident_cup_pos k a b
  refine .trans ((HoldsAt.step (k := k) a b).symm.context [Piece.crossing false 1] []
    (by cases a <;> cases b <;> rfl) rfl) ?_
  exact HoldsAt.other_in [] [Piece.crossing true 2, Piece.cup 1] (PieceMove.cancel false 1)
    (by simp [Piece.crossing]) (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)

/-! ### Every move -/

/-- Where a crossing fits. -/
theorem exists_of_nextLine_crossing {p : Bool} {c : ℕ} {l m : List Bool}
    (h : (Piece.crossing p c).nextLine l = some m) :
    ∃ A a b R, c = A.length + 1 ∧ l = A ++ a :: b :: R ∧ m = A ++ b :: a :: R := by
  cases p <;> simp only [Piece.crossing, Piece.nextLine, Bool.false_eq_true, if_false, if_true] at h
  all_goals
    split at h
    · rename_i a b R hr
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      refine ⟨l.take (c - 1), a, b, R, ?_, ?_, h.2.symm⟩
      · have := congrArg List.length hr
        simp only [List.length_drop, List.length_cons] at this
        simp only [List.length_take]; omega
      · rw [← hr, List.take_append_drop]
    · simp at h

/-- Where a minimum fits. -/
theorem exists_of_nextLine_cup {c : ℕ} {u : Bool} {l m : List Bool}
    (h : Piece.nextLine (.min, c, u) l = some m) :
    ∃ A a R, c = A.length + 1 ∧ l = A ++ a :: (!a) :: R ∧ m = A ++ R := by
  simp only [Piece.nextLine] at h
  split at h
  · rename_i a b R hr
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    refine ⟨l.take (c - 1), a, R, ?_, ?_, h.2.symm⟩
    · have := congrArg List.length hr
      simp only [List.length_drop, List.length_cons] at this
      simp only [List.length_take]; omega
    · rw [← h.1.2, ← hr, List.take_append_drop]
  · simp at h

/-- Where a maximum fits. -/
theorem exists_of_nextLine_cap {c : ℕ} {u : Bool} {l m : List Bool}
    (h : (Piece.cap c u).nextLine l = some m) :
    ∃ A R, c = A.length + 1 ∧ l = A ++ R ∧ m = A ++ u :: (!u) :: R := by
  simp only [Piece.nextLine, Option.ite_none_right_eq_some, Option.some.injEq] at h
  refine ⟨l.take (c - 1), l.drop (c - 1), ?_, (List.take_append_drop _ _).symm, h.2.symm⟩
  simp only [List.length_take]; omega

/-- The line below a piece does not depend on the direction recorded with it, unless it is a
maximum. -/
theorem nextLine_turn {e : Elementary} (he : e ≠ .max) (c : ℕ) (u v : Bool) (l : List Bool) :
    Piece.nextLine (e, c, u) l = Piece.nextLine (e, c, v) l := by
  cases e <;> first | exact absurd rfl he | rfl

/-- A window with two parts, at its place in a line. -/
theorem HoldsAt.basicEquiv {k : ℕ} {l m : List Bool} {x y : List Piece}
    (h : HoldsAt k l m x y) {A B L M : List Bool} {x' y' : List Piece} (hA : A.length = k)
    (hL : L = A ++ (l ++ B)) (hM : M = A ++ (m ++ B)) (hx : x' = x.map (Piece.shift k))
    (hy : y' = y.map (Piece.shift k)) : BasicEquiv L M x' y' := by
  subst hL hM hx hy
  exact h A B hA

/-- Directions recorded with two pieces that are no maxima may be changed. -/
theorem basicEquiv_turn {l m : List Bool} {e e' : Elementary} {c d : ℕ} {u u' v v' : Bool}
    (hu : e = .max → u = v) (hu' : e' = .max → u' = v')
    (h : lineAfter [(e, c, u), (e', d, u')] l = some m) :
    BasicEquiv l m [(e, c, u), (e', d, u')] [(e, c, v), (e', d, v')] := by
  have hn : ∀ {e : Elementary} {u v : Bool}, (e = .max → u = v) → ∀ c L,
      Piece.nextLine (e, c, u) L = Piece.nextLine (e, c, v) L := fun {e u v} hu c L => by
    by_cases he : e = .max
    · rw [hu he]
    · exact nextLine_turn he c u v L
  have h' : lineAfter [(e, c, v), (e', d, u')] l = some m := by
    rw [← h, lineAfter_cons, lineAfter_cons, hn hu]
  have h'' : lineAfter [(e, c, v), (e', d, v')] l = some m := by
    rw [← h']; simp only [lineAfter_cons, hn hu']
  refine .trans _ [(e, c, v), (e', d, u')] _ ?_ ?_
  · by_cases he : e = .max
    · rw [hu he]; exact .refl _
    · exact .rel _ _ ⟨h, h', [], _, _, [(e', d, u')], .turn e c u v he, rfl, rfl⟩
  · by_cases he : e' = .max
    · rw [hu' he]; exact .refl _
    · exact .rel _ _ ⟨h', h'', [(e, c, v)], _, _, [], .turn e' d u' v' he, rfl, rfl⟩

/-- A part of a line to the right of another part. -/
theorem exists_middle {A w R A' v R' : List Bool} (hle : A.length + w.length ≤ A'.length)
    (h : A ++ (w ++ R) = A' ++ (v ++ R')) :
    ∃ M, A' = A ++ (w ++ M) ∧ R = M ++ (v ++ R') := by
  rw [← List.append_assoc] at h
  obtain ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩ := List.append_eq_append_iff.1 h
  · exact ⟨M, by rw [h1, List.append_assoc], h2⟩
  · have := congrArg List.length h1
    simp only [List.length_append] at this
    obtain rfl : M = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩

/-- A minimum below and to the right of a piece changes its height with it. -/
theorem CupPast.basicEquiv {z : Piece} {w w' A R m : List Bool} {d : ℕ}
    (hz : CupPast A.length z w w') (hd : A.length + w'.length + 1 ≤ d)
    (h : (Piece.cup d).nextLine (A ++ (w' ++ R)) = some m) :
    BasicEquiv (A ++ (w ++ R)) m [z.shift A.length, Piece.cup d]
      [Piece.cup (d + w.length - w'.length), z.shift A.length] := by
  obtain ⟨A', a, R', rfl, hn, rfl⟩ := exists_of_nextLine_cup h
  obtain ⟨M, rfl, rfl⟩ := exists_middle (v := [a, !a]) (R' := R') (by omega) hn
  refine (hz a M).basicEquiv rfl (B := R') (by simp) (by simp) ?_ ?_
  · simp [Piece.shift, Nat.add_assoc]
  · simp [Piece.shift]; omega

/-- A piece below and to the right of a minimum changes its height with it. -/
theorem PastCup.basicEquiv {z : Piece} {v v' A A' R R' : List Bool} (a : Bool)
    (hz : PastCup A.length z v v') (hle : A.length ≤ A'.length)
    (hn : A ++ R = A' ++ (v ++ R')) :
    BasicEquiv (A ++ a :: (!a) :: R) (A' ++ (v' ++ R'))
      [Piece.cup (A.length + 1), z.shift A'.length]
      [z.shift (A'.length + 2), Piece.cup (A.length + 1)] := by
  obtain ⟨M, rfl, rfl⟩ := exists_middle (A := A) (w := []) (R := R) (by simpa using hle) hn
  refine .symm _ _ ((hz a M).basicEquiv rfl (B := R') (by simp) (by simp) ?_ ?_)
  · simp [Piece.shift, Nat.add_assoc]
  · simp [Piece.shift, Nat.add_assoc]

/-- A minimum changes its height with a crossing, a maximum or a minimum to its left, the
directions recorded with it being the plain ones. -/
theorem basicEquiv_commute_left {e : Elementary} {c d : ℕ} {u : Bool} {l m : List Bool}
    (he : e ≠ .id) (hu : e ≠ .max → u = false) (hd : c + e.ends false ≤ d)
    (h : lineAfter [(e, c, u), Piece.cup d] l = some m) :
    BasicEquiv l m [(e, c, u), Piece.cup d]
      [Piece.cup (d + e.ends true - e.ends false), (e, c, u)] := by
  simp only [lineAfter_cons, Option.bind_eq_some_iff, lineAfter_nil, Option.some.injEq] at h
  obtain ⟨n, hn, n', hn', rfl⟩ := h
  match e, he with
  | .crossPos, _ =>
    obtain rfl := hu (by decide)
    obtain ⟨A, a, b, R, rfl, rfl, rfl⟩ := exists_of_nextLine_crossing (p := true) hn
    have := (cup_past_crossing true A.length a b).basicEquiv (R := R) (d := d)
      (by simp [Elementary.ends] at hd ⊢; omega) hn'
    simpa [Piece.shift, Piece.crossing, Elementary.ends] using this
  | .crossNeg, _ =>
    obtain rfl := hu (by decide)
    obtain ⟨A, a, b, R, rfl, rfl, rfl⟩ := exists_of_nextLine_crossing (p := false) hn
    have := (cup_past_crossing false A.length a b).basicEquiv (R := R) (d := d)
      (by simp [Elementary.ends] at hd ⊢; omega) hn'
    simpa [Piece.shift, Piece.crossing, Elementary.ends] using this
  | .max, _ =>
    obtain ⟨A, R, rfl, rfl, rfl⟩ := exists_of_nextLine_cap hn
    have := (cup_past_cap A.length u).basicEquiv (R := R) (d := d)
      (by simp [Elementary.ends] at hd ⊢; omega) hn'
    simpa [Piece.shift, Elementary.ends] using this
  | .min, _ =>
    obtain rfl := hu (by decide)
    obtain ⟨A, a, R, rfl, rfl, rfl⟩ := exists_of_nextLine_cup hn
    have := (cup_past_cup A.length a).basicEquiv (R := R) (d := d)
      (by simp [Elementary.ends] at hd ⊢; omega) (by simpa using hn')
    simpa [Piece.shift, Elementary.ends] using this

/-- A minimum changes its height with a crossing or a maximum to its right, the directions
recorded with them being the plain ones. -/
theorem basicEquiv_commute_right {e : Elementary} {c d : ℕ} {u : Bool} {l m : List Bool}
    (he : e ≠ .id) (he' : e ≠ .min) (hu : e ≠ .max → u = false) (hd : c ≤ d)
    (h : lineAfter [Piece.cup c, (e, d, u)] l = some m) :
    BasicEquiv l m [Piece.cup c, (e, d, u)] [(e, d + 2, u), Piece.cup c] := by
  simp only [lineAfter_cons, Option.bind_eq_some_iff, lineAfter_nil, Option.some.injEq] at h
  obtain ⟨n, hn, n', hn', rfl⟩ := h
  obtain ⟨A, a, R, rfl, rfl, rfl⟩ := exists_of_nextLine_cup hn
  match e, he, he' with
  | .crossPos, _, _ =>
    obtain rfl := hu (by decide)
    obtain ⟨A', x, y, R', rfl, hR, rfl⟩ := exists_of_nextLine_crossing (p := true) hn'
    have := (crossing_past_cup true A.length x y).basicEquiv a (A' := A') (R' := R') (by omega) hR
    simpa [Piece.shift, Piece.crossing, Nat.add_assoc] using this
  | .crossNeg, _, _ =>
    obtain rfl := hu (by decide)
    obtain ⟨A', x, y, R', rfl, hR, rfl⟩ := exists_of_nextLine_crossing (p := false) hn'
    have := (crossing_past_cup false A.length x y).basicEquiv a (A' := A') (R' := R') (by omega) hR
    simpa [Piece.shift, Piece.crossing, Nat.add_assoc] using this
  | .max, _, _ =>
    obtain ⟨A', R', rfl, hR, rfl⟩ := exists_of_nextLine_cap hn'
    have := (cap_past_cup A.length u).basicEquiv a (A' := A') (R' := R') (by omega) hR
    simpa [Piece.shift, Nat.add_assoc] using this

/-- Every move of pieces between two lines is a chain of basic moves. -/
theorem PieceMove.basicEquiv {x y : List Piece} (h : PieceMove x y) {l m : List Bool}
    (h1 : lineAfter x l = some m) (h2 : lineAfter y l = some m) : BasicEquiv l m x y := by
  by_cases hmin : ∀ e ∈ x ++ y, e.1 ≠ Elementary.min
  · exact .rel _ _ ⟨h1, h2, [], x, y, [], .other h hmin, by simp, by simp⟩
  cases h with
  | tridentMax p c u => exact absurd (by cases p <;> simp [Piece.crossing]) hmin
  | curl p c u => exact absurd (by cases p <;> simp [Piece.crossing]) hmin
  | cancel p c => exact absurd (by cases p <;> simp [Piece.crossing]) hmin
  | braid c => exact absurd (by simp [Piece.crossing]) hmin
  | zig c u =>
    simp only [lineAfter_nil, Option.some.injEq] at h2
    subst h2
    simp only [lineAfter_cons, Option.bind_eq_some_iff, lineAfter_nil, Option.some.injEq] at h1
    obtain ⟨n, hn, n', hn', rfl⟩ := h1
    obtain ⟨A, R, hc, rfl, rfl⟩ := exists_of_nextLine_cap hn
    obtain ⟨A', a, R', rfl, he, -⟩ := exists_of_nextLine_cup hn'
    rw [show A' ++ a :: (!a) :: R' = (A' ++ [a]) ++ (!a) :: R' by simp] at he
    obtain ⟨rfl, he'⟩ := List.append_inj he (by simp; omega)
    simp only [List.cons.injEq] at he'
    obtain ⟨rfl, -⟩ := he'
    exact (zig_cup A'.length (!a)).basicEquiv rfl (B := R) (by simp) (by simp)
      (by simp [Piece.shift]) rfl
  | zag c u =>
    simp only [lineAfter_nil, Option.some.injEq] at h2
    subst h2
    simp only [lineAfter_cons, Option.bind_eq_some_iff, lineAfter_nil, Option.some.injEq] at h1
    obtain ⟨n, hn, n', hn', rfl⟩ := h1
    obtain ⟨A, R, rfl, rfl, rfl⟩ := exists_of_nextLine_cap hn
    obtain ⟨A', a, R', hc, he, -⟩ := exists_of_nextLine_cup hn'
    rw [show A ++ u :: (!u) :: R = (A ++ [u]) ++ (!u) :: R by simp] at he
    obtain ⟨rfl, he'⟩ := List.append_inj he (by simp; omega)
    simp only [List.cons.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact (zag_cup A.length u).basicEquiv rfl (B := R') (by simp) (by simp)
      (by simp [Piece.shift]) rfl
  | tridentMin p c =>
    simp only [lineAfter_cons, Option.bind_eq_some_iff, lineAfter_nil, Option.some.injEq] at h1
    obtain ⟨n, hn, n', hn', rfl⟩ := h1
    obtain ⟨A, a, b, R, rfl, rfl, rfl⟩ := exists_of_nextLine_crossing hn
    obtain ⟨A', a', R', hc, he, rfl⟩ := exists_of_nextLine_cup hn'
    rw [show A ++ b :: a :: R = (A ++ [b]) ++ a :: R by simp] at he
    obtain ⟨rfl, he'⟩ := List.append_inj he (by simp; omega)
    simp only [List.cons.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    refine (trident_cup p A.length a b).basicEquiv rfl (B := R') (by simp) (by simp) ?_ ?_
    all_goals cases p <;> simp [Piece.shift, Piece.crossing]
  | commute e e' c d u u' hd he he' =>
    let v : Bool := if e = .max then u else false
    let v' : Bool := if e' = .max then u' else false
    have hv : e = .max → u = v := fun h => (if_pos h).symm
    have hv' : e' = .max → u' = v' := fun h => (if_pos h).symm
    have h1' : lineAfter [(e, c, v), (e', d, v')] l = some m := by
      by_cases hm : e = .max
      · by_cases hm' : e' = .max
        · rw [← hv hm, ← hv' hm']; exact h1
        · rw [← hv hm, ← h1]; simp only [lineAfter_cons, nextLine_turn hm' d v' u']
      · by_cases hm' : e' = .max
        · rw [← hv' hm', ← h1]; simp only [lineAfter_cons, nextLine_turn hm c v u]
        · rw [← h1]; simp only [lineAfter_cons, nextLine_turn hm c v u, nextLine_turn hm' d v' u']
    refine .trans _ _ _ (basicEquiv_turn hv hv' h1) (.trans _ _ _ ?_
      (.symm _ _ (basicEquiv_turn hv' hv h2)))
    by_cases hm : e = .min
    · subst hm
      simp only [Elementary.ends] at hd ⊢
      by_cases hm' : e' = .min
      · subst hm'
        have := basicEquiv_commute_left (e := .min) (u := false) (by decide) (fun _ => rfl)
          (by simpa [Elementary.ends] using hd) (by simpa [v, v'] using h1')
        simp [v, v', Elementary.ends] at this ⊢
        exact this
      · have := basicEquiv_commute_right (e := e') (u := v') he' hm' (fun h => if_neg h)
          (by simpa using hd) (by simpa [v] using h1')
        simp [v] at this ⊢
        exact this
    · have hm' : e' = .min := by
        by_contra hm'
        exact hmin (by simp [hm, hm'])
      subst hm'
      have := basicEquiv_commute_left (e := e) (u := v) he (fun h => if_neg h) hd
        (by simpa [v'] using h1')
      simp [v'] at this ⊢
      exact this

end BorderedKnot
