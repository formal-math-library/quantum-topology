/-
Pieces beside a minimum change their height with it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.BasicMoves

/-!
# Pieces beside a minimum

A piece to the right or to the left of a minimum passes it, by induction on the strands to the
left of the minimum and between the two.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.crossing_past_cup`, `BorderedKnot.cap_past_cup`: a piece on the right.
* `BorderedKnot.cup_past_crossing`, `BorderedKnot.cup_past_cap`: a piece on the left.
* `BorderedKnot.cup_past_cup`: two minima.
-/

namespace BorderedKnot

open Diagram

/-! ### Lines on symbolic windows -/

/-- The line below a crossing. -/
theorem nextLine_crossing (p : Bool) (L R : List Bool) (a b : Bool) :
    (Piece.crossing p (L.length + 1)).nextLine (L ++ a :: b :: R) = some (L ++ b :: a :: R) := by
  cases p <;> simp [Piece.crossing, Piece.nextLine]

/-- The line below a minimum. -/
theorem nextLine_cup (L R : List Bool) (a : Bool) :
    (Piece.cup (L.length + 1)).nextLine (L ++ a :: (!a) :: R) = some (L ++ R) := by
  simp [Piece.nextLine]

/-- The line below a piece moved to the right. -/
theorem nextLine_shift_left {z : Piece} {r r' : List Bool} (hz : z.nextLine r = some r')
    (L : List Bool) : (z.shift L.length).nextLine (L ++ r) = some (L ++ r') := by
  simpa using Piece.nextLine_shift hz L []

/-- A piece is no minimum after a move to the right. -/
theorem shift_fst (j : ℕ) (z : Piece) : (z.shift j).1 = z.1 := rfl

/-! ### A piece on the right -/

/-- The piece `z` on a right part `r` passes a minimum that has `k` strands to its left. -/
def PastCup (k : ℕ) (z : Piece) (r r' : List Bool) : Prop :=
  ∀ (a : Bool) (M : List Bool), HoldsAt k (a :: (!a) :: (M ++ r)) (M ++ r')
    [z.shift (M.length + 2), Piece.cup 1] [Piece.cup 1, z.shift M.length]

/-- A piece that passes the first minimum passes every minimum. -/
theorem pastCup_of_first {e : Elementary} {c : ℕ} {u : Bool} {r r' : List Bool}
    (he : e ≠ .min) (he' : e ≠ .id) (hc : 1 ≤ c) (hz : Piece.nextLine (e, c, u) r = some r')
    (h0 : PastCup 0 (e, c, u) r r') : ∀ k, PastCup k (e, c, u) r r'
  | 0 => h0
  | k + 1 => fun a M => HoldsAt.succ fun f => by
    set z : Piece := (e, c, u)
    have hz3 : ∀ x y w : Bool, (z.shift (M.length + 3)).nextLine (x :: y :: w :: (M ++ r)) =
        some (x :: y :: w :: (M ++ r')) := fun x y w => by
      simpa [Nat.add_assoc] using nextLine_shift_left hz (x :: y :: w :: M)
    have hz1 : ∀ x : Bool, (z.shift (M.length + 1)).nextLine (x :: (M ++ r)) =
        some (x :: (M ++ r')) := fun x => by
      simpa using nextLine_shift_left hz (x :: M)
    have hX : ∀ (x y : Bool) (R : List Bool),
        (Piece.crossing true 1).nextLine (x :: y :: R) = some (y :: x :: R) ∧
        ∀ w, (Piece.crossing true 2).nextLine (w :: x :: y :: R) = some (w :: y :: x :: R) :=
      fun x y R => ⟨rfl, fun w => rfl⟩
    have hm1 : ∀ (x : Bool) (R : List Bool),
        (Piece.cup 1).nextLine (x :: (!x) :: R) = some R := fun x R => by simp [Piece.nextLine]
    have hcr : ∀ (i : ℕ) (hi : i ≤ 2), PieceMove
        [Piece.crossing true i, z.shift (M.length + 3)]
        [z.shift (M.length + 3), Piece.crossing true i] := fun i hi => by
      have := PieceMove.commute .crossPos e i (M.length + 3 + c) false u
        (by simp [Elementary.ends]; omega) (by decide) he'
      simpa [Piece.crossing, Piece.shift, z, Elementary.ends] using this
    have hne : ∀ i, ∀ x ∈ [Piece.crossing true i, z.shift (M.length + 3)] ++
        [z.shift (M.length + 3), Piece.crossing true i], x.1 ≠ Elementary.min := by
      simp [Piece.crossing, shift_fst, z, he]
    show HoldsAt k (f :: a :: (!a) :: (M ++ r)) (f :: (M ++ r'))
      [(z.shift (M.length + 2)).shift 1, Piece.cup 2] [Piece.cup 2, (z.shift M.length).shift 1]
    rw [show (z.shift (M.length + 2)).shift 1 = z.shift (M.length + 3) by
        simp [Piece.shift]; omega,
      show (z.shift M.length).shift 1 = z.shift (M.length + 1) by simp [Piece.shift]; omega]
    have hstep := HoldsAt.step (k := k) a f
    -- expand the minimum
    refine .trans ((hstep.symm.widen [] (M ++ r')).context [z.shift (M.length + 3)] []
      (by simp [lineAfter_cons, hz3]) (by simp)) ?_
    refine .trans (.symm (HoldsAt.other_in [] [Piece.crossing true 2, Piece.cup 1] (hcr 1 (by omega))
      (hne 1) (by simp [lineAfter_cons, hz3, hX, hm1])
      (by simp [lineAfter_cons, hz3, hX, hm1]))) ?_
    refine .trans (.symm (HoldsAt.other_in [Piece.crossing true 1] [Piece.cup 1] (hcr 2 le_rfl)
      (hne 2) (by simp [lineAfter_cons, hz3, hX, hm1])
      (by simp [lineAfter_cons, hz3, hX, hm1]))) ?_
    refine .trans ((pastCup_of_first he he' hc hz h0 k a (f :: M)).context
      [Piece.crossing true 1, Piece.crossing true 2] []
      (by simp [lineAfter_cons, hX]) (by simp)) ?_
    exact (hstep.widen [] (M ++ r)).context [] [z.shift (M.length + 1)] (by simp)
      (by simp [lineAfter_cons, hz1])

/-- A crossing to the right of a minimum passes it. -/
theorem crossing_past_cup (p : Bool) (k : ℕ) (a b : Bool) :
    PastCup k (Piece.crossing p 1) [a, b] [b, a] := by
  have hpos : ∀ a b, PastCup k (Piece.crossing true 1) [a, b] [b, a] := fun a b =>
    pastCup_of_first (by decide) (by decide) le_rfl rfl (fun c M => HoldsAt.of_first
      (by simpa [Piece.crossing, Piece.shift, Nat.add_comm, Nat.add_left_comm] using
        BasicMove.crossingFirst (M.length + 1) (by omega))
      (by simp [lineAfter_cons, Piece.shift, Piece.nextLine])
      (by simp [lineAfter_cons, Piece.shift, Piece.nextLine])) k
  cases p
  swap
  · exact hpos a b
  intro c M
  set Z : Bool → ℕ → Piece := fun q j => (Piece.crossing q 1).shift j
  have hZ : ∀ q j, Z q j = Piece.crossing q (j + 1) := fun q j => by
    cases q <;> simp [Z, Piece.crossing, Piece.shift]
  show HoldsAt k _ _ [Z false (M.length + 2), Piece.cup 1] [Piece.cup 1, Z false M.length]
  have hs : ∀ q x y, (Z q (M.length + 2)).nextLine (c :: (!c) :: (M ++ [x, y])) =
      some (c :: (!c) :: (M ++ [y, x])) := fun q x y => by
    rw [hZ]; simpa using nextLine_crossing q (c :: (!c) :: M) [] x y
  have ht : ∀ q x y, (Z q M.length).nextLine (M ++ [x, y]) = some (M ++ [y, x]) := fun q x y => by
    rw [hZ]; exact nextLine_crossing q M [] x y
  have hm : ∀ R, (Piece.cup 1).nextLine (c :: (!c) :: R) = some R := fun R => by
    simp [Piece.nextLine]
  refine .trans (.symm (HoldsAt.other_in [Z false (M.length + 2), Piece.cup 1] []
    (x := [Z true M.length, Z false M.length]) (y := [])
    (by rw [hZ, hZ]; exact .cancel true _) (by simp [hZ, Piece.crossing])
    (by simp [lineAfter_cons, hs, ht, hm]) (by simp [lineAfter_cons, hs, hm]))) ?_
  refine .trans ((hpos b a c M).symm.context [Z false (M.length + 2)] [Z false M.length]
    (by simp [lineAfter_cons, hs]) (by simp [lineAfter_cons, ht])) ?_
  exact HoldsAt.other_in [] [Piece.cup 1, Z false M.length]
    (x := [Z false (M.length + 2), Z true (M.length + 2)]) (y := [])
    (by rw [hZ, hZ]; exact .cancel false _) (by simp [hZ, Piece.crossing])
    (by simp [lineAfter_cons, hs, ht, hm]) (by simp [lineAfter_cons, ht, hm])

/-- A maximum to the right of a minimum passes it. -/
theorem cap_past_cup (k : ℕ) (u : Bool) : PastCup k (Piece.cap 1 u) [] [u, !u] :=
  pastCup_of_first (by decide) (by decide) le_rfl rfl (fun a M => HoldsAt.of_first
    (by simpa [Piece.shift, Nat.add_comm, Nat.add_left_comm] using
      BasicMove.maximumFirst (M.length + 1) (by omega) u)
    (by simp [lineAfter_cons, Piece.shift, Piece.nextLine])
    (by simp [lineAfter_cons, Piece.shift, Piece.nextLine])) k

/-! ### A piece on the left -/

/-- The piece `z` passes a minimum to its right. -/
def CupPast (k : ℕ) (z : Piece) (l l' : List Bool) : Prop :=
  ∀ (a : Bool) (M : List Bool), HoldsAt k (l ++ (M ++ [a, !a])) (l' ++ M)
    [z, Piece.cup (l'.length + M.length + 1)] [Piece.cup (l.length + M.length + 1), z]

/-- The piece `z` passes a positive crossing to its right. -/
def CrossingPast (k : ℕ) (z : Piece) (l l' : List Bool) : Prop :=
  ∀ (C : List Bool) (x y : Bool), HoldsAt k (l ++ (C ++ [x, y])) (l' ++ (C ++ [y, x]))
    [z, Piece.crossing true (l'.length + C.length + 1)]
    [Piece.crossing true (l.length + C.length + 1), z]

/-- A piece that passes an adjacent minimum passes every minimum to its right. -/
theorem cupPast_of_adjacent {z : Piece} {k : ℕ} {l l' : List Bool}
    (hz : z.nextLine l = some l') (hc : CrossingPast k z l l')
    (h0 : ∀ a, HoldsAt k (l ++ [a, !a]) l' [z, Piece.cup (l'.length + 1)]
      [Piece.cup (l.length + 1), z]) : CupPast k z l l' := by
  intro a M
  induction M using List.reverseRecOn generalizing a with
  | nil => simpa using h0 a
  | append_singleton M f ih =>
    set i := l.length + M.length + 1 with hi
    set i' := l'.length + M.length + 1 with hi'
    have hzR : ∀ R, z.nextLine (l ++ R) = some (l' ++ R) := fun R => by
      simpa [Piece.shift] using Piece.nextLine_shift hz [] R
    have hcross : ∀ (L : List Bool) (x y : Bool) (R : List Bool),
        (Piece.crossing true (L.length + 1)).nextLine (L ++ x :: y :: R) =
          some (L ++ y :: x :: R) := fun L x y R => nextLine_crossing true L R x y
    have hX : ∀ x y R, (Piece.crossing true i).nextLine (l ++ (M ++ x :: y :: R)) =
        some (l ++ (M ++ y :: x :: R)) := fun x y R => by
      simpa [hi, List.append_assoc] using hcross (l ++ M) x y R
    have hX2 : ∀ w x y R, (Piece.crossing true (i + 1)).nextLine (l ++ (M ++ w :: x :: y :: R)) =
        some (l ++ (M ++ w :: y :: x :: R)) := fun w x y R => by
      simpa [hi, List.append_assoc, Nat.add_assoc] using hcross (l ++ M ++ [w]) x y R
    have hX' : ∀ x y R, (Piece.crossing true i').nextLine (l' ++ (M ++ x :: y :: R)) =
        some (l' ++ (M ++ y :: x :: R)) := fun x y R => by
      simpa [hi', List.append_assoc] using hcross (l' ++ M) x y R
    have hX2' : ∀ w x y R,
        (Piece.crossing true (i' + 1)).nextLine (l' ++ (M ++ w :: x :: y :: R)) =
          some (l' ++ (M ++ w :: y :: x :: R)) := fun w x y R => by
      simpa [hi', List.append_assoc, Nat.add_assoc] using hcross (l' ++ M ++ [w]) x y R
    have hm' : ∀ x R, (Piece.cup i').nextLine (l' ++ (M ++ x :: (!x) :: R)) =
        some (l' ++ (M ++ R)) := fun x R => by
      simpa [hi', List.append_assoc] using nextLine_cup (l' ++ M) R x
    have hm : ∀ x R, (Piece.cup i).nextLine (l ++ (M ++ x :: (!x) :: R)) =
        some (l ++ (M ++ R)) := fun x R => by
      simpa [hi, List.append_assoc] using nextLine_cup (l ++ M) R x
    have hstep : ∀ L : List Bool, HoldsAt k (L ++ (M ++ [f, a, !a])) (L ++ (M ++ [f]))
        [Piece.cup (L.length + M.length + 2)]
        [Piece.crossing true (L.length + M.length + 1),
          Piece.crossing true (L.length + M.length + 2), Piece.cup (L.length + M.length + 1)] :=
      fun L => by
        have := (HoldsAt.step (k := k + (L ++ M).length) a f).symm.widen (L ++ M) []
        simpa [Piece.shift, Piece.crossing, List.append_assoc, Nat.add_assoc] using this
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_cons, List.length_nil]
    rw [show l'.length + (M.length + (0 + 1)) + 1 = i' + 1 by omega,
      show l.length + (M.length + (0 + 1)) + 1 = i + 1 by omega]
    refine .trans ((hstep l').context [z] [] (by simp [lineAfter_cons, hzR]) (by simp)) ?_
    have h1 := hc M f a
    have h1' : HoldsAt k (l ++ (M ++ [f, a, !a])) (l' ++ (M ++ [a, f, !a]))
        [z, Piece.crossing true i'] [Piece.crossing true i, z] := by
      have := h1.widen [] [!a]
      simpa [Piece.shift] using this
    refine .trans (h1'.context [] [Piece.crossing true (i' + 1), Piece.cup i'] (by simp)
      (by simp [lineAfter_cons, hX2', hm'])) ?_
    have h2 : HoldsAt k (l ++ (M ++ [a, f, !a])) (l' ++ (M ++ [a, !a, f]))
        [z, Piece.crossing true (i' + 1)] [Piece.crossing true (i + 1), z] := by
      have := hc (M ++ [a]) f (!a)
      simpa [hi, hi', List.append_assoc, Nat.add_assoc] using this
    refine .trans (h2.context [Piece.crossing true i] [Piece.cup i']
      (by simp [lineAfter_cons, hX]) (by simp [lineAfter_cons, hm'])) ?_
    have h3 : HoldsAt k (l ++ (M ++ [a, !a, f])) (l' ++ (M ++ [f]))
        [z, Piece.cup i'] [Piece.cup i, z] := by
      have := (ih a).widen [] [f]
      simpa [Piece.shift, hi, hi', List.append_assoc] using this
    refine .trans (h3.context [Piece.crossing true i, Piece.crossing true (i + 1)] []
      (by simp [lineAfter_cons, hX, hX2]) (by simp)) ?_
    exact ((hstep l).symm.context [] [z] (by simp) (by simp [lineAfter_cons, hzR]))

/-- Two crossings on disjoint strands. -/
theorem crossing_past_crossing (p : Bool) (k : ℕ) (a b : Bool) :
    CrossingPast k (Piece.crossing p 1) [a, b] [b, a] := fun C x y => by
  have h1 := nextLine_crossing true ([b, a] ++ C) [] x y
  have h2 := nextLine_crossing true ([a, b] ++ C) [] x y
  refine HoldsAt.of_other ?_ (by cases p <;> simp [Piece.crossing]) ?_ ?_
  · have := PieceMove.commute (if p then .crossPos else .crossNeg) .crossPos 1 (C.length + 3)
      false false (by cases p <;> simp [Elementary.ends]) (by cases p <;> decide) (by decide)
    cases p <;> simpa [Piece.crossing, Elementary.ends, Nat.add_comm, Nat.add_left_comm] using this
  · simp only [lineAfter_cons, show (Piece.crossing p 1).nextLine (a :: b :: (C ++ [x, y])) =
      some (b :: a :: (C ++ [x, y])) by cases p <;> rfl, List.cons_append, List.nil_append]
    rw [Option.bind_some, show (Piece.crossing true ([b, a].length + C.length + 1)).nextLine (b :: a :: (C ++ [x, y]))
      = some (b :: a :: (C ++ [y, x])) by simpa [Nat.add_comm, Nat.add_left_comm] using h1]
    rfl
  · simp only [lineAfter_cons, List.cons_append, List.nil_append]
    rw [show [a, b].length + C.length + 1 = (a :: b :: C).length + 1 by simp; omega]
    rw [show (Piece.crossing true ((a :: b :: C).length + 1)).nextLine (a :: b :: (C ++ [x, y])) =
      some (a :: b :: (C ++ [y, x])) by simpa using h2]
    cases p <;> rfl

/-- A maximum and a crossing on disjoint strands. -/
theorem cap_past_crossing (k : ℕ) (u : Bool) : CrossingPast k (Piece.cap 1 u) [] [u, !u] :=
  fun C x y => by
    have h1 := nextLine_crossing true ([u, !u] ++ C) [] x y
    have h2 := nextLine_crossing true C [] x y
    refine HoldsAt.of_other ?_ (by simp [Piece.crossing]) ?_ ?_
    · have := PieceMove.commute .max .crossPos 1 (C.length + 3) u false (by simp [Elementary.ends])
        (by decide) (by decide)
      simpa [Piece.crossing, Elementary.ends, Nat.add_comm, Nat.add_left_comm] using this
    · simp only [lineAfter_cons, List.nil_append,
        show (Piece.cap 1 u).nextLine (C ++ [x, y]) = some (u :: (!u) :: (C ++ [x, y])) by
          simp [Piece.nextLine]]
      rw [Option.bind_some, show (Piece.crossing true ([u, !u].length + C.length + 1)).nextLine
        (u :: (!u) :: (C ++ [x, y])) = some (u :: (!u) :: (C ++ [y, x])) by
          simpa [Nat.add_comm, Nat.add_left_comm] using h1]
      rfl
    · simp only [lineAfter_cons, List.nil_append, List.length_nil, Nat.zero_add, h2]
      simp [Piece.nextLine]

/-- A minimum and a crossing on disjoint strands. -/
theorem cup_past_crossing' (k : ℕ) (a : Bool) : CrossingPast k (Piece.cup 1) [a, !a] [] :=
  fun C x y => by
    have := (crossing_past_cup true k x y a C).symm
    simpa [Piece.crossing, Piece.shift, Nat.add_comm, Nat.add_left_comm] using this

/-- A positive crossing passes an adjacent minimum to its right. -/
theorem posCrossing_past_adjacent (k : ℕ) (x y a : Bool) :
    HoldsAt k [x, y, a, !a] [y, x] [Piece.crossing true 1, Piece.cup 3]
      [Piece.cup 3, Piece.crossing true 1] := by
  have hm3 : HoldsAt k [y, x, a, !a] [y, x] [Piece.crossing true 2, Piece.crossing true 3,
      Piece.crossing true 1, Piece.crossing true 2, Piece.cup 1] [Piece.cup 3] := by
    refine .trans (((HoldsAt.step (k := k) a y).widen [] [x]).context
      [Piece.crossing true 2, Piece.crossing true 3] []
      (by cases x <;> cases y <;> cases a <;> rfl) rfl) ?_
    exact (HoldsAt.step (k := k + 1) a x).widen [y] []
  have hm3' : HoldsAt k [x, y, a, !a] [x, y] [Piece.crossing true 2, Piece.crossing true 3,
      Piece.crossing true 1, Piece.crossing true 2, Piece.cup 1] [Piece.cup 3] := by
    refine .trans (((HoldsAt.step (k := k) a x).widen [] [y]).context
      [Piece.crossing true 2, Piece.crossing true 3] []
      (by cases x <;> cases y <;> cases a <;> rfl) rfl) ?_
    exact (HoldsAt.step (k := k + 1) a y).widen [x] []
  refine .trans (hm3.symm.context [Piece.crossing true 1] [] (by cases x <;> cases y <;> rfl)
    rfl) ?_
  have hcomm := PieceMove.commute .crossPos .crossPos 1 3 false false (by decide) (by decide)
    (by decide)
  refine .trans (.symm (HoldsAt.other_in [Piece.crossing true 1, Piece.crossing true 2]
    [Piece.crossing true 2, Piece.cup 1] hcomm (by simp)
    (by cases x <;> cases y <;> cases a <;> rfl) (by cases x <;> cases y <;> cases a <;> rfl))) ?_
  refine .trans (HoldsAt.other_in [] [Piece.crossing true 3, Piece.crossing true 2, Piece.cup 1]
    (.braid 1) (by simp [Piece.crossing])
    (by cases x <;> cases y <;> cases a <;> rfl) (by cases x <;> cases y <;> cases a <;> rfl)) ?_
  refine .trans (HoldsAt.other_in [Piece.crossing true 2, Piece.crossing true 1] [Piece.cup 1]
    (.braid 2) (by simp [Piece.crossing])
    (by cases x <;> cases y <;> cases a <;> rfl) (by cases x <;> cases y <;> cases a <;> rfl)) ?_
  refine .trans (HoldsAt.other_in [Piece.crossing true 2]
    [Piece.crossing true 2, Piece.crossing true 3, Piece.cup 1] hcomm (by simp)
    (by cases x <;> cases y <;> cases a <;> rfl) (by cases x <;> cases y <;> cases a <;> rfl)) ?_
  refine .trans ((crossing_past_cup true k x y a []).context
    [Piece.crossing true 2, Piece.crossing true 3, Piece.crossing true 1, Piece.crossing true 2] []
    (by cases x <;> cases y <;> cases a <;> rfl) rfl) ?_
  exact hm3'.context [] [Piece.crossing true 1] rfl (by cases x <;> cases y <;> rfl)

/-- A crossing passes an adjacent minimum to its right. -/
theorem crossing_past_adjacent (p : Bool) (k : ℕ) (x y a : Bool) :
    HoldsAt k [x, y, a, !a] [y, x] [Piece.crossing p 1, Piece.cup 3]
      [Piece.cup 3, Piece.crossing p 1] := by
  cases p
  swap
  · exact posCrossing_past_adjacent k x y a
  refine .trans (.symm (HoldsAt.other_in [Piece.crossing false 1, Piece.cup 3] []
    (PieceMove.cancel true 1) (by simp [Piece.crossing])
    (by cases x <;> cases y <;> cases a <;> rfl) (by cases x <;> cases y <;> cases a <;> rfl))) ?_
  refine .trans ((posCrossing_past_adjacent k y x a).symm.context [Piece.crossing false 1]
    [Piece.crossing false 1] (by cases x <;> cases y <;> cases a <;> rfl)
    (by cases x <;> cases y <;> cases a <;> rfl)) ?_
  exact HoldsAt.other_in [] [Piece.cup 3, Piece.crossing false 1] (PieceMove.cancel false 1)
    (by simp [Piece.crossing]) (by cases x <;> cases y <;> cases a <;> rfl)
    (by cases x <;> cases y <;> cases a <;> rfl)

/-- A crossing to the left of a minimum passes it. -/
theorem cup_past_crossing (p : Bool) (k : ℕ) (x y : Bool) :
    CupPast k (Piece.crossing p 1) [x, y] [y, x] :=
  cupPast_of_adjacent (by cases p <;> rfl) (crossing_past_crossing p k x y)
    fun a => crossing_past_adjacent p k x y a

/-- A maximum passes an adjacent minimum to its right. -/
theorem cap_past_adjacent (k : ℕ) (u a : Bool) :
    HoldsAt k [a, !a] [u, !u] [Piece.cap 1 u, Piece.cup 3] [Piece.cup 1, Piece.cap 1 u] := by
  have hm3 : HoldsAt k [u, !u, a, !a] [u, !u] [Piece.cup 3] [Piece.crossing true 2,
      Piece.crossing true 3, Piece.crossing true 1, Piece.crossing true 2, Piece.cup 1] := by
    refine .trans ((HoldsAt.step (k := k + 1) a (!u)).widen [u] []).symm ?_
    exact .symm (((HoldsAt.step (k := k) a u).widen [] [!u]).context
      [Piece.crossing true 2, Piece.crossing true 3] [] (by cases u <;> cases a <;> rfl) rfl)
  refine .trans (hm3.context [Piece.cap 1 u] [] (by cases u <;> cases a <;> rfl) rfl) ?_
  refine .trans (.symm (HoldsAt.other_in [] [Piece.crossing true 3, Piece.crossing true 1,
    Piece.crossing true 2, Piece.cup 1] (PieceMove.tridentMax false 1 u) (by simp [Piece.crossing])
    (by cases u <;> cases a <;> rfl) (by cases u <;> cases a <;> rfl))) ?_
  refine .trans (.symm (HoldsAt.other_in [Piece.cap 2 u, Piece.crossing false 1]
    [Piece.crossing true 2, Piece.cup 1]
    (PieceMove.commute .crossPos .crossPos 1 3 false false (by decide) (by decide) (by decide))
    (by simp) (by cases u <;> cases a <;> rfl) (by cases u <;> cases a <;> rfl))) ?_
  refine .trans (HoldsAt.other_in [Piece.cap 2 u] [Piece.crossing true 3, Piece.crossing true 2,
    Piece.cup 1] (PieceMove.cancel false 1) (by simp [Piece.crossing])
    (by cases u <;> cases a <;> rfl) (by cases u <;> cases a <;> rfl)) ?_
  refine .trans (.symm (HoldsAt.other_in [] [Piece.crossing true 2, Piece.cup 1]
    (PieceMove.tridentMax false 2 u) (by simp [Piece.crossing])
    (by cases u <;> cases a <;> rfl) (by cases u <;> cases a <;> rfl))) ?_
  refine .trans (HoldsAt.other_in [Piece.cap 3 u] [Piece.cup 1] (PieceMove.cancel false 2)
    (by simp [Piece.crossing]) (by cases u <;> cases a <;> rfl)
    (by cases u <;> cases a <;> rfl)) ?_
  exact cap_past_cup k u a []

/-- A maximum to the left of a minimum passes it. -/
theorem cup_past_cap (k : ℕ) (u : Bool) : CupPast k (Piece.cap 1 u) [] [u, !u] :=
  cupPast_of_adjacent rfl (cap_past_crossing k u) fun a => cap_past_adjacent k u a

/-- Two adjacent minima. -/
theorem cup_past_adjacent : ∀ (k : ℕ) (a b : Bool),
    HoldsAt k [a, !a, b, !b] [] [Piece.cup 1, Piece.cup 1] [Piece.cup 3, Piece.cup 1]
  | 0, a, b => (HoldsAt.of_first BasicMove.minimaFirst (by cases a <;> cases b <;> rfl)
      (by cases a <;> cases b <;> rfl)).symm
  | k + 1, a, b => HoldsAt.succ fun f => by
    have hpast : CupPast k (Piece.cup 1) [a, !a] [] :=
      cupPast_of_adjacent (by cases a <;> rfl) (cup_past_crossing' k a)
        fun c => cup_past_adjacent k a c
    show HoldsAt k [f, a, !a, b, !b] [f] [Piece.cup 2, Piece.cup 2] [Piece.cup 4, Piece.cup 2]
    have hA := ((HoldsAt.step (k := k) a f).widen [] [b, !b]).context [] [Piece.cup 2] rfl
      (m₀ := [f]) (by cases f <;> cases b <;> rfl)
    have hC := (HoldsAt.step (k := k) a f).context [Piece.cup 4] [] (l₀ := [f, a, !a, b, !b])
      (by cases f <;> cases a <;> cases b <;> rfl) rfl
    refine .trans hA.symm ?_
    refine .trans ((hpast b [f]).context [Piece.crossing true 1, Piece.crossing true 2] []
      (by cases f <;> cases a <;> cases b <;> rfl) rfl) ?_
    refine .trans (((cup_past_crossing true (k + 1) f (!a) b []).widen [a] []).context
      [Piece.crossing true 1] [Piece.cup 1] (by cases f <;> cases a <;> cases b <;> rfl)
      (m₀ := [f]) (by cases f <;> cases a <;> rfl)) ?_
    refine .trans ((cup_past_crossing true k f a b [!a]).context []
      [Piece.crossing true 2, Piece.cup 1] rfl (m₀ := [f])
      (by cases f <;> cases a <;> rfl)) ?_
    exact hC

/-- Two minima beside each other change their heights. -/
theorem cup_past_cup (k : ℕ) (a : Bool) : CupPast k (Piece.cup 1) [a, !a] [] :=
  cupPast_of_adjacent (by cases a <;> rfl) (cup_past_crossing' k a)
    fun b => cup_past_adjacent k a b

end BorderedKnot
