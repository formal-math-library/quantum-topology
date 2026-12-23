/-
A faster check of long runs of polygon moves.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.EdgeBlocks

/-!
# Runs checked by boxes of triangles

Most edges of a long polygon lie beside the box of the triangle of a move.  The edges are kept in
blocks with their boxes, which a move changes in one or two places, and only the edges in blocks
that meet the box of the triangle are looked at.  The polygons are kept with the place of the
last move, so a turn costs as many vertices as the shorter way round.  Such a run is a run in the
sense of
`Knot.PolygonChain.run`, at a fraction of the cost of `Knot.PolygonChain.runsToB` in the kernel.

## Main results

* `FarFloer.HaydenSundberg.runsFastB`: a run checked in this way.
* `FarFloer.HaydenSundberg.eq_some_of_runsFastB`: such a run is a checked run.
-/

open Knot.PolygonChain

namespace FarFloer.HaydenSundberg

/-- The values `p` and `q` are both above `h` or both below `l`. -/
def offInterval (l h p q : ℕ) : Bool :=
  Bool.casesOn (Nat.blt h p) (andCase (Nat.blt p l) (Nat.blt q l)) (Nat.blt h q)

/-- The least of three values. -/
def leastOfThree (a b c : ℕ) : ℕ :=
  Bool.casesOn (Nat.blt a b) (Bool.casesOn (Nat.blt b c) c b) (Bool.casesOn (Nat.blt a c) c a)

/-- The greatest of three values. -/
def greatestOfThree (a b c : ℕ) : ℕ :=
  Bool.casesOn (Nat.blt a b) (Bool.casesOn (Nat.blt c a) c a) (Bool.casesOn (Nat.blt c b) c b)

/-- The two points are on one side of the box in some coordinate. -/
def offBox (lo hi p q : NatPoint) : Bool :=
  orCase (offInterval lo.1 hi.1 p.1 q.1)
    (orCase (offInterval lo.2.1 hi.2.1 p.2.1 q.2.1) (offInterval lo.2.2 hi.2.2 p.2.2 q.2.2))

/-- The full test of the segment from `p` to `q` against the triangle `A B C`. -/
def apartPoints (K : ℕ) (A B C p q : NatPoint) : Bool :=
  apartB K A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 C.1 C.2.1 C.2.2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2

/-- The value `p` is extreme in the interval from `l` to `h` and `q` lies beyond it. -/
def extremeInInterval (l h p q : ℕ) : Bool :=
  orCase (andCase (Nat.ble h p) (Nat.blt p q)) (andCase (Nat.ble p l) (Nat.blt q p))

/-- The point `p` is an end of the base and extreme in the box in some coordinate, `q` beyond. -/
def leavesBox (A B lo hi p q : NatPoint) : Bool :=
  andCase (atBaseEnd A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 p.1 p.2.1 p.2.2)
    (orCase (extremeInInterval lo.2.1 hi.2.1 p.2.1 q.2.1)
      (orCase (extremeInInterval lo.1 hi.1 p.1 q.1) (extremeInInterval lo.2.2 hi.2.2 p.2.2 q.2.2)))

/-- The positive part of the vector product of the differences `x - x'` and `y - y'`; the
negative part is that with the two differences exchanged. -/
def productPlus (x x' y y' : NatPoint) : NatPoint :=
  (crossPlus x.2.1 x'.2.1 y.2.2 y'.2.2 x.2.2 x'.2.2 y.2.1 y'.2.1,
    crossPlus x.2.2 x'.2.2 y.1 y'.1 x.1 x'.1 y.2.2 y'.2.2,
    crossPlus x.1 x'.1 y.2.1 y'.2.1 x.2.1 x'.2.1 y.1 y'.1)

/-- The functional `W - W'` separates the segment from the triangle. -/
def separatesDiff (W W' A B C p q : NatPoint) : Bool :=
  separatedAt W.1 W'.1 W.2.1 W'.2.1 W.2.2 W'.2.2
    A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 C.1 C.2.1 C.2.2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2

/-- The product of `B - A` and `x - x'`, times `z - z'`, separates. -/
def separatesTwice (x x' z z' A B C p q : NatPoint) : Bool :=
  separatesDiff (productPlus (productPlus B A x x') (productPlus x x' B A) z z')
    (productPlus z z' (productPlus B A x x') (productPlus x x' B A)) A B C p q

/-- A double vector product separates: the functionals that segments along the sides need. -/
def apartByDoubleProduct (A B C p q : NatPoint) : Bool :=
  orCase (separatesTwice C A C A A B C p q)
    (orCase (separatesTwice C A C B A B C p q)
      (orCase (separatesTwice p A B A A B C p q) (separatesTwice q p q p A B C p q)))

/-- The segment is the base or is separated from the triangle, cheap tests first. -/
def apartQuick (K : ℕ) (A B C p q : NatPoint) : Bool :=
  orCase (isBase A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
    (orCase
      (baseApart A.1 A.2.1 A.2.2 B.1 B.2.1 B.2.2 C.1 C.2.1 C.2.2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
      (orCase (apartByDoubleProduct A B C p q) (apartPoints K A B C p q)))

/-- The segment is off the box of the triangle, leaves it at an end of the base or passes the full
test. -/
def clearOfTriangle (K : ℕ) (A B C lo hi p q : NatPoint) : Bool :=
  orCase (offBox lo hi p q)
    (orCase (leavesBox A B lo hi p q)
      (orCase (leavesBox A B lo hi q p) (apartQuick K A B C p q)))

/-- A block of edges with its box. -/
abbrev EdgeChunk : Type := (NatPoint × NatPoint) × List (NatPoint × NatPoint)

/-- The edges of the blocks. -/
def coveredEdges (cover : List EdgeChunk) : List (NatPoint × NatPoint) := cover.flatMap Prod.snd

/-- The edges of a closed list. -/
def cycleEdges (L : List NatPoint) : List (NatPoint × NatPoint) := L.zip (L.rotate 1)

/-- The blocks hold the edges of the state, each with its box. -/
def IsEdgeCover (cover : List EdgeChunk) (S : List (List NatPoint)) : Prop :=
  (∀ c ∈ cover, c.1 = edgeSpan c.2) ∧ (coveredEdges cover).Perm (natEdges S)

/-- The edges of a block are clear of the triangle. -/
def chunkClearB (K : ℕ) (A B C lo hi : NatPoint) (l : List (NatPoint × NatPoint)) : Bool :=
  List.rec true (fun e _ ih => andCase (clearOfTriangle K A B C lo hi e.1 e.2) ih) l

/-- The edges are clear of the triangle, the boxes of the blocks being compared first. -/
def coverClearB (K : ℕ) (A B C lo hi : NatPoint) (cover : List EdgeChunk) : Bool :=
  List.rec true
    (fun c _ ih => andCase (orCase (spansApartB c.1 (lo, hi)) (chunkClearB K A B C lo hi c.2)) ih)
    cover

/-- The first end of the edge lies in the box, as seen in the first two coordinates. -/
def startsInSpanB (b e : NatPoint × NatPoint) : Bool :=
  andCase (Nat.ble b.1.1 e.1.1) (andCase (Nat.ble e.1.1 b.2.1)
    (andCase (Nat.ble b.1.2.1 e.1.2.1) (Nat.ble e.1.2.1 b.2.2.1)))

/-- The list without the first copy of the edge `old`, if there is one. -/
def dropEdge (old : NatPoint × NatPoint) (l : List (NatPoint × NatPoint)) :
    Option (List (NatPoint × NatPoint)) :=
  List.rec none
    (fun e l' ih => Bool.casesOn (andCase (samePlaceB e.1 old.1) (samePlaceB e.2 old.2))
      (Option.map (List.cons e) ih) (some l')) l

/-- No block for no edge, one block for up to eight edges, else two. -/
def splitChunk (l : List (NatPoint × NatPoint)) : List EdgeChunk :=
  bif l.isEmpty then [] else bif Nat.ble l.length 8 then [(edgeSpan l, l)]
  else [(edgeSpan (l.take 4), l.take 4), (edgeSpan (l.drop 4), l.drop 4)]

/-- The block of the edge `old` without it, and the other blocks. -/
def takeEdge (old : NatPoint × NatPoint) (cover : List EdgeChunk) :
    Option (List (NatPoint × NatPoint) × List EdgeChunk) :=
  List.rec none
    (fun c rest ih =>
      Option.rec (Option.map (fun p => (p.1, c :: p.2)) ih) (fun l => some (l, rest))
        (Bool.casesOn (startsInSpanB c.1 old) none (dropEdge old c.2))) cover

/-- The blocks with the edges `new` for the edge `old`, the changed block first: moves follow
each other closely, so the next change is found at once. -/
def replaceEdge (old : NatPoint × NatPoint) (new : List (NatPoint × NatPoint))
    (cover : List EdgeChunk) : Option (List EdgeChunk) :=
  Option.map (fun p => splitChunk (new ++ p.1) ++ p.2) (takeEdge old cover)

/-- A closed list with a place in it: the vertices from the place on, those before it backwards,
and their number. -/
abbrev Cursor : Type := List NatPoint × List NatPoint × ℕ

/-- The closed list of a place, read from the place on. -/
def cursorList (c : Cursor) : List NatPoint := c.1 ++ c.2.1.reverse

/-- The number kept with a place is that of the vertices. -/
def IsCounted (c : Cursor) : Prop := c.2.2 = c.1.length + c.2.1.length

/-- The place moved on by `k` vertices. -/
def moveForward : ℕ → Cursor → Cursor
  | 0, c => c
  | k + 1, (a :: l, r, n) => moveForward k (l, a :: r, n)
  | k + 1, ([], r, n) => (r.reverse.rotate (k + 1), [], n)

/-- The place moved back by `k` vertices. -/
def moveBack : ℕ → Cursor → Cursor
  | 0, c => c
  | k + 1, (l, a :: r, n) => moveBack k (a :: l, r, n)
  | k + 1, (l, [], n) =>
    match l.reverse with
    | a :: r => moveBack k ([a], r, n)
    | [] => ([], [], n)

/-- The place moved on by `k` vertices, the shorter way round, with four of them ahead of it if
there are so many. -/
def turnCursor (k : ℕ) (c : Cursor) : Cursor :=
  let d := bif Nat.ble (Nat.mul 2 k) c.2.2 then moveForward k c
    else bif Nat.ble k c.2.2 then moveBack (Nat.sub c.2.2 k) c else moveForward k c
  match d.1 with
  | _ :: _ :: _ :: _ :: _ => d
  | _ => (cursorList d, [], d.2.2)

/-- The least corner of the box of a triangle. -/
def triangleLow (A B C : NatPoint) : NatPoint :=
  (leastOfThree A.1 B.1 C.1, leastOfThree A.2.1 B.2.1 C.2.1, leastOfThree A.2.2 B.2.2 C.2.2)

/-- The greatest corner of the box of a triangle. -/
def triangleHigh (A B C : NatPoint) : NatPoint :=
  (greatestOfThree A.1 B.1 C.1, greatestOfThree A.2.1 B.2.1 C.2.1,
    greatestOfThree A.2.2 B.2.2 C.2.2)

/-- The value of `k` at a number which is evaluated first, for the kernel. -/
def withNumber (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

/-- The value of `k` at a point whose coordinates are evaluated first. -/
def withPlace (P : NatPoint) (k : NatPoint → Bool) : Bool :=
  withNumber P.1 fun x => withNumber P.2.1 fun y => withNumber P.2.2 fun z => k (x, y, z)

/-- The vertex `C` may be put into the edge from `A` to `B`, checked on the blocks. -/
def canInsertFastB (K : ℕ) (cover : List EdgeChunk) (A B C : NatPoint) : Bool :=
  andCase (spansB K A B C)
    (withPlace (triangleLow A B C) fun lo =>
      withPlace (triangleHigh A B C) fun hi => coverClearB K A B C lo hi cover)

/-- The translate of an integer, read from its constructor for the kernel. -/
def shiftNumber (K : ℕ) (z : ℤ) : ℕ :=
  Int.casesOn z (fun n => Nat.add n K) (fun n => Nat.sub K (Nat.succ n))

/-- The translate of a point. -/
def shiftPlace (K : ℕ) (p : Point) : NatPoint :=
  (shiftNumber K p.1, shiftNumber K p.2.1, shiftNumber K p.2.2)

/-- The integer is at least `-K`. -/
def fitsNumberB (K : ℕ) (z : ℤ) : Bool := Int.casesOn z (fun _ => true) (fun n => Nat.blt n K)

/-- The translate of the point has no coordinate cut off. -/
def fitsB (K : ℕ) (p : Point) : Bool :=
  andCase (fitsNumberB K p.1) (andCase (fitsNumberB K p.2.1) (fitsNumberB K p.2.2))

/-- A step checked on the blocks, which follow it. -/
def stepFastB (K : ℕ) (S : List Cursor) (cover : List EdgeChunk) :
    Step → Option (List Cursor × List EdgeChunk)
  | .insert i k C =>
    match turnCursor k (S.getD i ([], [], 0)) with
    | (A :: B :: l, r, n) =>
      bif fitsB K C && canInsertFastB K cover A B (shiftPlace K C) then
        (replaceEdge (A, B) [(A, shiftPlace K C), (shiftPlace K C, B)] cover).map
          fun cover' => (S.set i (A :: shiftPlace K C :: B :: l, r, n + 1), cover')
      else none
    | _ => none
  | .delete i k =>
    match turnCursor k (S.getD i ([], [], 0)) with
    | (A :: C :: B :: D :: l, r, n + 1) =>
      (replaceEdge (A, C) [(A, B)] cover).bind fun cover₁ =>
        (replaceEdge (C, B) [] cover₁).bind fun cover₂ =>
          bif canInsertFastB K cover₂ A B C then some (S.set i (A :: B :: D :: l, r, n), cover₂)
          else none
    | _ => none

/-- A run checked on blocks. -/
def runFastB (K : ℕ) : List Step → List Cursor → List EdgeChunk → Option (List (List NatPoint))
  | [], S, _ => some (S.map cursorList)
  | s :: steps, S, cover =>
    match stepFastB K S cover s with
    | some (T, cover') => runFastB K steps T cover'
    | none => none

/-- The run from `S` ends in the state `T`, as checked with boxes. -/
def runsFastB (K : ℕ) (steps : List Step) (S T : List (List Point)) : Bool :=
  let S' := S.map (List.map (shiftPlace K))
  S.all (List.all · (fitsB K)) && T.all (List.all · (fitsB K)) &&
    match runFastB K steps (S'.map fun l => (l, [], l.length))
        (edgeBlocks (natEdges S').length (natEdges S')) with
    | some U => decide (U = T.map (List.map (shiftPlace K)))
    | none => false

/-- A point that fits is the point of its translate. -/
theorem fromNat_shiftPlace {K : ℕ} {p : Point} (h : fitsB K p = true) :
    fromNat K (shiftPlace K p) = p := by
  have key : ∀ z : ℤ, fitsNumberB K z = true → ((shiftNumber K z : ℕ) : ℤ) - K = z := by
    intro z hz
    cases z with
    | ofNat n => simp [shiftNumber, Nat.add_eq]
    | negSucc n =>
      simp only [fitsNumberB, Nat.blt_eq] at hz
      simp only [shiftNumber, Nat.sub_eq, Int.negSucc_eq]
      omega
  simp only [fitsB, andCase_eq, Bool.and_eq_true] at h
  simp only [fromNat, shiftPlace, key _ h.1, key _ h.2.1, key _ h.2.2]

/-- A state that fits is the state of its translate. -/
theorem fromNatState_shiftPlace {K : ℕ} {S : List (List Point)}
    (h : S.all (List.all · (fitsB K)) = true) :
    fromNatState K (S.map (List.map (shiftPlace K))) = S := by
  simp only [List.all_eq_true] at h
  simp only [fromNatState, List.map_map]
  refine (List.map_congr_left fun l hl => ?_).trans (List.map_id' S)
  simp only [Function.comp_apply, List.map_map]
  exact (List.map_congr_left fun p hp => fromNat_shiftPlace (h l hl p hp)).trans (List.map_id' l)

theorem leastOfThree_le (a b c : ℕ) :
    leastOfThree a b c ≤ a ∧ leastOfThree a b c ≤ b ∧ leastOfThree a b c ≤ c := by
  cases h₁ : Nat.blt a b <;> cases h₂ : Nat.blt b c <;> cases h₃ : Nat.blt a c <;>
    simp only [leastOfThree, h₁, h₂, h₃] <;>
    simp only [← Bool.not_eq_true, Nat.blt_eq] at h₁ h₂ h₃ <;> omega

theorem le_greatestOfThree (a b c : ℕ) :
    a ≤ greatestOfThree a b c ∧ b ≤ greatestOfThree a b c ∧ c ≤ greatestOfThree a b c := by
  cases h₁ : Nat.blt a b <;> cases h₂ : Nat.blt c a <;> cases h₃ : Nat.blt c b <;>
    simp only [greatestOfThree, h₁, h₂, h₃] <;>
    simp only [← Bool.not_eq_true, Nat.blt_eq] at h₁ h₂ h₃ <;> omega

/-- A segment off the interval of three values is beside them. -/
theorem besideNat_of_offInterval {a b c p q : ℕ}
    (h : offInterval (leastOfThree a b c) (greatestOfThree a b c) p q = true) :
    besideNat a b c p q = true := by
  obtain ⟨la, lb, lc⟩ := leastOfThree_le a b c
  obtain ⟨ua, ub, uc⟩ := le_greatestOfThree a b c
  simp only [offInterval, besideNat, andCase_eq] at h ⊢
  cases h₁ : Nat.blt (greatestOfThree a b c) p <;> cases h₂ : Nat.blt a p <;>
    simp only [h₁, Bool.and_eq_true, Nat.blt_eq] at h ⊢ <;>
    simp only [← Bool.not_eq_true, Nat.blt_eq] at h₁ h₂ <;> omega

/-- The vector product of differences is the difference of its two parts. -/
theorem vecProd_diff_fromNat (K : ℕ) (x x' y y' : NatPoint) :
    vecProd (diff (fromNat K x) (fromNat K x')) (diff (fromNat K y) (fromNat K y')) =
      diff (fromNat K (productPlus x x' y y')) (fromNat K (productPlus y y' x x')) := by
  simp only [vecProd, diff, fromNat, productPlus, crossPlus, Nat.add_eq, Nat.mul_eq,
    sub_sub_sub_cancel_right]
  push_cast
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A double product found on natural numbers separates. -/
theorem separatedBy_of_separatesTwice {K : ℕ} {x x' z z' A B C p q : NatPoint}
    (h : separatesTwice x x' z z' A B C p q = true) :
    SeparatedBy (vecProd (vecProd (diff (fromNat K B) (fromNat K A))
        (diff (fromNat K x) (fromNat K x'))) (diff (fromNat K z) (fromNat K z')))
      (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K p) (fromNat K q) := by
  rw [vecProd_diff_fromNat, vecProd_diff_fromNat]
  exact separatedBy_of_separatedAt (by simp [diff, fromNat]) h

/-- An end of the base that leaves the box separates by a coordinate. -/
theorem separatedBy_of_leavesBox {K : ℕ} {A B C p q : NatPoint}
    (h : leavesBox A B (triangleLow A B C) (triangleHigh A B C) p q = true) :
    ∃ w ∈ ([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List Point),
      SeparatedBy w (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K p) (fromNat K q) ∧
      SeparatedBy w (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K q) (fromNat K p) := by
  obtain ⟨a₁, a₂, a₃⟩ := A
  obtain ⟨b₁, b₂, b₃⟩ := B
  obtain ⟨c₁, c₂, c₃⟩ := C
  obtain ⟨p₁, p₂, p₃⟩ := p
  obtain ⟨q₁, q₂, q₃⟩ := q
  simp only [leavesBox, extremeInInterval, triangleLow, triangleHigh, orCase_eq, andCase_eq,
    Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, atBaseEnd_iff K] at h
  obtain ⟨he, h⟩ := h
  obtain ⟨l₁, l₁', l₁''⟩ := leastOfThree_le a₁ b₁ c₁
  obtain ⟨l₂, l₂', l₂''⟩ := leastOfThree_le a₂ b₂ c₂
  obtain ⟨l₃, l₃', l₃''⟩ := leastOfThree_le a₃ b₃ c₃
  obtain ⟨u₁, u₁', u₁''⟩ := le_greatestOfThree a₁ b₁ c₁
  obtain ⟨u₂, u₂', u₂''⟩ := le_greatestOfThree a₂ b₂ c₂
  obtain ⟨u₃, u₃', u₃''⟩ := le_greatestOfThree a₃ b₃ c₃
  rcases h with h | h | h
  · exact ⟨(0, 1, 0), by simp, Or.inr (Or.inl ⟨he, by simp [dot, fromNat]; omega⟩),
      Or.inr (Or.inr ⟨he, by simp [dot, fromNat]; omega⟩)⟩
  · exact ⟨(1, 0, 0), by simp, Or.inr (Or.inl ⟨he, by simp [dot, fromNat]; omega⟩),
      Or.inr (Or.inr ⟨he, by simp [dot, fromNat]; omega⟩)⟩
  · exact ⟨(0, 0, 1), by simp, Or.inr (Or.inl ⟨he, by simp [dot, fromNat]; omega⟩),
      Or.inr (Or.inr ⟨he, by simp [dot, fromNat]; omega⟩)⟩

/-- A segment that passes the test with the box is apart. -/
theorem apart_of_clearOfTriangle {K : ℕ} {A B C p q : NatPoint}
    (h : clearOfTriangle K A B C (triangleLow A B C) (triangleHigh A B C) p q = true) :
    Apart (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K p) (fromNat K q) := by
  rw [clearOfTriangle, orCase_eq, orCase_eq, orCase_eq, Bool.or_eq_true, Bool.or_eq_true,
    Bool.or_eq_true] at h
  have axis : ∀ {w : Point}, w ∈ ([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List Point) →
      w ∈ candidates (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K p) (fromNat K q) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [candidates]
  rcases h with h | h | h | h
  rotate_left
  · obtain ⟨w, hw, hw', -⟩ := separatedBy_of_leavesBox (K := K) h
    exact Or.inr (Or.inr ⟨w, axis hw, hw'⟩)
  · obtain ⟨w, hw, -, hw'⟩ := separatedBy_of_leavesBox (K := K) h
    exact Or.inr (Or.inr ⟨w, axis hw, hw'⟩)
  all_goals
    obtain ⟨a₁, a₂, a₃⟩ := A
    obtain ⟨b₁, b₂, b₃⟩ := B
    obtain ⟨c₁, c₂, c₃⟩ := C
    obtain ⟨p₁, p₂, p₃⟩ := p
    obtain ⟨q₁, q₂, q₃⟩ := q
  · simp only [apartQuick, baseApart, apartByDoubleProduct, orCase_eq, Bool.or_eq_true] at h
    rcases h with h | (h | h) | (h | h | h | h) | h
    · simp only [isBase, sameCoords, andCase_eq, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
    · exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatedByCross h⟩)
    iterate 4 exact Or.inr (Or.inr ⟨_, by simp [candidates], separatedBy_of_separatesTwice h⟩)
    exact apart_of_apartB h
  · simp only [offBox, triangleLow, triangleHigh, orCase_eq, Bool.or_eq_true] at h
    rcases h with h | h | h <;>
      exact apart_of_apartB (by simp [apartB, orCase_eq, besideNat_of_offInterval h])

/-- A segment in a box that is disjoint from an interval is off the interval. -/
theorem offInterval_of_disjoint {l h p q u v : ℕ} (hlh : l ≤ h) (hp : u ≤ p ∧ p ≤ v)
    (hq : u ≤ q ∧ q ≤ v) (hd : v < l ∨ h < u) : offInterval l h p q = true := by
  simp only [offInterval, andCase_eq]
  cases hb : Nat.blt h p
  · simp only [← Bool.not_eq_true, Nat.blt_eq] at hb
    simp only [Bool.and_eq_true, Nat.blt_eq]
    omega
  · simp only [Nat.blt_eq] at hb ⊢
    omega

/-- A segment in a box that is disjoint from the box of the triangle is off it. -/
theorem offBox_of_spansApartB {b : NatPoint × NatPoint} {A B C p q : NatPoint}
    (hp : SpanHolds b p) (hq : SpanHolds b q)
    (h : spansApartB b (triangleLow A B C, triangleHigh A B C) = true) :
    offBox (triangleLow A B C) (triangleHigh A B C) p q = true := by
  have hle : ∀ x y z : ℕ, leastOfThree x y z ≤ greatestOfThree x y z := fun x y z =>
    (leastOfThree_le x y z).1.trans (le_greatestOfThree x y z).1
  simp only [spansApartB_eq, Bool.or_eq_true, Nat.blt_eq] at h
  simp only [offBox, triangleLow, triangleHigh, orCase_eq, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨hp₁, hp₁'⟩, ⟨hp₂, hp₂'⟩, hp₃, hp₃'⟩ := hp
  obtain ⟨⟨hq₁, hq₁'⟩, ⟨hq₂, hq₂'⟩, hq₃, hq₃'⟩ := hq
  rcases h with h | h | h | h | h | h
  · exact Or.inl (offInterval_of_disjoint (hle _ _ _) ⟨hp₁, hp₁'⟩ ⟨hq₁, hq₁'⟩ (Or.inl h))
  · exact Or.inl (offInterval_of_disjoint (hle _ _ _) ⟨hp₁, hp₁'⟩ ⟨hq₁, hq₁'⟩ (Or.inr h))
  · exact Or.inr (Or.inl
      (offInterval_of_disjoint (hle _ _ _) ⟨hp₂, hp₂'⟩ ⟨hq₂, hq₂'⟩ (Or.inl h)))
  · exact Or.inr (Or.inl
      (offInterval_of_disjoint (hle _ _ _) ⟨hp₂, hp₂'⟩ ⟨hq₂, hq₂'⟩ (Or.inr h)))
  · exact Or.inr (Or.inr
      (offInterval_of_disjoint (hle _ _ _) ⟨hp₃, hp₃'⟩ ⟨hq₃, hq₃'⟩ (Or.inl h)))
  · exact Or.inr (Or.inr
      (offInterval_of_disjoint (hle _ _ _) ⟨hp₃, hp₃'⟩ ⟨hq₃, hq₃'⟩ (Or.inr h)))

/-- A block found clear is clear edge by edge. -/
theorem of_chunkClearB {K : ℕ} {A B C lo hi : NatPoint} : ∀ {l : List (NatPoint × NatPoint)},
    chunkClearB K A B C lo hi l = true → ∀ e ∈ l, clearOfTriangle K A B C lo hi e.1 e.2 = true
  | [], _ => by simp
  | e :: l, h => by
    change andCase (clearOfTriangle K A B C lo hi e.1 e.2) (chunkClearB K A B C lo hi l) = true at h
    rw [andCase_eq, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2 ⟨h.1, of_chunkClearB h.2⟩

/-- Blocks found clear have only edges apart from the triangle. -/
theorem apart_of_coverClearB {K : ℕ} {A B C : NatPoint} : ∀ {cover : List EdgeChunk},
    (∀ c ∈ cover, c.1 = edgeSpan c.2) →
    coverClearB K A B C (triangleLow A B C) (triangleHigh A B C) cover = true →
      ∀ e ∈ coveredEdges cover,
        Apart (fromNat K A) (fromNat K B) (fromNat K C) (fromNat K e.1) (fromNat K e.2)
  | [], _, _ => by simp [coveredEdges]
  | c :: cover, hc, h => by
    change andCase (orCase (spansApartB c.1 (triangleLow A B C, triangleHigh A B C))
      (chunkClearB K A B C (triangleLow A B C) (triangleHigh A B C) c.2))
      (coverClearB K A B C (triangleLow A B C) (triangleHigh A B C) cover) = true at h
    simp only [andCase_eq, orCase_eq, Bool.and_eq_true, Bool.or_eq_true] at h
    intro e he
    simp only [coveredEdges, List.flatMap_cons, List.mem_append] at he
    rcases he with he | he
    · refine apart_of_clearOfTriangle ?_
      rcases h.1 with hs | hl
      · obtain ⟨hp, hq⟩ := spanHolds_edgeSpan e he
        rw [← hc c List.mem_cons_self] at hp hq
        rw [clearOfTriangle, orCase_eq, offBox_of_spansApartB hp hq hs, Bool.true_or]
      · exact of_chunkClearB hl e he
    · exact apart_of_coverClearB (fun d hd => hc d (List.mem_cons_of_mem c hd)) h.2 e he

/-- Dropping an edge loses that edge alone. -/
theorem perm_of_dropEdge {old : NatPoint × NatPoint} :
    ∀ {l l' : List (NatPoint × NatPoint)}, dropEdge old l = some l' → (old :: l').Perm l
  | [], _, h => by simp [dropEdge] at h
  | e :: l, l', h => by
    change Bool.casesOn (andCase (samePlaceB e.1 old.1) (samePlaceB e.2 old.2))
      (Option.map (List.cons e) (dropEdge old l)) (some l) = some l' at h
    cases hb : andCase (samePlaceB e.1 old.1) (samePlaceB e.2 old.2) <;> simp only [hb] at h
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (List.Perm.swap _ _ _).trans ((perm_of_dropEdge hm).cons e)
    · simp only [andCase_eq, Bool.and_eq_true, samePlaceB, sameCoords, Nat.beq_eq] at hb
      obtain rfl : e = old :=
        Prod.ext (Prod.ext hb.1.1 (Prod.ext hb.1.2.1 hb.1.2.2))
          (Prod.ext hb.2.1 (Prod.ext hb.2.2.1 hb.2.2.2))
      rw [Option.some.inj h]

/-- Splitting keeps the edges. -/
theorem isEdgeCover_splitChunk (l : List (NatPoint × NatPoint)) :
    (∀ c ∈ splitChunk l, c.1 = edgeSpan c.2) ∧ coveredEdges (splitChunk l) = l := by
  cases l with
  | nil => simp [splitChunk, coveredEdges]
  | cons e m =>
    simp only [splitChunk, List.isEmpty_cons, cond_false]
    cases Nat.ble (e :: m).length 8 <;> simp [coveredEdges]

/-- Taking an edge out of its block loses that edge alone. -/
theorem perm_of_takeEdge {old : NatPoint × NatPoint} : ∀ {cover : List EdgeChunk}
    {p : List (NatPoint × NatPoint) × List EdgeChunk}, takeEdge old cover = some p →
      (∀ c ∈ p.2, c ∈ cover) ∧ (old :: (p.1 ++ coveredEdges p.2)).Perm (coveredEdges cover)
  | [], _, h => by simp [takeEdge] at h
  | c :: cover, p, h => by
    change Option.rec (Option.map (fun p => (p.1, c :: p.2)) (takeEdge old cover))
      (fun l => some (l, cover))
      (Bool.casesOn (startsInSpanB c.1 old) none (dropEdge old c.2)) = some p at h
    cases hd : (Bool.casesOn (startsInSpanB c.1 old) none (dropEdge old c.2) :
        Option (List (NatPoint × NatPoint))) <;> simp only [hd] at h
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hm₁, hm₂⟩ := perm_of_takeEdge hm
      refine ⟨List.forall_mem_cons.2 ⟨List.mem_cons_self,
        fun d hd => List.mem_cons_of_mem _ (hm₁ d hd)⟩, ?_⟩
      simp only [coveredEdges, List.flatMap_cons] at hm₂ ⊢
      exact ((List.perm_append_comm_assoc _ _ _).cons old).trans
        (List.perm_middle.symm.trans (hm₂.append_left c.2))
    · next l =>
      obtain rfl := Option.some.inj h
      refine ⟨fun d hd' => List.mem_cons_of_mem c hd', ?_⟩
      cases hb : startsInSpanB c.1 old <;> simp [hb] at hd
      simpa [coveredEdges] using (perm_of_dropEdge hd).append_right _

/-- Replacing an edge changes the blocks by that edge and the new ones alone. -/
theorem perm_of_replaceEdge {old : NatPoint × NatPoint} {new : List (NatPoint × NatPoint)}
    {cover cover' : List EdgeChunk} (h : replaceEdge old new cover = some cover')
    (hc : ∀ c ∈ cover, c.1 = edgeSpan c.2) :
    (∀ c ∈ cover', c.1 = edgeSpan c.2) ∧
      (old :: coveredEdges cover').Perm (new ++ coveredEdges cover) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hmem, hperm⟩ := perm_of_takeEdge hp
  obtain ⟨hs₁, hs₂⟩ := isEdgeCover_splitChunk (new ++ p.1)
  refine ⟨fun d hd => (List.mem_append.1 hd).elim (hs₁ d) fun hd' => hc d (hmem d hd'), ?_⟩
  simp only [coveredEdges, List.flatMap_append] at hs₂ hperm ⊢
  rw [hs₂, List.append_assoc]
  exact (List.perm_middle (l₁ := new)).symm.trans (hperm.append_left new)

/-- Moving on is rotation. -/
theorem cursorList_moveForward : ∀ (k : ℕ) (c : Cursor), IsCounted c →
    IsCounted (moveForward k c) ∧ cursorList (moveForward k c) = (cursorList c).rotate k
  | 0, c, h => ⟨h, by simp [moveForward]⟩
  | k + 1, (a :: l, r, n), h => by
    obtain ⟨h₁, h₂⟩ := cursorList_moveForward k (l, a :: r, n)
      (by simp only [IsCounted, List.length_cons] at h ⊢; omega)
    refine ⟨by simpa [moveForward] using h₁, ?_⟩
    simpa [moveForward, cursorList, List.rotate_cons_succ, List.append_assoc] using h₂
  | k + 1, ([], r, n), h => by
    refine ⟨?_, by simp [moveForward, cursorList]⟩
    simpa [moveForward, IsCounted] using h

/-- Moving back undoes rotation. -/
theorem cursorList_moveBack : ∀ (k : ℕ) (c : Cursor), IsCounted c →
    IsCounted (moveBack k c) ∧ (cursorList (moveBack k c)).rotate k = cursorList c
  | 0, c, h => ⟨h, by simp [moveBack]⟩
  | k + 1, (l, a :: r, n), h => by
    obtain ⟨h₁, h₂⟩ := cursorList_moveBack k (a :: l, r, n)
      (by simp only [IsCounted, List.length_cons] at h ⊢; omega)
    refine ⟨by simpa [moveBack] using h₁, ?_⟩
    rw [moveBack, ← List.rotate_rotate, h₂]
    simp [cursorList, List.rotate_cons_succ, List.append_assoc]
  | k + 1, (l, [], n), h => by
    cases hl : l.reverse with
    | nil => exact ⟨by simpa [moveBack, hl, IsCounted, List.reverse_eq_nil_iff.1 hl] using h,
        by simp [moveBack, cursorList, List.reverse_eq_nil_iff.1 hl]⟩
    | cons a r =>
      obtain rfl := List.reverse_eq_iff.1 hl
      obtain ⟨h₁, h₂⟩ := cursorList_moveBack k ([a], r, n)
        (by simp only [IsCounted, List.length_reverse, List.length_cons, List.length_nil] at h ⊢
            omega)
      refine ⟨by simpa [moveBack, hl] using h₁, ?_⟩
      simp only [moveBack, hl]
      rw [← List.rotate_rotate, h₂]
      simp [cursorList, List.rotate_cons_succ]

/-- A turn of a place is a rotation of its list. -/
theorem cursorList_turnCursor (k : ℕ) (c : Cursor) (h : IsCounted c) :
    IsCounted (turnCursor k c) ∧ cursorList (turnCursor k c) = (cursorList c).rotate k := by
  have key : ∀ d : Cursor, IsCounted d → cursorList d = (cursorList c).rotate k →
      let e : Cursor := match d.1 with
        | _ :: _ :: _ :: _ :: _ => d
        | _ => (cursorList d, [], d.2.2)
      IsCounted e ∧ cursorList e = (cursorList c).rotate k := by
    intro d hd he
    dsimp only
    split
    · exact ⟨hd, he⟩
    · exact ⟨by simpa [IsCounted, cursorList] using hd, by simpa [cursorList] using he⟩
  obtain ⟨hf, hf'⟩ := cursorList_moveForward k c h
  obtain ⟨hb, hb'⟩ := cursorList_moveBack (c.2.2 - k) c h
  cases h₁ : Nat.ble (2 * k) c.2.2
  · cases h₂ : Nat.ble k c.2.2
    · simpa [turnCursor, h₁, h₂] using key _ hf hf'
    · have hk : k ≤ c.2.2 := Nat.le_of_ble_eq_true h₂
      have hlen : c.2.2 = (cursorList (moveBack (c.2.2 - k) c)).length := by
        have := congrArg List.length hb'
        simp only [List.length_rotate, cursorList, List.length_append, List.length_reverse]
          at this ⊢
        simp only [IsCounted] at h
        omega
      have he : cursorList (moveBack (c.2.2 - k) c) = (cursorList c).rotate k := by
        generalize moveBack (c.2.2 - k) c = d at hb' hlen
        rw [← hb', List.rotate_rotate, Nat.sub_add_cancel hk, hlen, List.rotate_length]
      simpa [turnCursor, h₁, h₂] using key _ hb he
  · simpa [turnCursor, h₁] using key _ hf hf'

/-- The edges of a state apart from those of the list number `i`. -/
theorem perm_natEdges_set : ∀ {S : List (List NatPoint)} {i : ℕ}, i < S.length →
    ∀ L, (natEdges (S.set i L)).Perm (cycleEdges L ++ natEdges (S.eraseIdx i))
  | [], i, h, _ => absurd h (Nat.not_lt_zero i)
  | L₀ :: S, 0, _, L => by simp [natEdges, cycleEdges]
  | L₀ :: S, i + 1, h, L => by
    simp only [List.set_cons_succ, List.eraseIdx_cons_succ, natEdges, List.flatMap_cons]
    exact ((perm_natEdges_set (by simpa using h) L).append_left _).trans
      (List.perm_append_comm_assoc _ _ _)

/-- A turned closed list has the same edges. -/
theorem perm_cycleEdges_rotate (L : List NatPoint) (k : ℕ) :
    (cycleEdges (L.rotate k)).Perm (cycleEdges L) := by
  have e : cycleEdges (L.rotate k) = (cycleEdges L).rotate k := by
    simp only [cycleEdges, List.zip]
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate,
      Nat.add_comm]
  rw [e]
  exact List.rotate_perm _ _

/-- The places stand for the state. -/
def IsPlaced (P : List Cursor) (S : List (List NatPoint)) : Prop :=
  P.map cursorList = S ∧ ∀ c ∈ P, IsCounted c

/-- The list met by a step is in the state, with the edges of its turn. -/
theorem perm_natEdges_of_turnCursor {P : List Cursor} {S : List (List NatPoint)} {i k : ℕ}
    {A : NatPoint} {l r : List NatPoint} {n : ℕ} (hP : IsPlaced P S)
    (h : turnCursor k (P.getD i ([], [], 0)) = (A :: l, r, n)) :
    i < S.length ∧ (S.getD i []).rotate k = A :: (l ++ r.reverse) ∧
      n = l.length + 1 + r.length ∧
      (natEdges S).Perm (cycleEdges (A :: (l ++ r.reverse)) ++ natEdges (S.eraseIdx i)) := by
  obtain ⟨rfl, hc⟩ := hP
  have hget : (P.map cursorList).getD i [] = cursorList (P.getD i ([], [], 0)) :=
    List.getD_map (l := P) (f := cursorList) (d := ([], [], 0)) (n := i)
  have hcount : IsCounted (P.getD i ([], [], 0)) := by
    rcases lt_or_ge i P.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact hc _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]
      rfl
  obtain ⟨hn, hrot⟩ := cursorList_turnCursor k _ hcount
  rw [h] at hn hrot
  simp only [IsCounted, List.length_cons] at hn
  rw [← hget] at hrot
  simp only [cursorList, List.cons_append] at hrot
  have hi : i < (P.map cursorList).length := by
    by_contra hi
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at hrot
    simp at hrot
  refine ⟨hi, hrot.symm, hn, ?_⟩
  have hset := perm_natEdges_set hi ((P.map cursorList).getD i [])
  rw [List.getD_eq_getElem _ _ hi, List.set_getElem_self] at hset
  rw [List.getD_eq_getElem _ _ hi] at hrot
  rw [hrot]
  exact hset.trans ((perm_cycleEdges_rotate _ k).symm.append_right _)

/-- An insertion allowed on the blocks is allowed. -/
theorem canInsert_of_canInsertFastB {K : ℕ} {S : List (List NatPoint)} {cover : List EdgeChunk}
    {A B C : NatPoint} (hS : IsEdgeCover cover S) (h : canInsertFastB K cover A B C = true) :
    CanInsert (fromNatState K S) (fromNat K A) (fromNat K B) (fromNat K C) := by
  have e : ∀ (P : NatPoint) (k : NatPoint → Bool), withPlace P k = k P := fun P k => by
    obtain ⟨x, y, z⟩ := P
    have e' : ∀ n (f : ℕ → Bool), withNumber n f = f n := fun n f => by cases n <;> rfl
    simp only [withPlace, e']
  simp only [canInsertFastB, e, spansB, andCase_eq, orCase_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1.elim (fun h' => Or.inl (vecProd_ne_zero_of_crossNonzero h')) id, fun e he => ?_⟩
  rw [allEdges_fromNatState, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact apart_of_coverClearB hS.1 h.2 e' (hS.2.mem_iff.2 he')

/-- A step checked on blocks is a checked step, and the blocks follow it. -/
theorem applyStep_eq_some_of_stepFastB {K : ℕ} {P Q : List Cursor} {S : List (List NatPoint)}
    {cover cover' : List EdgeChunk} {s : Step} (hP : IsPlaced P S) (hS : IsEdgeCover cover S)
    (h : stepFastB K P cover s = some (Q, cover')) :
    ∃ T, applyStep (fromNatState K S) s = some (fromNatState K T) ∧ IsPlaced Q T ∧
      IsEdgeCover cover' T := by
  have hget : ∀ i k, ((fromNatState K S).getD i []).rotate k =
      ((S.getD i []).rotate k).map (fromNat K) := by
    intro i k
    rw [List.map_rotate, fromNatState, ← List.getD_map (f := List.map (fromNat K))]
    rfl
  have hplace : ∀ (i : ℕ) (c : Cursor), IsCounted c →
      IsPlaced (P.set i c) (S.set i (cursorList c)) := fun i c hc =>
    ⟨by rw [List.map_set, hP.1], fun d hd =>
      (List.mem_or_eq_of_mem_set hd).elim (hP.2 d) fun e => e ▸ hc⟩
  cases s with
  | insert i k C =>
    simp only [stepFastB] at h
    split at h
    · next A B l r n heq =>
      rw [cond_eq_ite] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨hspan, hperm⟩ := perm_of_replaceEdge hm hS.1
        obtain ⟨hi, hrot, hn, hold⟩ := perm_natEdges_of_turnCursor hP heq
        simp only [List.cons_append] at hrot hold
        refine ⟨S.set i (A :: shiftPlace K C :: B :: (l ++ r.reverse)), ?_, ?_, hspan, ?_⟩
        · have hins := canInsert_of_canInsertFastB hS hc.2
          rw [fromNat_shiftPlace hc.1] at hins
          simp only [applyStep, hget, hrot, List.map_cons]
          rw [if_pos hins]
          simp only [fromNatState, List.map_set, List.map_cons, fromNat_shiftPlace hc.1]
        · exact hplace i (A :: shiftPlace K C :: B :: l, r, n + 1)
            (by simp only [IsCounted, List.length_cons] at hn ⊢; omega)
        · refine List.Perm.cons_inv (a := (A, B)) ((hperm.trans
            ((hS.2.trans hold).append_left _)).trans ?_)
          refine List.Perm.trans ?_ ((perm_natEdges_set hi _).cons _).symm
          simp only [cycleEdges, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
            List.nil_append, List.zip_cons_cons]
          exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
      · simp at h
    · simp at h
  | delete i k =>
    simp only [stepFastB] at h
    split at h
    · next A C B D l r n heq =>
      obtain ⟨m₁, hm₁, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨m₂, hm₂, h⟩ := Option.bind_eq_some_iff.1 h
      rw [cond_eq_ite] at h
      split at h
      · next hc =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨hspan₁, hperm₁⟩ := perm_of_replaceEdge hm₁ hS.1
        obtain ⟨hspan₂, hperm₂⟩ := perm_of_replaceEdge hm₂ hspan₁
        obtain ⟨hi, hrot, hn, hold⟩ := perm_natEdges_of_turnCursor hP heq
        simp only [List.cons_append] at hrot hold
        have hT : IsEdgeCover m₂ (S.set i (A :: B :: D :: (l ++ r.reverse))) := by
          refine ⟨hspan₂, List.Perm.cons_inv (a := (C, B)) (List.Perm.cons_inv (a := (A, C))
            (((hperm₂.cons (A, C)).trans (hperm₁.trans ((hS.2.trans hold).append_left _))).trans
              ?_))⟩
          refine List.Perm.trans ?_ (((perm_natEdges_set hi _).cons _).cons _).symm
          simp only [cycleEdges, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
            List.nil_append, List.zip_cons_cons]
          exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
        refine ⟨_, ?_, hplace i (A :: B :: D :: l, r, n)
          (by simp only [IsCounted, List.length_cons] at hn ⊢; omega), hT⟩
        have hins := canInsert_of_canInsertFastB hT hc
        have hset : fromNatState K (S.set i (A :: B :: D :: (l ++ r.reverse))) =
            (fromNatState K S).set i (fromNat K A :: fromNat K B :: fromNat K D ::
              (l ++ r.reverse).map (fromNat K)) := by
          simp only [fromNatState, List.map_set, List.map_cons]
        rw [hset] at hins
        simp only [applyStep, hget, hrot, List.map_cons]
        rw [if_pos hins]
        simp only [cursorList, List.cons_append, hset]
      · simp at h
    · simp at h

/-- A run checked on blocks is a checked run of translated states. -/
theorem eq_some_of_runFastB {K : ℕ} : ∀ {steps : List Step} {P : List Cursor}
    {S U : List (List NatPoint)} {cover : List EdgeChunk}, IsPlaced P S → IsEdgeCover cover S →
    runFastB K steps P cover = some U → run steps (fromNatState K S) = some (fromNatState K U)
  | [], _, _, _, _, hP, _, h => by
    simp only [runFastB, Option.some.injEq] at h
    rw [run, ← h, hP.1]
  | s :: steps, P, S, U, cover, hP, hS, h => by
    simp only [runFastB] at h
    split at h
    · next Q cover' hU =>
      obtain ⟨T, h₁, h₂, h₃⟩ := applyStep_eq_some_of_stepFastB hP hS hU
      rw [run, h₁, Option.bind_some]
      exact eq_some_of_runFastB h₂ h₃ h
    · simp at h

/-- The first blocks hold the edges. -/
theorem isEdgeCover_edgeBlocks : ∀ (fuel : ℕ) (l : List (NatPoint × NatPoint)),
    (∀ c ∈ edgeBlocks fuel l, c.1 = edgeSpan c.2) ∧ coveredEdges (edgeBlocks fuel l) = l
  | 0, l => by simp [edgeBlocks, coveredEdges]
  | fuel + 1, l => by
    obtain ⟨h₁, h₂⟩ := isEdgeCover_edgeBlocks fuel (l.drop 4)
    simp only [edgeBlocks]
    cases (l.drop 4).isEmpty
    · simp only [cond_false, coveredEdges, List.flatMap_cons] at h₂ ⊢
      exact ⟨List.forall_mem_cons.2 ⟨rfl, h₁⟩, by rw [h₂, List.take_append_drop]⟩
    · simp [coveredEdges]

/-- **A run checked with boxes is a checked run.** -/
theorem eq_some_of_runsFastB {K : ℕ} {steps : List Step} {S T : List (List Point)}
    (h : runsFastB K steps S T = true) : run steps S = some T := by
  simp only [runsFastB, Bool.and_eq_true] at h
  obtain ⟨⟨hS, hT⟩, h⟩ := h
  split at h
  · next U hU =>
    rw [decide_eq_true_eq] at h
    rw [← fromNatState_shiftPlace hS, ← fromNatState_shiftPlace hT, ← h]
    obtain ⟨h₁, h₂⟩ := isEdgeCover_edgeBlocks (natEdges (S.map (List.map (shiftPlace K)))).length
      (natEdges (S.map (List.map (shiftPlace K))))
    exact eq_some_of_runFastB ⟨by simp [List.map_map, Function.comp_def, cursorList],
      fun c hc => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
        simp [IsCounted]⟩ ⟨h₁, by rw [h₂]⟩ hU
  · simp at h

end FarFloer.HaydenSundberg
