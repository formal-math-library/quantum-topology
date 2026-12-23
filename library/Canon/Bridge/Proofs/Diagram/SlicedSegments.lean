import Canon.Bridge.Proofs.Diagram.SlicedWord
import Canon.Lemmas.Diagram.SlicedEnds

/-!
# Segments of the strands of a bottom tangle diagram

A segment is a list of entrances at which a strand enters one piece after the other. At a point
of a line the directed strand is about to enter the piece above or below the point, and through a
piece it goes from the entrance at one point to that at another.

## Main definitions

* `Diagram.Sliced.pointDir T m`: the direction of the strand at a point, as an end of a slice.
* `Diagram.Sliced.pointEnt T m`: the entrance that the directed strand at a point goes on to.
* `Diagram.Sliced.IsSegment w e l e'`: the strand that is about to enter at `e` runs through the
  entrances `l` and is then about to enter at `e'`.

## Main results

* `Diagram.Sliced.IsBottomTangle.oriented`: the directions fit every piece.
* `Diagram.Sliced.IsBottomTangle.not_isSegment_loop`: no segment closes up.
* `Diagram.Sliced.IsBottomTangle.eq_orbit_of_isSegment`: a segment from a base point that runs
  down to the bottom line is the component.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle

/-- The direction of the strand at a point of a line. -/
def pointDir (T : List (List Elementary)) (m : ℕ) (pt : ℕ × ℕ) : TangleEnd Unit :=
  ((), lineUp T m pt.1 pt.2)

/-- The entrance at which the directed strand at a point of a line goes on. -/
def pointEnt (T : List (List Elementary)) (m : ℕ) (pt : ℕ × ℕ) : ℕ × Bool × ℕ :=
  if lineUp T m pt.1 pt.2 then (pt.1 - 1, false, pt.2) else (pt.1, true, pt.2)

/-- The strand about to enter at `e` runs through the entrances `l`, all of pieces of the word,
and is then about to enter at `e'`. -/
def IsSegment (w : List (List Elementary)) :
    ℕ × Bool × ℕ → List (ℕ × Bool × ℕ) → ℕ × Bool × ℕ → Prop
  | e, [], e' => e = e'
  | e, x :: l, e' => x = e ∧ x.1 < w.length ∧ IsSegment w (next w x) l e'

/-- Segments compose. -/
theorem IsSegment.append {w : List (List Elementary)} {e e' e'' : ℕ × Bool × ℕ}
    {l l' : List (ℕ × Bool × ℕ)} (h : IsSegment w e l e') (h' : IsSegment w e' l' e'') :
    IsSegment w e (l ++ l') e'' := by
  induction l generalizing e with
  | nil => exact (show e = e' from h) ▸ h'
  | cons x l ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The segment through one piece. -/
theorem isSegment_singleton {w : List (List Elementary)} {x : ℕ × Bool × ℕ}
    (hx : x.1 < w.length) : IsSegment w x [x] (next w x) :=
  ⟨rfl, hx, rfl⟩

/-- The entrances of a segment lie in the word. -/
theorem IsSegment.lt_length {w : List (List Elementary)} {e e' x : ℕ × Bool × ℕ}
    {l : List (ℕ × Bool × ℕ)} (h : IsSegment w e l e') (hx : x ∈ l) : x.1 < w.length := by
  induction l generalizing e with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.2.1, ih h.2.2 hx]

/-- The entrance after one of a segment is on the segment or is the one that follows it. -/
theorem IsSegment.next_mem {w : List (List Elementary)} {e e' x : ℕ × Bool × ℕ}
    {l : List (ℕ × Bool × ℕ)} (h : IsSegment w e l e') (hx : x ∈ l) :
    next w x ∈ l ∨ next w x = e' := by
  induction l generalizing e with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · cases l with
      | nil => exact Or.inr h.2.2
      | cons z l => exact Or.inl (List.mem_cons_of_mem _ (h.2.2.1 ▸ List.mem_cons_self))
    · rcases ih h.2.2 hx with h' | h'
      exacts [Or.inl (List.mem_cons_of_mem _ h'), Or.inr h']

/-- Two segments with the same start that both end below the word are equal. -/
theorem IsSegment.unique {w : List (List Elementary)} {e a b : ℕ × Bool × ℕ}
    {l l' : List (ℕ × Bool × ℕ)} (h : IsSegment w e l a) (h' : IsSegment w e l' b)
    (ha : w.length ≤ a.1) (hb : w.length ≤ b.1) : l = l' ∧ a = b := by
  induction l generalizing e l' with
  | nil =>
    cases l' with
    | nil => exact ⟨rfl, (show e = a from h).symm.trans h'⟩
    | cons y l' =>
      obtain rfl : e = a := h
      obtain ⟨rfl, hy, -⟩ := h'
      omega
  | cons x l ih =>
    cases l' with
    | nil =>
      obtain rfl : e = b := h'
      obtain ⟨rfl, hx, -⟩ := h
      omega
    | cons y l' =>
      obtain ⟨rfl, -, h⟩ := h
      obtain ⟨rfl, -, h'⟩ := h'
      obtain ⟨rfl, rfl⟩ := ih h h'
      exact ⟨rfl, rfl⟩

/-- A list of entrances each followed by the next is a segment. -/
theorem isSegment_of_isChain {w : List (List Elementary)} :
    ∀ {l : List (ℕ × Bool × ℕ)} {e z : ℕ × Bool × ℕ}, l.head? = some e →
      l.IsChain (fun g g' => next w g = g') → (∀ x ∈ l, x.1 < w.length) →
      l.getLast? = some z → IsSegment w e l (next w z)
  | [], _, _, h, _, _, _ => by simp at h
  | [x], e, z, h, _, hlt, hlast => by
    obtain rfl : x = e := by simpa using h
    obtain rfl : x = z := by simpa using hlast
    exact isSegment_singleton (hlt x (by simp))
  | x :: y :: l, e, z, h, hc, hlt, hlast => by
    obtain rfl : x = e := by simpa using h
    obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 hc
    refine ⟨rfl, hlt x (by simp), ?_⟩
    exact isSegment_of_isChain (by simp [hxy]) hc (fun a ha => hlt a (List.mem_cons_of_mem _ ha))
      (by simpa using hlast)

namespace Piece

variable {P : Piece} {T : List (List Elementary)}

/-- The end of a piece with the number `loc` on the side `side`. -/
def endOf (P : Piece) (side : Bool) (loc : ℕ) : ℕ × Bool × ℕ :=
  (P.row, side, simpleEnds P.left side + loc)

/-- The point of an end of a piece. -/
def pointOf (P : Piece) (side : Bool) (loc : ℕ) : ℕ × ℕ :=
  if side then P.upperPoint loc else P.lowerPoint loc

/-- The ends of a piece of a word are ends of its pieces. -/
theorem Mem.isEnd (h : P.Mem T) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    IsEnd T (P.endOf side loc) :=
  isEnd_of_piece h side hl

/-- The row of a piece of a word. -/
theorem Mem.row_lt (h : P.Mem T) : P.row < T.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- The strand through a piece of a word. -/
theorem Mem.exit_endOf (h : P.Mem T) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    Sliced.exit T (P.endOf side loc) =
      P.endOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2 :=
  exit_eq T P.row P.left P.right P.kind h side loc hl

/-- The piece at an end of a piece of a word. -/
theorem Mem.pieceAt_endOf (h : P.Mem T) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    pieceAt T (P.endOf side loc) = some (P.left.length, P.kind, loc) :=
  pieceAt_eq T P.row P.left P.right P.kind h side loc hl

/-- The direction at an end is that at its point. -/
theorem endUp_endOf (P : Piece) (T : List (List Elementary)) (m : ℕ) (side : Bool) (loc : ℕ) :
    IsBottomTangle.endUp T m (P.endOf side loc) = (pointDir T m (P.pointOf side loc)).2 := by
  cases side <;> rfl

end Piece

namespace IsBottomTangle

variable {T : List (List Elementary)} {m : ℕ} {P : Piece}

/-- The directions at the two ends of a strand of a piece. -/
theorem dir_through (hT : IsBottomTangle T m) (h : P.Mem T) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) :
    (pointDir T m (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)).2 =
      if (P.kind.through (side, loc)).1 = side then !(pointDir T m (P.pointOf side loc)).2
      else (pointDir T m (P.pointOf side loc)).2 := by
  have key := hT.lineUp_through (h.isEnd hl)
  rwa [h.exit_endOf hl, P.endUp_endOf, P.endUp_endOf] at key

/-- The directions fit every piece. -/
theorem oriented (hT : IsBottomTangle T m) (h : P.Mem T) : P.Oriented (pointDir T m) := by
  have key := fun side loc hl => hT.dir_through h (side := side) (loc := loc) hl
  obtain ⟨j, l, e, r⟩ := P
  cases e
  case id =>
    have := key false 0 Nat.one_pos
    exact Prod.ext rfl (by simpa [Piece.pointOf, Elementary.through] using this.symm)
  case max =>
    have := key false 0 Nat.two_pos
    exact Prod.ext rfl (by simpa [Piece.pointOf, Elementary.through, TangleEnd.flip] using this)
  case min =>
    have := key true 0 Nat.two_pos
    exact Prod.ext rfl (by simpa [Piece.pointOf, Elementary.through, TangleEnd.flip] using this)
  all_goals
    have h₀ := key false 0 Nat.two_pos
    have h₁ := key false 1 Nat.one_lt_two
    exact ⟨Prod.ext rfl (by simpa [Piece.pointOf, Elementary.through] using h₀.symm),
      Prod.ext rfl (by simpa [Piece.pointOf, Elementary.through] using h₁.symm)⟩

end IsBottomTangle

namespace Piece

/-- Where the directed strand at a point of a piece goes: from a lower point upwards, and from an
upper one downwards, into the piece at that end. -/
theorem pointEnt_of_enters (P : Piece) (T : List (List Elementary)) (m : ℕ) {side : Bool}
    {loc : ℕ} (hd : (pointDir T m (P.pointOf side loc)).2 = !side) :
    pointEnt T m (P.pointOf side loc) = P.endOf side loc := by
  cases side <;>
    simp [pointDir, pointOf, upperPoint, lowerPoint] at hd <;>
    simp [pointEnt, pointOf, endOf, upperPoint, lowerPoint, hd]

/-- Where the directed strand at a point of a piece goes when it leaves the piece there. -/
theorem pointEnt_of_leaves (P : Piece) (T : List (List Elementary)) (m : ℕ) {side : Bool}
    {loc : ℕ} (hd : (pointDir T m (P.pointOf side loc)).2 = side) :
    pointEnt T m (P.pointOf side loc) = Sliced.cross (P.endOf side loc) := by
  cases side <;>
    simp [pointDir, pointOf, upperPoint, lowerPoint] at hd <;>
    simp [pointEnt, pointOf, endOf, upperPoint, lowerPoint, Sliced.cross, hd]

end Piece

namespace IsBottomTangle

variable {T : List (List Elementary)} {m : ℕ} {P : Piece}

/-- The directed strand that enters a piece leaves it at the other end of its strand: the
segment through the piece. -/
theorem isSegment_through (hT : IsBottomTangle T m) (h : P.Mem T) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) (hd : (pointDir T m (P.pointOf side loc)).2 = !side) :
    IsSegment T (pointEnt T m (P.pointOf side loc)) [P.endOf side loc]
      (pointEnt T m (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)) := by
  rw [P.pointEnt_of_enters T m hd]
  have hleave : (pointDir T m
      (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)).2 =
      (P.kind.through (side, loc)).1 := by
    rw [hT.dir_through h hl, hd]
    generalize (P.kind.through (side, loc)).1 = s
    cases s <;> cases side <;> rfl
  rw [P.pointEnt_of_leaves T m hleave]
  have := isSegment_singleton (w := T) (x := P.endOf side loc) h.row_lt
  rwa [next, h.exit_endOf hl] at this

/-- The component that starts at a base point, as a segment. -/
theorem isSegment_orbit (hT : IsBottomTangle T m) {j : ℕ} (hj : j < m) :
    IsSegment T (T.length - 1, false, 2 * j + 1) (orbit T (T.length - 1, false, 2 * j + 1))
      (T.length, true, 2 * j) := by
  have hscan := chainInv_scan T (2 * m) hT.1
  obtain ⟨path, -, -, -, -, -, -, hpath, -⟩ := hT.exists_pathOK_of_scan hscan.1 hscan.2
  have h := hpath ⟨j, hj⟩
  rw [(h.1.orbit_eq hT.1 h.2).1]
  obtain ⟨⟨ev₀, hh, he₀⟩, ⟨ev₁, hl, he₁⟩, hc, hat⟩ := h.1
  rw [upEnt_zero] at he₀
  rw [downEnt_zero] at he₁
  rw [← he₁]
  exact isSegment_of_isChain (by simp [hh, he₀]) ((List.isChain_map Prod.fst).2 hc)
    (fun x hx => by
      obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hx
      exact (hat ev hev).row_lt) (by simp [hl])

/-- A segment from a base point that ends below the word is the component of the base point. -/
theorem eq_orbit_of_isSegment (hT : IsBottomTangle T m) {j : ℕ} (hj : j < m)
    {l : List (ℕ × Bool × ℕ)} {e : ℕ × Bool × ℕ}
    (h : IsSegment T (T.length - 1, false, 2 * j + 1) l e) (he : T.length ≤ e.1) :
    l = orbit T (T.length - 1, false, 2 * j + 1) ∧ e = (T.length, true, 2 * j) :=
  h.unique (hT.isSegment_orbit hj) he le_rfl

/-- The entrances of a segment that starts at a forward end are forward ends. -/
theorem mem_forwardEnds_of_isSegment (hT : IsBottomTangle T m) {e e' : ℕ × Bool × ℕ}
    {l : List (ℕ × Bool × ℕ)} (h : IsSegment T e l e') (he : e ∈ forwardEnds T m) :
    ∀ y ∈ l, y ∈ forwardEnds T m := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    obtain ⟨rfl, ha, hl⟩ := h
    refine List.forall_mem_cons.2 ⟨he, ih hl ?_⟩
    rw [← next_closure_of_lt T m ha]
    exact hT.next_mem_forwardEnds he

/-- No segment that starts at a forward end closes up. -/
theorem not_isSegment_loop (hT : IsBottomTangle T m) {x : ℕ × Bool × ℕ}
    {l : List (ℕ × Bool × ℕ)} (hx : x ∈ forwardEnds T m) (h : IsSegment T x (x :: l) x) :
    False := by
  have hb := hT.forward_basePoints
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hx
  have hgx : g ∈ orbit (Sliced.closure T m) x :=
    ((hb.isEnd hg).orbit_perm hb.1 hxg).mem_iff.2 ((hb.isEnd hg).orbit_closed hb.1).2.2.2.2
  obtain ⟨k, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate (Sliced.closure T m) x
    (numEnds (Sliced.closure T m)) x
  rw [show orbit (Sliced.closure T m) x = _ from heq] at hgx
  obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hgx
  have hstep : ∀ y ∈ x :: l, Sliced.next T y ∈ x :: l := fun y hy => by
    rcases h.next_mem hy with h' | h'
    exacts [h', h' ▸ List.mem_cons_self]
  have hmem : ∀ n, (Sliced.next (Sliced.closure T m))^[n] x ∈ x :: l := by
    intro n
    induction n with
    | zero => exact List.mem_cons_self
    | succ n ih =>
      rw [Function.iterate_succ_apply', next_closure_of_lt T m (h.lt_length ih)]
      exact hstep _ ih
  have hlt := fun n => h.lt_length (hmem n)
  -- every entrance of the loop follows another one, and a base point follows none in the word
  obtain ⟨y, hy, hyg⟩ : ∃ y ∈ x :: l,
      Sliced.next T y = (Sliced.next (Sliced.closure T m))^[i] x := by
    cases i with
    | zero =>
      obtain ⟨z, hz⟩ : ∃ z, (x :: l).getLast? = some z :=
        ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
      refine ⟨z, List.mem_of_getLast? hz, ?_⟩
      have : ∀ {e e' : ℕ × Bool × ℕ} {l : List (ℕ × Bool × ℕ)}, IsSegment T e l e' →
          l.getLast? = some z → Sliced.next T z = e' := by
        intro e e' l h hz
        induction l generalizing e with
        | nil => simp at hz
        | cons a l ih =>
          cases l with
          | nil =>
            obtain rfl : a = z := by simpa using hz
            exact h.2.2
          | cons b l => exact ih h.2.2 (by simpa using hz)
      exact this h hz
    | succ i =>
      exact ⟨_, hmem i, by rw [Function.iterate_succ_apply', next_closure_of_lt T m (hlt i)]⟩
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hg
  rw [← hj] at hyg
  have hyr := h.lt_length hy
  have hyE : IsEnd T y := by
    have hE := hT.isEnd_of_mem_forwardEnds (hT.mem_forwardEnds_of_isSegment h hx y hy)
    rwa [IsEnd, layer_closure_of_lt T m hyr] at hE
  have htop : (Sliced.exit T y).2.1 = true → 1 ≤ y.1 := fun hs =>
    IsEnd.one_le_of_top hT.1 (r := y.1) (q := (Sliced.exit T y).2.2) (hs ▸ hyE.exit)
  unfold Sliced.exit at htop
  unfold Sliced.next Sliced.exit Sliced.cross at hyg
  generalize simpleThrough (layer T y.1) y.2 = q at hyg htop
  obtain ⟨side, a⟩ := q
  cases side <;> simp at hyg htop
  all_goals omega

end IsBottomTangle

end Sliced

end Diagram
