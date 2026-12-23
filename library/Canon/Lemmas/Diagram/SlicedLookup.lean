/-
Lookup lemmas on sliced words: the piece and the exit at a place of a row, and the numbering of
the crossings by the list of their ends.
-/
import Canon.Diagram.Sliced
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Nat

/-!
# Lookup lemmas on sliced words

Let `w` be a word of rows of elementary pieces whose row `i` is `s₁ ++ e :: s₂`. The ends of the
piece `e` on the side `side` of the row are the ends number `simpleEnds s₁ side + loc` with
`loc < e.ends side`. This file computes, at such an end,

* `Diagram.Sliced.pieceAt_eq`: the piece found there by `Diagram.Sliced.pieceAt`, which is `e`,
  at the place `s₁.length` of the row, with local end number `loc`;
* `Diagram.Sliced.exit_eq`: the other end of the strand of `e` that starts there.

The list `Diagram.Sliced.dartEnds w` of the ends of the crossings numbers the crossings of `w` in
reading order, four consecutive entries for each crossing:

* `Diagram.Sliced.length_dartEnds`: its length is four times the number of crossings;
* `Diagram.Sliced.idxOf_dartEnds_div_four`: if `e` is a crossing, the index of each of its four
  ends, divided by four, is the number `Diagram.Sliced.crossingsBefore w i s₁` of the crossings
  that come before `e` in reading order;
* `Diagram.Sliced.isNegEnd_getD_dartEnds`: the first entry of the block of `e` tells whether `e`
  is `crossNeg`.
-/

namespace Diagram

/-- The number of ends of a row with one more piece in front. -/
theorem simpleEnds_cons (e : Elementary) (s : List Elementary) (b : Bool) :
    simpleEnds (e :: s) b = e.ends b + simpleEnds s b := by
  simp [simpleEnds]

/-- In the row `s₁ ++ e :: s₂` the end number `simpleEnds s₁ side + loc` of the side `side`,
with `loc` smaller than the number of ends of `e` on that side, belongs to the piece `e`, which
stands at the place `s₁.length`, and is the end number `loc` of that piece. -/
theorem simplePiece_append_cons (s₁ s₂ : List Elementary) (e : Elementary) (side : Bool)
    (loc : ℕ) (hloc : loc < e.ends side) :
    simplePiece (s₁ ++ e :: s₂) (side, simpleEnds s₁ side + loc) = some (s₁.length, e, loc) := by
  induction s₁ with
  | nil => simp [simplePiece, simpleEnds, hloc]
  | cons e' s₁ ih =>
    have h : ¬ e'.ends side + simpleEnds s₁ side + loc < e'.ends side := by omega
    have h' : e'.ends side + simpleEnds s₁ side + loc - e'.ends side =
        simpleEnds s₁ side + loc := by
      omega
    simp only [List.cons_append, simplePiece, simpleEnds_cons, h, if_false, h', ih, Option.map_some,
      List.length_cons]

/-- In the row `s₁ ++ e :: s₂` the strand that starts at the end number `simpleEnds s₁ side + loc`
of the side `side`, with `loc` smaller than the number of ends of `e` on that side, is the strand
of the piece `e` that starts at its end `(side, loc)`; it arrives at the end of the row that
corresponds to the end `e.through (side, loc)` of `e`. -/
theorem simpleThrough_append_cons (s₁ s₂ : List Elementary) (e : Elementary) (side : Bool)
    (loc : ℕ) (hloc : loc < e.ends side) :
    simpleThrough (s₁ ++ e :: s₂) (side, simpleEnds s₁ side + loc) =
      ((e.through (side, loc)).1,
        simpleEnds s₁ (e.through (side, loc)).1 + (e.through (side, loc)).2) := by
  induction s₁ with
  | nil => simp [simpleThrough, simpleEnds, hloc]
  | cons e' s₁ ih =>
    have h : ¬ e'.ends side + simpleEnds s₁ side + loc < e'.ends side := by omega
    have h' : e'.ends side + simpleEnds s₁ side + loc - e'.ends side =
        simpleEnds s₁ side + loc := by
      omega
    simp only [List.cons_append, simpleThrough, simpleEnds_cons, h, if_false, h', ih]
    rw [Nat.add_right_comm, Nat.add_comm (simpleEnds s₁ _)]

namespace Sliced

/-- The row number `i` of a word, when the word has such a row. -/
theorem layer_eq_of_getElem? {w : List (List Elementary)} {i : ℕ} {s : List Elementary}
    (hrow : w[i]? = some s) : layer w i = s := by
  simp [layer, List.getD_eq_getElem?_getD, hrow]

/-- The piece at an end, by its place in its row: if the row `i` of the word `w` is
`s₁ ++ e :: s₂`, then the end number `simpleEnds s₁ side + loc` of the side `side` of that row,
with `loc < e.ends side`, is the end number `loc` of the piece `e`, which stands at the place
`s₁.length` of the row. -/
theorem pieceAt_eq (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) :
    pieceAt w (i, side, simpleEnds s₁ side + loc) = some (s₁.length, e, loc) := by
  rw [pieceAt, layer_eq_of_getElem? hrow]
  exact simplePiece_append_cons s₁ s₂ e side loc hloc

/-- The other end of the strand of a piece, by the place of the piece in its row: if the row `i`
of the word `w` is `s₁ ++ e :: s₂`, then the strand that starts at the end number
`simpleEnds s₁ side + loc` of the side `side` of that row, with `loc < e.ends side`, leaves the
piece `e` at its end `e.through (side, loc)`, counted along the row. -/
theorem exit_eq (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) :
    exit w (i, side, simpleEnds s₁ side + loc) =
      (i, (e.through (side, loc)).1,
        simpleEnds s₁ (e.through (side, loc)).1 + (e.through (side, loc)).2) := by
  rw [exit, layer_eq_of_getElem? hrow]
  exact congrArg (Prod.mk i) (simpleThrough_append_cons s₁ s₂ e side loc hloc)

/-! ### The ends of the crossings in reading order -/

/-- The number of crossings of the word `w` that come before the piece number `s₁.length` of the
row `i` in reading order (`s₁` = the pieces of the row `i` to the left of that piece). -/
def crossingsBefore (w : List (List Elementary)) (i : ℕ) (s₁ : List Elementary) : ℕ :=
  ((w.take i).map fun s => s.countP Elementary.isCross).sum + s₁.countP Elementary.isCross

/-- The ends of a piece `e` of the row `j` that has the pieces `s` on its left are the ends
number `simpleEnds s side + loc` of the row, for the two sides and `loc < e.ends side`. -/
theorem mem_pieceEnds {j : ℕ} {e : Elementary} {s : List Elementary} {g : ℕ × Bool × ℕ} :
    g ∈ pieceEnds j e (simpleEnds s true) (simpleEnds s false) ↔
      ∃ side loc, loc < e.ends side ∧ g = (j, side, simpleEnds s side + loc) := by
  simp only [pieceEnds, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨false, a, ha, rfl⟩
    · exact ⟨true, a, ha, rfl⟩
  · rintro ⟨side, loc, hloc, rfl⟩
    cases side
    · exact Or.inl ⟨loc, hloc, rfl⟩
    · exact Or.inr ⟨loc, hloc, rfl⟩

/-- A crossing has four ends. -/
theorem length_pieceEnds_of_isCross {e : Elementary} (he : e.isCross = true) (j t b : ℕ) :
    (pieceEnds j e t b).length = 4 := by
  cases e <;> simp_all [pieceEnds, Elementary.ends, Elementary.isCross]

/-- If the row `j` of the word `w` is `s₁ ++ e :: s₂`, then `pieceAt` finds the piece `e`, at the
place `s₁.length`, at every end of `e`. -/
theorem pieceAt_of_mem_pieceEnds {w : List (List Elementary)} {j : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hl : layer w j = s₁ ++ e :: s₂) {g : ℕ × Bool × ℕ}
    (hg : g ∈ pieceEnds j e (simpleEnds s₁ true) (simpleEnds s₁ false)) :
    g.1 = j ∧ ∃ a, pieceAt w g = some (s₁.length, e, a) := by
  obtain ⟨side, loc, hloc, rfl⟩ := mem_pieceEnds.mp hg
  refine ⟨rfl, loc, ?_⟩
  rw [pieceAt, hl]
  exact simplePiece_append_cons s₁ s₂ e side loc hloc

/-- If the row `j` of the word `w` is `s₁ ++ e :: s₂`, then the ends of `e` are ends of a crossing
exactly when `e` is a crossing. -/
theorem filter_isCrossEnd_pieceEnds {w : List (List Elementary)} {j : ℕ}
    {s₁ s₂ : List Elementary} {e : Elementary} (hl : layer w j = s₁ ++ e :: s₂) :
    (pieceEnds j e (simpleEnds s₁ true) (simpleEnds s₁ false)).filter (isCrossEnd w) =
      if e.isCross = true then pieceEnds j e (simpleEnds s₁ true) (simpleEnds s₁ false)
      else [] := by
  have h : ∀ g ∈ pieceEnds j e (simpleEnds s₁ true) (simpleEnds s₁ false),
      isCrossEnd w g = e.isCross := by
    intro g hg
    obtain ⟨-, a, ha⟩ := pieceAt_of_mem_pieceEnds hl hg
    rw [isCrossEnd, ha]
  split
  · next he => exact List.filter_eq_self.mpr fun g hg => (h g hg).trans he
  · next he => exact List.filter_eq_nil_iff.mpr fun g hg => (h g hg) ▸ he

/-- A row with a piece at the place `k` is cut at that piece. -/
theorem eq_take_append_getD_cons_drop {s : List Elementary} {k : ℕ} (hk : k < s.length) :
    s = s.take k ++ s.getD k Elementary.id :: s.drop (k + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
    ← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- The length of a concatenation of lists indexed by the first `n` places of a list `l`, when
the length of each of them is given by a function of the entry of `l` at its place. -/
theorem length_flatMap_range {α β : Type*} (l : List α) (d : α) (c : α → ℕ) (H : ℕ → List β)
    (n : ℕ) (hn : n ≤ l.length) (hH : ∀ k < n, (H k).length = c (l.getD k d)) :
    ((List.range n).flatMap H).length = ((l.take n).map c).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < l.length := hn
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      ih (Nat.le_of_lt hlt) fun k hk => hH k (Nat.lt_succ_of_lt hk), hH n (Nat.lt_succ_self n),
      List.take_add_one, List.getElem?_eq_getElem hlt, List.map_append, List.sum_append]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- Four times the number of crossings of a row, as a sum over its pieces. -/
theorem sum_map_ite_isCross (s : List Elementary) :
    (s.map fun e => if e.isCross = true then 4 else 0).sum =
      4 * s.countP Elementary.isCross := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    split <;> omega

/-- The ends of the crossings among the first `n` pieces of the row `j` of a word: four for each
crossing. -/
theorem length_flatMap_filter_pieceEnds (w : List (List Elementary)) (j n : ℕ)
    (hn : n ≤ (layer w j).length) :
    ((List.range n).flatMap fun k =>
      (pieceEnds j ((layer w j).getD k Elementary.id) (simpleEnds ((layer w j).take k) true)
        (simpleEnds ((layer w j).take k) false)).filter (isCrossEnd w)).length =
      4 * ((layer w j).take n).countP Elementary.isCross := by
  rw [length_flatMap_range (layer w j) Elementary.id (fun e => if e.isCross = true then 4 else 0)
    _ n hn, sum_map_ite_isCross]
  intro k hk
  rw [filter_isCrossEnd_pieceEnds (eq_take_append_getD_cons_drop (lt_of_lt_of_le hk hn))]
  split
  · next he => exact length_pieceEnds_of_isCross he _ _ _
  · rfl

/-- The list `dartEnds` row by row and piece by piece: among the ends of each piece, those that
are ends of crossings are kept. -/
theorem dartEnds_eq_flatMap (w : List (List Elementary)) :
    dartEnds w = (List.range w.length).flatMap fun j =>
      (List.range (layer w j).length).flatMap fun k =>
        (pieceEnds j ((layer w j).getD k Elementary.id) (simpleEnds ((layer w j).take k) true)
          (simpleEnds ((layer w j).take k) false)).filter (isCrossEnd w) := by
  simp only [dartEnds, allEnds, List.filter_flatMap]

/-- For `i < n` the list of the first `n` natural numbers is the list of the first `i` of them
followed by `i` and by further numbers. -/
theorem exists_range_eq_append_cons {i n : ℕ} (h : i < n) :
    ∃ rest : List ℕ, List.range n = List.range i ++ i :: rest := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨(List.range m).map fun x => i + 1 + x, ?_⟩
  rw [show i + m + 1 = i + 1 + m by omega, List.range_add, List.range_succ, List.append_assoc]
  rfl

/-- If the piece `e` at the place `s₁.length` of the row `i` of the word `w` is a crossing, then
its four ends form a block of the list `dartEnds w`. The part of the list before the block has
four entries for each crossing that comes before `e` in reading order, and these entries are ends
of earlier rows or of pieces of the row `i` to the left of `e`. -/
theorem exists_dartEnds_eq (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) :
    ∃ L₁ L₂ : List (ℕ × Bool × ℕ),
      dartEnds w = L₁ ++ (pieceEnds i e (simpleEnds s₁ true) (simpleEnds s₁ false) ++ L₂) ∧
      L₁.length = 4 * crossingsBefore w i s₁ ∧
      ∀ g ∈ L₁, g.1 < i ∨ g.1 = i ∧ ∃ k e' a, k < s₁.length ∧ pieceAt w g = some (k, e', a) := by
  have hi : i < w.length := (List.getElem?_eq_some_iff.mp hrow).1
  have hl : layer w i = s₁ ++ e :: s₂ := layer_eq_of_getElem? hrow
  have hk₀ : s₁.length < (layer w i).length := by rw [hl]; simp
  obtain ⟨rest, hrest⟩ := exists_range_eq_append_cons hi
  obtain ⟨rest', hrest'⟩ := exists_range_eq_append_cons hk₀
  have hP : (pieceEnds i ((layer w i).getD s₁.length Elementary.id)
      (simpleEnds ((layer w i).take s₁.length) true)
      (simpleEnds ((layer w i).take s₁.length) false)).filter (isCrossEnd w) =
      pieceEnds i e (simpleEnds s₁ true) (simpleEnds s₁ false) := by
    have h1 : (layer w i).getD s₁.length Elementary.id = e := by simp [hl]
    have h2 : (layer w i).take s₁.length = s₁ := by simp [hl]
    rw [h1, h2, filter_isCrossEnd_pieceEnds hl, if_pos he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [dartEnds_eq_flatMap, hrest, List.flatMap_append, List.flatMap_cons, hrest',
      List.flatMap_append, List.flatMap_cons, hP]
    simp only [List.append_assoc]
    rw [← List.append_assoc]
  · rw [List.length_append, length_flatMap_filter_pieceEnds w i s₁.length (le_of_lt hk₀),
      length_flatMap_range w [] (fun s => 4 * s.countP Elementary.isCross) _ i (le_of_lt hi)
        fun j hj => ?_]
    · rw [List.sum_map_mul_left, hl, List.take_left' rfl, crossingsBefore, Nat.mul_add]
    · rw [length_flatMap_filter_pieceEnds w j _ le_rfl, List.take_length]
      rfl
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
      have h := pieceAt_of_mem_pieceEnds
        (eq_take_append_getD_cons_drop (List.mem_range.mp hk)) (List.mem_of_mem_filter hg)
      exact Or.inl (h.1 ▸ List.mem_range.mp hj)
    · obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
      have hk' : k < (layer w i).length := lt_trans (List.mem_range.mp hk) hk₀
      obtain ⟨h1, a, ha⟩ := pieceAt_of_mem_pieceEnds
        (eq_take_append_getD_cons_drop hk') (List.mem_of_mem_filter hg)
      rw [List.length_take_of_le (le_of_lt hk')] at ha
      exact Or.inr ⟨h1, k, _, a, List.mem_range.mp hk, ha⟩

/-- Each of the four ends of a crossing sits in `dartEnds` in the block of four of that crossing:
if the piece `e` at the place `s₁.length` of the row `i` of the word `w` is a crossing, then the
index in `dartEnds w` of each of its ends, divided by four, is the number of crossings that come
before `e` in reading order. -/
theorem idxOf_dartEnds_div_four (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true)
    (side : Bool) (loc : ℕ) (hloc : loc < 2) :
    (dartEnds w).idxOf (i, side, simpleEnds s₁ side + loc) / 4 = crossingsBefore w i s₁ := by
  obtain ⟨L₁, L₂, hd, hlen, hL₁⟩ := exists_dartEnds_eq w i s₁ s₂ e hrow he
  have hloc' : loc < e.ends side := by
    cases e <;> cases side <;> simp_all [Elementary.ends, Elementary.isCross]
  have hmem : (i, side, simpleEnds s₁ side + loc) ∈
      pieceEnds i e (simpleEnds s₁ true) (simpleEnds s₁ false) :=
    mem_pieceEnds.mpr ⟨side, loc, hloc', rfl⟩
  have hnot : (i, side, simpleEnds s₁ side + loc) ∉ L₁ := by
    intro hg
    rcases hL₁ _ hg with h | ⟨-, k, e', a, hk, hp⟩
    · exact lt_irrefl i h
    · rw [pieceAt_eq w i s₁ s₂ e hrow side loc hloc'] at hp
      injection hp with hp
      injection hp with hp
      omega
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [length_pieceEnds_of_isCross he] at hlt
  rw [hd, List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hmem, hlen]
  omega

/-- The list `dartEnds` has four entries for each crossing of the word. -/
theorem length_dartEnds (w : List (List Elementary)) :
    (dartEnds w).length = 4 * (w.map fun s => s.countP Elementary.isCross).sum := by
  rw [dartEnds_eq_flatMap, length_flatMap_range w [] (fun s => 4 * s.countP Elementary.isCross) _
    w.length le_rfl fun j _ => ?_, List.take_length, List.sum_map_mul_left]
  rw [length_flatMap_filter_pieceEnds w j _ le_rfl, List.take_length]
  rfl

/-- The first end of the block of a crossing tells its kind: if the piece `e` at the place
`s₁.length` of the row `i` of the word `w` is a crossing, then the entry of `dartEnds w` at four
times the number of the crossings before `e` is an end of a `crossNeg` exactly when `e` is
`crossNeg`. -/
theorem isNegEnd_getD_dartEnds (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) :
    isNegEnd w ((dartEnds w).getD (4 * crossingsBefore w i s₁) (0, false, 0)) =
      decide (e = Elementary.crossNeg) := by
  obtain ⟨L₁, L₂, hd, hlen, -⟩ := exists_dartEnds_eq w i s₁ s₂ e hrow he
  have h0 : 0 < e.ends false := by
    cases e <;> simp_all [Elementary.ends, Elementary.isCross]
  have hget : (dartEnds w).getD (4 * crossingsBefore w i s₁) (0, false, 0) =
      (i, false, simpleEnds s₁ false + 0) := by
    rw [hd, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
      Nat.sub_self]
    cases e <;> simp_all [pieceEnds, Elementary.ends, Elementary.isCross, List.range_succ]
  rw [hget, isNegEnd, pieceAt_eq w i s₁ s₂ e hrow false 0 h0]
  cases e <;> simp_all [Elementary.isCross]

end Sliced

end Diagram
