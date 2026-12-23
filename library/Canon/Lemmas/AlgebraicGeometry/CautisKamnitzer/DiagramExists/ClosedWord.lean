/-
The tangle diagram of a closed braid word.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Reidemeister
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FlatResolution
import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram
import Mathlib.GroupTheory.Perm.List

/-!
# The tangle diagram of a closed braid word

The closure of a braid word on `n` strands is drawn in general position with respect to the
height: `n` nested cups, above them the crossings of the word, the first letter on top, on the
left `n` strands, which run downwards beside the `n` closing strands, and `n` nested caps.  If a
letter crosses at every position, the code of this diagram is the closure diagram of the word,
with the directions of its strands.

## Main results

* `CautisKamnitzer.ClosedWord.diagram`: the diagram.
* `CautisKamnitzer.ClosedWord.exists_isoCarrying`: its code is the closure diagram.
-/

namespace CautisKamnitzer.ClosedWord

open Diagram Diagram.Layered Sliced

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-! ### The last letter above a line at a position -/

/-- The number of letters crossing at the position `p` among the first `k` letters. -/
def lettersBefore (p k : ℕ) : ℕ :=
  (((List.finRange w.length).take k).filter fun j =>
    p = (w.get j).1.val ∨ p = (w.get j).1.val + 1).length

/-- The dart below the last letter crossing at the position `p` among the first `k` letters,
counted around the closure. -/
def lineDart (p k : ℕ) : Option (Fin w.length × ZMod 4) :=
  (Braid.lettersAt w p)[(lettersBefore w p k + (Braid.lettersAt w p).length - 1) %
    (Braid.lettersAt w p).length]?.map fun j => (j, Braid.dartAt w j p true)

variable {w}

/-- A letter that crosses at `p` is the entry of `lettersAt w p` after the earlier such letters. -/
theorem getElem?_lettersBefore {p : ℕ} {k : Fin w.length}
    (hk : p = (w.get k).1.val ∨ p = (w.get k).1.val + 1) :
    (Braid.lettersAt w p)[lettersBefore w p k]? = some k := by
  have h : List.finRange w.length = (List.finRange w.length).take k ++
      k :: (List.finRange w.length).drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k.val (List.finRange w.length),
      List.drop_eq_getElem_cons (by simp)]
    simp
  rw [Braid.lettersAt, lettersBefore]
  conv_lhs => arg 1; rw [h, List.filter_append]
  rw [List.filter_cons_of_pos (by simpa using hk), List.getElem?_append_right (le_refl _)]
  simp

/-- One more letter adds one to the count where it crosses. -/
theorem lettersBefore_succ (p : ℕ) (k : Fin w.length) : lettersBefore w p (k + 1) =
    lettersBefore w p k + if p = (w.get k).1.val ∨ p = (w.get k).1.val + 1 then 1 else 0 := by
  rw [lettersBefore, lettersBefore, List.take_succ_eq_append_getElem (by simp),
    List.filter_append, List.length_append]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  congr 1
  split_ifs with h
  · rw [List.filter_cons_of_pos (by simpa using h)]; rfl
  · rw [List.filter_cons_of_neg (by simpa using h)]; rfl

/-- A letter that does not cross at `p` changes nothing there. -/
theorem lineDart_succ_of_ne {p : ℕ} {k : Fin w.length}
    (hk : ¬(p = (w.get k).1.val ∨ p = (w.get k).1.val + 1)) :
    lineDart w p (k + 1) = lineDart w p k := by
  rw [lineDart, lineDart, lettersBefore_succ, if_neg hk, Nat.add_zero]

/-- Below a letter that crosses at `p` the last letter is that letter. -/
theorem lineDart_succ {p : ℕ} {k : Fin w.length}
    (hk : p = (w.get k).1.val ∨ p = (w.get k).1.val + 1) :
    lineDart w p (k + 1) = some (k, Braid.dartAt w k p true) := by
  have h := getElem?_lettersBefore hk
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [lineDart, lettersBefore_succ, if_pos hk,
    show lettersBefore w p k + 1 + (Braid.lettersAt w p).length - 1 =
      lettersBefore w p k + (Braid.lettersAt w p).length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hlt, h, Option.map_some]

/-- Above a letter that crosses at `p` the last letter is the other end of the arc that arrives
at it there. -/
theorem lineDart_eq {p : ℕ} {k : Fin w.length}
    (hk : p = (w.get k).1.val ∨ p = (w.get k).1.val + 1) :
    lineDart w p k = some (Braid.closureEdge w (k, Braid.dartAt w k p false)) := by
  have h := getElem?_lettersBefore hk
  obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.1 h
  set c := lettersBefore w p k with hcdef
  set l := Braid.lettersAt w p with hl
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hi : (c + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hnext : ((c + l.length - 1) % l.length + 1) % l.length = c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length),
        show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    · rw [show c + l.length - 1 = c - 1 + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : c - 1 < l.length), show c - 1 + 1 = c by omega,
        Nat.mod_eq_of_lt hlt]
  have hσ : Braid.nextLetterAt w p (l[(c + l.length - 1) % l.length]'hi) = k := by
    rw [Braid.nextLetterAt, List.formPerm_apply_getElem _ hnd]
    simp only [hnext]
    exact hc
  have hd : (Braid.dartAt w k p false = 2 ∧ p = (w.get k).1.val) ∨
      (Braid.dartAt w k p false = 1 ∧ p = (w.get k).1.val + 1) := by
    unfold Braid.dartAt
    rcases hk with hk | hk
    · exact Or.inl ⟨by simp [hk], hk⟩
    · exact Or.inr ⟨by simp [hk], hk⟩
  have hpos : Braid.dartPosition w (k, Braid.dartAt w k p false) = p := by
    unfold Braid.dartPosition
    rcases hd with ⟨e, hp⟩ | ⟨e, hp⟩ <;> rw [e, hp] <;> simp +decide
  have hup : ¬((k, Braid.dartAt w k p false).2 = 0 ∨ (k, Braid.dartAt w k p false).2 = 3) := by
    rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [e] <;> decide
  rw [lineDart, ← hl, ← hcdef, List.getElem?_eq_getElem hi, Option.map_some, Braid.closureEdge,
    if_neg hup, hpos, (Equiv.symm_apply_eq _).2 hσ.symm]

/-- Below all letters the last letter is that above all of them. -/
theorem lineDart_length (p : ℕ) : lineDart w p w.length = lineDart w p 0 := by
  have h0 : lettersBefore w p 0 = 0 := by simp [lettersBefore]
  have hl : lettersBefore w p w.length = (Braid.lettersAt w p).length := by
    rw [lettersBefore, Braid.lettersAt, List.take_of_length_le (by simp)]
  rw [lineDart, lineDart, h0, hl]
  rcases Nat.eq_zero_or_pos (Braid.lettersAt w p).length with h | h
  · rw [h]
  · rw [show (Braid.lettersAt w p).length + (Braid.lettersAt w p).length - 1 =
      (Braid.lettersAt w p).length - 1 + (Braid.lettersAt w p).length by omega,
      Nat.add_mod_right, Nat.zero_add]

/-! ### The rows -/

/-- The row of the crossing of the letter `a`. -/
def crossRow (a : Fin (n - 1) × Bool) : List Elementary :=
  FoamCat.sliceRow a.1.val (FoamCat.crossPiece a.2) (n - 2 - a.1.val + n)

/-- The rows of the nested cups, the innermost on top. -/
def cupRows (n : ℕ) : List (List Elementary) :=
  (List.range n).reverse.map fun p => FoamCat.sliceRow p .min p

/-- The rows of the nested caps, the outermost on top. -/
def capRows (n : ℕ) : List (List Elementary) :=
  (List.range n).map fun p => FoamCat.sliceRow p .max p

variable (w) in
/-- All rows, from the top down. -/
def rows : List (List Elementary) :=
  capRows n ++ (w.map crossRow ++ cupRows n)

/-- The labels of a line between nested cups or caps whose left legs have the labels `f`. -/
def nestedLine {m : ℕ} (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (f : ℕ → Option (Fin m × ZMod 4)) (k : ℕ) : List (Option (Fin m × ZMod 4)) :=
  (List.range k).map f ++ (List.range k).reverse.map fun p => (f p).map edge

variable (w) in
/-- The labels of the line below the first `k` letters. -/
def crossLine (k : ℕ) : List (Option (Fin w.length × ZMod 4)) :=
  (List.range n).map (fun p => lineDart w p k) ++
    (List.range n).reverse.map fun p => (lineDart w p 0).map (Braid.closureEdge w)

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {isOver : Fin m × ZMod 4 → Bool}

/-- Nested cups are labelled. -/
theorem exists_isLabelling_cupRows (hee : ∀ d, edge (edge d) = d)
    (f : ℕ → Option (Fin m × ZMod 4)) : ∀ k,
    ∃ val, FoamCat.IsLabelling edge isOver (cupRows k) (nestedLine edge f k) [] val
  | 0 => ⟨fun _ => none, fun a => by simp [nestedLine],
      fun g hg => by simp [IsEnd, cupRows, layer, simpleEnds] at hg,
      fun j a hj => absurd hj (by simp [cupRows]), rfl⟩
  | k + 1 => by
    obtain ⟨val, h⟩ := exists_isLabelling_cupRows hee f k
    have hline : nestedLine edge f k = (List.range k).map f ++ [] ++
        (List.range k).reverse.map fun p => (f p).map edge := by simp [nestedLine]
    rw [hline] at h
    have h2 := h.sliceRow hee .min (bot := []) (top := [f k, (f k).map edge]) rfl rfl
      (fun _ b loc hloc => ?_) (new := []) (fun hc => absurd hc (by decide)) (fun _ => rfl)
    · simpa [nestedLine, cupRows, List.range_succ] using h2
    · cases b
      · exact absurd hloc (by simp [Elementary.ends])
      · obtain rfl | rfl : loc = 0 ∨ loc = 1 := by simp [Elementary.ends] at hloc; omega
        all_goals cases f k <;> simp [FoamCat.rowLabel, Elementary.through, hee]

/-- Nested caps put on top of a labelled word are labelled. -/
theorem exists_isLabelling_capRows (hee : ∀ d, edge (edge d) = d)
    (f : ℕ → Option (Fin m × ZMod 4)) {W : List (List Elementary)}
    {ks : List (Fin m × ZMod 4)} : ∀ k val,
    FoamCat.IsLabelling edge isOver W (nestedLine edge f k) ks val →
      ∃ val', FoamCat.IsLabelling edge isOver (capRows k ++ W) [] ks val'
  | 0, val, h => ⟨val, by simpa [nestedLine, capRows] using h⟩
  | k + 1, val, h => by
    have hline : nestedLine edge f (k + 1) = (List.range k).map f ++ [f k, (f k).map edge] ++
        (List.range k).reverse.map fun p => (f p).map edge := by
      simp [nestedLine, List.range_succ]
    rw [hline] at h
    have h2 := h.sliceRow hee .max (top := []) (bot := [f k, (f k).map edge]) rfl rfl
      (fun _ b loc hloc => ?_) (new := []) (fun hc => absurd hc (by decide)) (fun _ => rfl)
    · obtain ⟨val', h'⟩ := h2
      simp only [List.length_map, List.length_range, List.length_reverse, List.append_nil,
        List.nil_append] at h'
      simpa [capRows, List.range_succ] using exists_isLabelling_capRows hee f k val' h'
    · cases b
      · obtain rfl | rfl : loc = 0 ∨ loc = 1 := by simp [Elementary.ends] at hloc; omega
        all_goals cases f k <;> simp [FoamCat.rowLabel, Elementary.through, hee]
      · exact absurd hloc (by simp [Elementary.ends])

/-- The crossings of a word over the nested cups are labelled by its closure diagram. -/
theorem exists_isLabelling_crossRows : ∀ d k, k + d = w.length →
    ∃ val, FoamCat.IsLabelling (Braid.closureEdge w) (Braid.closureDiagram w).isOver
      ((w.drop k).map crossRow ++ cupRows n) (crossLine w k)
      (((List.finRange w.length).drop k).map fun j => (j, 3)) val := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : k = w.length := by omega
    have e : crossLine w w.length =
        nestedLine (Braid.closureEdge w) (fun p => lineDart w p 0) n := by
      simp [crossLine, nestedLine, lineDart_length]
    rw [List.drop_length, List.drop_of_length_le (by simp), e]
    exact exists_isLabelling_cupRows (Braid.closureEdge_closureEdge w) _ n
  | succ d ih =>
    intro k hk
    obtain ⟨val, h⟩ := ih (k + 1) (by omega)
    set j : Fin w.length := ⟨k, by omega⟩ with hj
    set i := (w.get j).1.val with hi
    have hin : i + 1 < n := by have := (w.get j).1.isLt; omega
    have hrange : List.range n =
        List.range i ++ [i, i + 1] ++ List.range' (i + 2) (n - 2 - i) := by
      conv_lhs => rw [show n = i + (2 + (n - 2 - i)) by omega, List.range_add, List.range_add]
      simp [List.range_succ, List.range'_eq_map_range, List.map_map, Function.comp_def,
        Nat.add_assoc]
    set A := (List.range i).map fun p => lineDart w p k with hA
    set C := (List.range' (i + 2) (n - 2 - i)).map (fun p => lineDart w p k) ++
      (List.range n).reverse.map fun p => (lineDart w p 0).map (Braid.closureEdge w) with hC
    set bot := [some (j, (3 : ZMod 4)), some (j, (0 : ZMod 4))] with hbot
    set top := [some (Braid.closureEdge w (j, 2)), some (Braid.closureEdge w (j, 1))] with htop
    have d1 : Braid.dartAt w j i true = 3 := by simp [Braid.dartAt, hi]
    have d2 : Braid.dartAt w j (i + 1) true = 0 := by simp [Braid.dartAt, hi]
    have d3 : Braid.dartAt w j i false = 2 := by simp [Braid.dartAt, hi]
    have d4 : Braid.dartAt w j (i + 1) false = 1 := by simp [Braid.dartAt, hi]
    have hl1 : crossLine w (k + 1) = A ++ bot ++ C := by
      have h1 : lineDart w i (k + 1) = some (j, 3) := d1 ▸ lineDart_succ (k := j) (Or.inl hi)
      have h2 : lineDart w (i + 1) (k + 1) = some (j, 0) :=
        d2 ▸ lineDart_succ (k := j) (Or.inr (by rw [hi]))
      have hm : ∀ p, p ≠ i → p ≠ i + 1 → lineDart w p (k + 1) = lineDart w p k := fun p e1 e2 =>
        lineDart_succ_of_ne (k := j) (by rintro (e | e) <;> simp_all)
      rw [crossLine, hA, hC, hbot]
      conv_lhs => arg 1; rw [hrange]
      simp only [List.map_append, List.map_cons, List.map_nil, h1, h2, List.append_assoc]
      congr 1
      · exact List.map_congr_left fun p hp =>
          hm p (by simp at hp; omega) (by simp at hp; omega)
      congr 2
      exact List.map_congr_left fun p hp =>
        hm p (by simp [List.mem_range'] at hp; omega) (by simp [List.mem_range'] at hp; omega)
    have hl0 : crossLine w k = A ++ top ++ C := by
      have h1 : lineDart w i k = some (Braid.closureEdge w (j, 2)) :=
        d3 ▸ lineDart_eq (k := j) (Or.inl hi)
      have h2 : lineDart w (i + 1) k = some (Braid.closureEdge w (j, 1)) :=
        d4 ▸ lineDart_eq (k := j) (Or.inr (by rw [hi]))
      rw [crossLine, hA, hC, htop]
      conv_lhs => arg 1; rw [hrange]
      simp only [List.map_append, List.map_cons, List.map_nil, h1, h2, List.append_assoc]
    rw [hl1] at h
    have hcross : (FoamCat.crossPiece (w.get j).2).isCross = true := by
      cases (w.get j).2 <;> rfl
    have h2 := h.sliceRow (Braid.closureEdge_closureEdge w) (FoamCat.crossPiece (w.get j).2)
      (bot := bot) (top := top) (by cases (w.get j).2 <;> rfl) (by cases (w.get j).2 <;> rfl)
      (fun hc => absurd (hcross.symm.trans hc) (by simp)) (new := [(j, 3)]) (fun _ => ?_)
      (fun hc => absurd (hcross.symm.trans hc) (by simp))
    · rw [List.drop_eq_getElem_cons (show k < w.length by omega),
        List.drop_eq_getElem_cons (show k < (List.finRange w.length).length by simp; omega), hl0,
        List.map_cons, List.map_cons, List.cons_append]
      simpa [crossRow, FoamCat.crossPiece, hA, hC, hi, hj] using h2
    · have hneg : decide (FoamCat.crossPiece (w.get j).2 = Elementary.crossNeg) =
          !(w.get j).2 := by
        cases (w.get j).2 <;> rfl
      simp only [List.map_cons, List.map_nil, hneg]
      simp [FoamCat.rowLabel, hbot, htop, FoamCat.quad, Braid.closureEdge_closureEdge,
        Braid.closureDiagram]
      exact ⟨rfl, rfl, rfl⟩

variable (w) in
/-- The whole word is labelled by the closure diagram. -/
theorem exists_isLabelling_rows : ∃ val, FoamCat.IsLabelling (Braid.closureEdge w)
    (Braid.closureDiagram w).isOver (rows w) [] ((List.finRange w.length).map fun j => (j, 3))
    val := by
  obtain ⟨val, h⟩ := exists_isLabelling_crossRows (w := w) w.length 0 (Nat.zero_add _)
  simp only [List.drop_zero] at h
  exact exists_isLabelling_capRows (Braid.closureEdge_closureEdge w) (fun p => lineDart w p 0) n
    val h

/-! ### The strands below the caps reach crossings -/

/-- Only the left end of a maximum is one. -/
theorem isMaxEnd_sliceRow {W : List (List Elementary)} {x y : ℕ} {e : Elementary} {b : Bool}
    {a : ℕ} (ha : a < simpleEnds (FoamCat.sliceRow x e y) b)
    (hm : isMaxEnd (FoamCat.sliceRow x e y :: W) (0, b, a) = true) :
    e = .max ∧ b = false ∧ a = x := by
  rcases FoamCat.sliceRow_end_cases x y e b a ha with ⟨s₁, s₂, hs, ha₁, -, -⟩ |
    ⟨loc, hloc, rfl⟩ | ⟨r, s₁, s₂, hs, ha₁, -, -, -⟩
  case inr.inl =>
    have := pieceAt_eq (FoamCat.sliceRow x e y :: W) 0 (List.replicate x .id) _ e rfl b loc hloc
    rw [show simpleEnds (List.replicate x Elementary.id) b = x by
      simp [simpleEnds, Elementary.ends]] at this
    rw [isMaxEnd, this] at hm
    cases e <;> cases b <;> simp [Elementary.ends] at hloc hm ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : loc ≤ 1) with rfl | rfl
    · rfl
    · simp at hm
  all_goals
    have := pieceAt_eq (FoamCat.sliceRow x e y :: W) 0 s₁ s₂ .id (by simp [hs]) b 0
      (by simp [Elementary.ends])
    rw [← ha₁] at this
    rw [isMaxEnd, this] at hm
    simp at hm

/-- In the crossings the left strand at a position where a letter crosses falls into one. -/
theorem falls_crossRows {p : ℕ} (hp : p < n) {W : List (List Elementary)} :
    ∀ v : List (Fin (n - 1) × Bool), (∃ a ∈ v, p = a.1.val ∨ p = a.1.val + 1) →
      FoamCat.Falls (v.map crossRow ++ W) (0, true, p)
  | [], h => by simp at h
  | a :: v, h => by
    have hid : ∀ (k : ℕ) (c : Bool), simpleEnds (List.replicate k Elementary.id) c = k :=
      fun k c => by simp [simpleEnds, Elementary.ends]
    have he : ∀ c, (FoamCat.crossPiece a.2).ends c = 2 := fun c => by
      cases a.2 <;> cases c <;> rfl
    have hin : a.1.val + 1 < n := by omega
    by_cases ht : p = a.1.val ∨ p = a.1.val + 1
    · refine .here ?_
      have := isCrossEnd_of_piece (w := (crossRow a :: v.map crossRow) ++ W) (j := 0)
        (s₁ := List.replicate a.1.val .id) (e := FoamCat.crossPiece a.2)
        (s₂ := List.replicate (n - 2 - a.1.val + n) .id) rfl true (loc := p - a.1.val)
        (by rw [he]; omega)
      rw [hid, show a.1.val + (p - a.1.val) = p by omega] at this
      rw [List.map_cons, this]
      cases a.2 <;> rfl
    · have ih := falls_crossRows hp (W := W) v (by
        obtain ⟨b, hb, hbp⟩ := h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd hbp ht
        · exact ⟨b, hb, hbp⟩)
      have hlt : p < simpleEnds (crossRow a) true := by
        simp [crossRow, FoamCat.sliceRow, simpleEnds, Elementary.ends]
        omega
      rw [List.map_cons, List.cons_append]
      rcases FoamCat.sliceRow_end_cases a.1.val (n - 2 - a.1.val + n) (FoamCat.crossPiece a.2)
        true p hlt with
        ⟨s₁, s₂, hs, ha, ha', -⟩ | ⟨loc, hloc, rfl⟩ | ⟨r, s₁, s₂, hs, ha, ha', har, -⟩
      · exact FoamCat.falls_row hs (by simpa using ha)
          (by simpa [← ha'] using ih)
      · rw [he] at hloc
        omega
      · refine FoamCat.falls_row hs (by simpa using ha) ?_
        rw [he] at har
        simp only [Bool.not_true, he] at ha'
        rwa [ha', ← har]

/-- The cups and crossings have no maxima. -/
theorem isMaxEnd_eq_false {W : List (List Elementary)}
    (hW : ∀ s ∈ W, ∃ x e y, s = FoamCat.sliceRow x e y ∧ e ≠ .max) (g : ℕ × Bool × ℕ)
    (hg : IsEnd W g) : isMaxEnd W g = false := by
  induction W generalizing g with
  | nil => simp [IsEnd, layer, simpleEnds] at hg
  | cons s W ih =>
    obtain ⟨_ | j, b, a⟩ := g
    · obtain ⟨x, e, y, rfl, he⟩ := hW s List.mem_cons_self
      by_contra hm
      exact he (isMaxEnd_sliceRow hg (by simpa using hm)).1
    · have hg' : IsEnd W (j, b, a) := by simpa [IsEnd, FoamCat.layer_cons_succ] using hg
      exact (FoamCat.isMaxEnd_bump (s := s) (g := (j, b, a))).trans
        (ih (fun t ht => hW t (List.mem_cons_of_mem s ht)) _ hg')

/-- Below the caps the left leg of every maximum falls into a crossing. -/
theorem falls_capRows : ∀ {k : ℕ} {W : List (List Elementary)},
    (∀ p < k, FoamCat.Falls W (0, true, p)) →
    (∀ g, IsEnd W g → isMaxEnd W g = true → FoamCat.Falls W (g.1 + 1, true, g.2.2)) →
    ∀ g, IsEnd (capRows k ++ W) g → isMaxEnd (capRows k ++ W) g = true →
      FoamCat.Falls (capRows k ++ W) (g.1 + 1, true, g.2.2)
  | 0, W, _, h => by simpa [capRows] using h
  | k + 1, W, hp, h => by
    have e : capRows (k + 1) ++ W = capRows k ++ (FoamCat.sliceRow k .max k :: W) := by
      simp [capRows, List.range_succ]
    rw [e]
    refine falls_capRows (fun p hpk => ?_) ?_
    · rcases FoamCat.sliceRow_end_cases k k .max true p (by
          simp [FoamCat.sliceRow, simpleEnds, Elementary.ends]; omega) with
        ⟨s₁, s₂, hs, ha, ha', -⟩ | ⟨loc, hloc, -⟩ | ⟨r, s₁, s₂, -, -, -, har, -⟩
      · exact FoamCat.falls_row hs (by simpa using ha) (by simpa [← ha'] using hp p (by omega))
      · simp [Elementary.ends] at hloc
      · simp [Elementary.ends] at har
        omega
    · rintro ⟨_ | j, b, a⟩ hg hm
      · obtain ⟨-, rfl, rfl⟩ := isMaxEnd_sliceRow hg hm
        exact (hp a (Nat.lt_succ_self a)).bump _
      · have hg' : IsEnd W (j, b, a) := by simpa [IsEnd, FoamCat.layer_cons_succ] using hg
        exact (h _ hg' ((FoamCat.isMaxEnd_bump
          (s := FoamCat.sliceRow k .max k) (g := (j, b, a))).symm.trans hm)).bump _

/-- If a letter crosses at every position, no component is without crossings. -/
theorem freeLeaders_rows (hw : IsSliced (rows w) 0 0)
    (hall : ∀ p < n, ∃ a ∈ w, p = a.1.val ∨ p = a.1.val + 1) :
    FoamCat.freeLeaders (rows w) = [] := by
  refine FoamCat.freeLeaders_eq_nil_of_falls hw
    (falls_capRows (fun p hp => falls_crossRows hp w (hall p hp)) fun g hg hm => ?_)
  rw [isMaxEnd_eq_false ?_ g hg] at hm
  · simp at hm
  intro s hs
  simp only [cupRows, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨a, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact ⟨_, _, _, rfl, by cases a.2 <;> simp [FoamCat.crossPiece]⟩
  · exact ⟨_, _, _, rfl, by simp⟩

/-! ### The diagram -/

/-- The directions on a line between the nested cups and caps. -/
def ends (k : ℕ) : List Bool := List.replicate k false ++ List.replicate k true

/-- The layers of the nested cups. -/
def cupLayers (n : ℕ) : List TangleLayer :=
  (List.range n).map fun p => (List.replicate p false, Piece.cup false, List.replicate p true)

/-- The layers of the nested caps. -/
def capLayers (n : ℕ) : List TangleLayer :=
  (List.range n).reverse.map fun p =>
    (List.replicate p false, Piece.cap true, List.replicate p true)

/-- The layer of the crossing of the letter `a`. -/
def crossLayer (a : Fin (n - 1) × Bool) : TangleLayer :=
  (List.replicate a.1.val false, Piece.cross false false a.2,
    List.replicate (n - 2 - a.1.val) false ++ List.replicate n true)

/-- The nested cups lead from no ends to the ends of `k` nested strands. -/
theorem isTanglePath_cupLayers : ∀ k, IsTanglePath [] (cupLayers k) (ends k)
  | 0 => rfl
  | k + 1 => by
    rw [cupLayers, List.range_succ, List.map_append]
    refine TangleDiagram.isTanglePath_append (isTanglePath_cupLayers k) ⟨?_, ?_⟩
    · simp [Layer.dom, Piece.dom, Piece.cup, ends]
    · simp [IsPath, Layer.cod, Piece.cod, Piece.cup, ends, List.replicate_succ']
      simp [← List.replicate_succ', List.replicate_succ]

/-- The nested caps lead from the ends of `k` nested strands to no ends. -/
theorem isTanglePath_capLayers : ∀ k, IsTanglePath (ends k) (capLayers k) []
  | 0 => rfl
  | k + 1 => by
    rw [capLayers, List.range_succ, List.reverse_append, List.map_append]
    refine TangleDiagram.isTanglePath_append (m := ends k) ⟨?_, ?_⟩ (isTanglePath_capLayers k)
    · simp [Layer.dom, Piece.dom, Piece.cap, ends, List.replicate_succ']
      simp [← List.replicate_succ', List.replicate_succ]
    · simp [IsPath, Layer.cod, Piece.cod, Piece.cap, ends]

/-- A crossing of the braid keeps the directions of all strands. -/
theorem dom_crossLayer (a : Fin (n - 1) × Bool) :
    (crossLayer a).dom Bool.not PEmpty.elim = ends n ∧
      (crossLayer a).cod Bool.not PEmpty.elim = ends n := by
  have h : List.replicate n false = List.replicate a.1.val false ++ [false, false] ++
      List.replicate (n - 2 - a.1.val) false := by
    conv_lhs => rw [show n = a.1.val + (2 + (n - 2 - a.1.val)) by omega, List.replicate_add,
      List.replicate_add]
    simp [List.replicate_succ]
  simp [crossLayer, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, ends, h]

/-- The crossings of the braid lead from its ends to the same ends. -/
theorem isTanglePath_crossLayers : ∀ v : List (Fin (n - 1) × Bool),
    IsTanglePath (ends n) (v.map crossLayer) (ends n)
  | [] => rfl
  | a :: v => ⟨(dom_crossLayer a).1.symm, (dom_crossLayer a).2 ▸ isTanglePath_crossLayers v⟩

variable (w) in
/-- The tangle diagram of the closure of the word `w`: the strands of the braid run down on the
left and come back up on the right. -/
def diagram : TangleDiagram [] [] :=
  ⟨cupLayers n ++ w.reverse.map crossLayer ++ capLayers n,
    TangleDiagram.isTanglePath_append (TangleDiagram.isTanglePath_append (isTanglePath_cupLayers n)
      (isTanglePath_crossLayers _)) (isTanglePath_capLayers n)⟩

/-- The rows of the diagram. -/
theorem toSliced_diagram : (diagram w).toSliced = rows w := by
  simp [diagram, TangleDiagram.toSliced, rows, cupLayers, capLayers, cupRows, capRows, crossRow,
    crossLayer, layerRow, elementaryPiece, Piece.cup, Piece.cap, Piece.cross, FoamCat.sliceRow,
    FoamCat.crossPiece, Function.comp_def, List.map_reverse]

/-- The directions beside the row of a layer are those of its ends. -/
theorem lineDirections_eq : ∀ {u v : List Bool} (ls : List TangleLayer)
    (h : IsTanglePath u ls v) {j : ℕ} {l : TangleLayer}, ls.reverse[j]? = some l →
      (TangleDiagram.lineDirections ⟨ls, h⟩)[j]? = some (l.cod Bool.not PEmpty.elim) ∧
      (TangleDiagram.lineDirections ⟨ls, h⟩)[j + 1]? = some (l.dom Bool.not PEmpty.elim) := by
  intro u v ls
  induction ls generalizing u with
  | nil => simp
  | cons l₀ ls ih =>
    intro h j l hl
    obtain ⟨hu, h'⟩ := h
    simp only [TangleDiagram.lineDirections, List.map_cons, List.reverse_cons] at ih hl ⊢
    rcases Nat.lt_or_ge j ls.length with hj | hj
    · rw [List.getElem?_append_left (by simpa using hj)] at hl
      obtain ⟨h1, h2⟩ := ih h' hl
      exact ⟨by rw [List.getElem?_append_left (by simp; omega)]; exact h1,
        by rw [List.getElem?_append_left (by simp; omega)]; exact h2⟩
    · rw [List.getElem?_append_right (by simpa using hj)] at hl
      simp only [List.length_reverse, List.getElem?_singleton] at hl
      split_ifs at hl with h0
      obtain rfl : j = ls.length := by omega
      obtain rfl := Option.some.inj hl
      simp [hu]

/-- At a crossing the strands run downwards. -/
theorem not_along_dartEnd (d : Fin ((dartEnds (diagram w).toSliced).length / 4) × ZMod 4) :
    (!along (diagram w).lineDirections (dartEnd (diagram w).toSliced d)) =
      decide (d.2 = 0 ∨ d.2 = 1) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨j, s₁, e, s₂, hrow, he, h0, h1, h2, h3⟩ := exists_piece_dartEnd c
  rw [TangleDiagram.toSliced, ← List.map_reverse, List.getElem?_map,
    Option.map_eq_some_iff] at hrow
  obtain ⟨l, hl, hle⟩ := hrow
  obtain ⟨hcod, hdom⟩ := lineDirections_eq _ (diagram w).2 hl
  have hmem := List.mem_reverse.1 (List.mem_of_getElem? hl)
  simp only [diagram, List.mem_append, List.mem_map] at hmem
  have hpiece : e = .id ∨ e = elementaryPiece l.2.1 := by
    have : e ∈ layerRow l := by rw [hle]; simp
    simp only [layerRow, List.mem_append, List.mem_cons, List.mem_replicate] at this
    tauto
  obtain ⟨a, rfl⟩ : ∃ a, crossLayer a = l := by
    rcases hmem with (hm | ⟨a, -, ha⟩) | hm
    · simp only [cupLayers, List.mem_map] at hm
      obtain ⟨p, -, rfl⟩ := hm
      rcases hpiece with rfl | rfl <;> exact absurd he (by simp [elementaryPiece, Piece.cup,
        Elementary.isCross])
    · exact ⟨a, ha⟩
    · simp only [capLayers, List.mem_map] at hm
      obtain ⟨p, -, rfl⟩ := hm
      rcases hpiece with rfl | rfl <;> exact absurd he (by simp [elementaryPiece, Piece.cap,
        Elementary.isCross])
  rw [(dom_crossLayer a).2] at hcod
  rw [(dom_crossLayer a).1] at hdom
  have hne : e ≠ .id := fun h => by simp [h, Elementary.isCross] at he
  have hs : simpleEnds s₁ false + 1 < n ∧ simpleEnds s₁ true + 1 < n := by
    have hs₁ : s₁ = List.replicate a.1.val .id := by
      simp only [layerRow, crossLayer, List.length_replicate] at hle
      rcases List.append_eq_append_iff.1 hle with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
      · rcases t with _ | ⟨x, t⟩
        · simpa using ht
        · obtain ⟨rfl, ht''⟩ := List.cons.inj ht'
          have : e ∈ List.replicate (List.replicate (n - 2 - a.1.val) false ++
              List.replicate n true).length Elementary.id :=
            ht'' ▸ List.mem_append_right t List.mem_cons_self
          exact absurd (List.eq_of_mem_replicate this) hne
      · rcases t with _ | ⟨x, t⟩
        · simpa using ht.symm
        · obtain ⟨rfl, -⟩ := List.cons.inj ht'
          have : e ∈ List.replicate a.1.val Elementary.id := by rw [ht]; simp
          exact absurd (List.eq_of_mem_replicate this) hne
    subst hs₁
    simp [simpleEnds, Elementary.ends]
    omega
  have hends : ∀ q, q < n → (ends n).getD q false = false := fun q hq => by
    rw [ends, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hq),
      List.getElem?_replicate, if_pos hq, Option.getD_some]
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  all_goals simp only [h0, h1, h2, h3, along,
    List.getD_eq_getElem?_getD (l := TangleDiagram.lineDirections _),
    hcod, hdom, Option.getD_some, Bool.false_eq_true, if_false, if_true]
  · rw [hends _ (by omega)]; rfl
  · rw [hends _ hs.1]; rfl
  · rw [hends _ hs.2]; rfl
  · rw [hends _ (by omega)]; rfl

variable (w) in
/-- The rows of the diagram are a sliced link diagram. -/
theorem isSliced_rows : IsSliced (rows w) 0 0 :=
  toSliced_diagram (w := w) ▸ FlatResolution.isSliced_map_layerRow (diagram w).2

/-- **The code of the diagram is the closure diagram**, with the directions of the strands, if
a letter crosses at every position. -/
theorem exists_isoCarrying (hall : ∀ p < n, ∃ a ∈ w, p = a.1.val ∨ p = a.1.val + 1) :
    ∃ o : (Sliced.toPD (diagram w).toSliced).Orientation,
      (∀ c i, o.out (c, i) = !Sliced.along (diagram w).lineDirections
        ((Sliced.dartEnds (diagram w).toSliced).getD (4 * c.val + i.val) (0, false, 0))) ∧
      PD.IsoCarrying (Sliced.toPD (diagram w).toSliced) (Braid.closureDiagram w) o.out
        (Braid.closureOrientation w).out := by
  obtain ⟨val, h⟩ := exists_isLabelling_rows w
  rw [← toSliced_diagram] at h
  have hnd : (((List.finRange w.length).map fun j => (j, (3 : ZMod 4))).map Prod.fst).Nodup := by
    simp [Function.comp_def, List.nodup_finRange]
  have hmem : ∀ c : Fin w.length,
      c ∈ ((List.finRange w.length).map fun j => (j, (3 : ZMod 4))).map Prod.fst := fun c => by
    simp [Function.comp_def]
  have hloops : (Braid.closureDiagram w).loops = 0 := by
    show (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = 0
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => ?_)
    obtain ⟨a, ha, h1 | h1⟩ := hall p.val p.isLt
    · exact (hp a ha).1 h1
    · exact (hp a ha).2 h1
  have hfree : (FoamCat.freeLeaders (diagram w).toSliced).length =
      (Braid.closureDiagram w).loops := by
    rw [hloops, toSliced_diagram, freeLeaders_rows (isSliced_rows w) hall]
    rfl
  obtain ⟨e, r, ⟨hl, hedge, hover⟩, hks⟩ :=
    FoamCat.IsLabelling.exists_isIsoVia_toPD (D := Braid.closureDiagram w) h
      (toSliced_diagram (w := w) ▸ isSliced_rows w) hnd hmem hfree
  let o : (Sliced.toPD (diagram w).toSliced).Orientation :=
    { out := fun d => (Braid.closureOrientation w).out (e d.1, d.2 + r d.1)
      out_edge := fun d => by
        rw [← hedge d.1 d.2]
        exact (Braid.closureOrientation w).out_edge _
      out_opp := fun d => by
        have := (Braid.closureOrientation w).out_opp (e d.1, d.2 + r d.1)
        simpa [PD.opp, add_right_comm] using this
      loopDir := fun _ => true }
  refine ⟨o, fun c i => ?_, hl, e, r, hedge, hover, fun c i => rfl⟩
  have hlen : (dartEnds (diagram w).toSliced).length / 4 = w.length := by
    have := congrArg List.length h.darts
    rw [List.length_map, List.length_flatMap] at this
    simp [FoamCat.quad, Function.comp_def, List.map_const'] at this
    omega
  have hc : ((List.finRange w.length)[c.val]?).map (fun j => (j, (3 : ZMod 4))) =
      some ((e c, r c) : Fin w.length × ZMod 4) := (List.getElem?_map ..).symm.trans (hks c)
  obtain ⟨k, hk, hkr⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hk
  have hr : r c = 3 := (congrArg Prod.snd hkr).symm
  have := not_along_dartEnd (w := w) (⟨c.val, hlen ▸ by simpa using hlt⟩, i)
  refine Eq.trans ?_ this.symm
  show decide (i + r c = 0 ∨ i + r c = 3) = decide (i = 0 ∨ i = 1)
  rw [hr]
  exact (by decide : ∀ i : ZMod 4, decide (i + 3 = 0 ∨ i + 3 = 3) = decide (i = 0 ∨ i = 1)) i

end CautisKamnitzer.ClosedWord
