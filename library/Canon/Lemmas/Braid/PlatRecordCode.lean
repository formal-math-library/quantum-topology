import Canon.Diagram.RecordCode
import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.Braid.PlatPlanar
import Canon.Lemmas.JonesApproximation.QueryWord

/-!
# The record code of a plat closure, written by a list program

The word `Diagram.PD.recordCode` of an oriented diagram lists, for each crossing, the labels of
the arcs at its four ends and its sign. For the plat closure of a braid word whose strands come
back to their positions, with the orientation `Braid.platOrientation`, this file writes these
numbers by a program on lists: the arc at an end of a crossing is found by the walk that defines
the plat closure (`Braid.platStrand`), run on half-edges whose line is written in unary and whose
position is written in binary, and the directions of the strands at a crossing are found by
carrying the two positions of its letter back to the top of the word.

* `Braid.PlatRecord.walk`: the walk along a strand, on a word with letters written as numbers.
* `Braid.PlatRecord.val_walk`: it is the walk `Braid.PlatModel.follow` of the plat closure.
* `Braid.PlatRecord.recordList_platClosure`: the record of a crossing.
* `JonesApproximation.platRecordNumbers`: the numbers of the record code.
* `JonesApproximation.recordCode_platClosure_eq`: the record code of the plat closure is the word
  that writes these numbers.
-/

namespace Braid

namespace PlatRecord

/-! ### The walk on half-edges with the line in unary -/

/-- Whether the letter at the level `l`, given in unary, of a word with letters written as
numbers crosses the position `p`. -/
def touches (W : List (ℕ × Bool)) (l : List Unit) (p : ℕ) : Bool :=
  decide (l.length < W.length) &&
    (decide (p = (W.getD l.length (0, false)).1) ||
      decide (p = (W.getD l.length (0, false)).1 + 1))

/-- Whether a half-edge, with its line in unary, is an end of a crossing. -/
def isDart (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) : Bool :=
  bif x.2.2 then touches W x.1 x.2.1 else !x.1.isEmpty && touches W x.1.tail x.2.1

/-- The position joined to the position `p` by a cap or a cup, found from the lowest binary
digit of `p`. -/
def mate (p : ℕ) : ℕ :=
  bif p.bits.head?.getD false then p - 1 else p + 1

/-- The half-edge reached from a half-edge along its piece of strand and across the line at the
other end of the piece. -/
def step (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) : List Unit × ℕ × Bool :=
  bif x.2.2 then
    bif decide (x.1.length < W.length) then (() :: x.1, x.2.1, true) else (x.1, mate x.2.1, false)
  else bif x.1.isEmpty then (x.1, mate x.2.1, true) else (x.1.tail, x.2.1, false)

/-- One round of the walk along a strand: stay at an end of a crossing, move on otherwise. -/
def walkStep (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) : List Unit × ℕ × Bool :=
  bif isDart W x then x else step W x

/-- The walk along a strand from a half-edge, for `k` rounds. -/
def walk (W : List (ℕ × Bool)) (k : ℕ) (x : List Unit × ℕ × Bool) : List Unit × ℕ × Bool :=
  (walkStep W)^[k] x

/-- A half-edge with its line in unary, as a half-edge of the picture of the plat closure. -/
def val (x : List Unit × ℕ × Bool) : ℕ × ℕ × Bool :=
  (x.1.length, x.2.1, x.2.2)

/-- The lowest binary digit of a number says whether the number is odd. -/
theorem head?_bits_getD (p : ℕ) : p.bits.head?.getD false = decide (p % 2 = 1) := by
  induction p using Nat.binaryRec' with
  | zero => rfl
  | bit b m hbm ih =>
    rw [Nat.bits_append_bit m b hbm]
    cases b <;> simp [Nat.bit]

/-- The partner position found from the lowest binary digit is the partner position. -/
theorem mate_eq (p : ℕ) : mate p = PlatModel.platMate p := by
  unfold mate PlatModel.platMate
  rw [head?_bits_getD]
  by_cases h : p % 2 = 0
  · have h' : ¬ p % 2 = 1 := by omega
    simp [h]
  · have h' : p % 2 = 1 := by omega
    simp [h']

section Model

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The letter at a level of a word, written as a pair of a number and a sign. -/
theorem getD_map_val {l : ℕ} {x : Fin (2 * n - 1) × Bool} (h : w[l]? = some x) :
    (w.map fun a => (a.1.val, a.2)).getD l (0, false) = (x.1.val, x.2) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

/-- Whether a letter crosses a position, on the letters written as numbers. -/
theorem touches_map_val (l : List Unit) (p : ℕ) :
    touches (w.map fun a => (a.1.val, a.2)) l p = PlatModel.platTouches w l.length p := by
  unfold touches PlatModel.platTouches
  cases h : w[l.length]? with
  | none =>
    have hl : ¬ l.length < w.length := fun hl => by
      rw [List.getElem?_eq_getElem hl] at h
      cases h
    simp [hl]
  | some x =>
    have hl : l.length < w.length := by
      by_contra hl
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    rw [getD_map_val w h, List.length_map, decide_eq_true hl, Bool.true_and]
    rfl

/-- Whether a half-edge is an end of a crossing, on the letters written as numbers. -/
theorem isDart_map_val (x : List Unit × ℕ × Bool) :
    isDart (w.map fun a => (a.1.val, a.2)) x = PlatModel.platIsDart w (val x) := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · change (!l.isEmpty && touches _ l.tail p) =
      (l.length != 0 && PlatModel.platTouches w (l.length - 1) p)
    rw [touches_map_val, List.length_tail]
    cases l <;> rfl
  · exact touches_map_val w l p

/-- A step of the walk, on the letters written as numbers. -/
theorem val_step (x : List Unit × ℕ × Bool) :
    val (step (w.map fun a => (a.1.val, a.2)) x) = PlatModel.platStep w (val x) := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · change val (bif l.isEmpty then (l, mate p, true) else (l.tail, p, false)) =
      PlatModel.platStep w (l.length, p, false)
    rw [PlatModel.platStep_false, mate_eq]
    cases l with
    | nil => rfl
    | cons a l => rfl
  · change val (bif decide (l.length < (w.map fun a => (a.1.val, a.2)).length) then
        (() :: l, p, true) else (l, mate p, false)) = PlatModel.platStep w (l.length, p, true)
    rw [PlatModel.platStep_true, mate_eq, List.length_map]
    by_cases h : l.length < w.length
    · simp [h, val]
    · simp [h, val]

/-- The walk stays at an end of a crossing. -/
theorem walk_of_isDart {W : List (ℕ × Bool)} {x : List Unit × ℕ × Bool} (h : isDart W x = true)
    (k : ℕ) : walk W k x = x :=
  Function.iterate_fixed (by unfold walkStep; rw [h]; rfl) k

/-- **The walk of the program is the walk of the plat closure.** -/
theorem val_walk (k : ℕ) (x : List Unit × ℕ × Bool) :
    val (walk (w.map fun a => (a.1.val, a.2)) k x) =
      PlatModel.follow PlatModel.platFlip (PlatModel.platAcross w) (PlatModel.platIsDart w) k
        (val x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [PlatModel.follow]
    by_cases h : PlatModel.platIsDart w (val x) = true
    · rw [if_pos h, walk_of_isDart (by rw [isDart_map_val, h])]
    · rw [if_neg h]
      have h' : walkStep (w.map fun a => (a.1.val, a.2)) x =
          step (w.map fun a => (a.1.val, a.2)) x := by
        unfold walkStep
        rw [isDart_map_val, Bool.eq_false_iff.2 h]
        rfl
      change val (walk _ k (walkStep _ x)) = _
      rw [h', ih, val_step]
      rfl

end Model

/-! ### The labels of the arcs -/

/-- The level, in unary, of the letter whose crossing has the half-edge `x` as an end: the level
of the line of `x` if `x` lies below its line, the level before it otherwise. -/
def level (x : List Unit × ℕ × Bool) : List Unit :=
  bif x.2.2 then x.1 else x.1.tail

/-- Whether the strand through an end of a crossing is the over strand: `s` says whether the
half-edge of the end lies below its line, `left` whether it is at the left position of the
letter, and `b` is the sign of the letter. -/
def overBit (s left b : Bool) : Bool :=
  (s == left) != b

/-- The label of the arc that leaves a crossing at the half-edge `x`: twice the level of the
crossing, plus `2` on the over strand and `1` on the under strand. -/
def label (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) : ℕ :=
  2 * (level x).length +
    bif overBit x.2.2
      (decide ((level x).length < W.length) &&
        decide ((W.getD (level x).length (0, false)).1 = x.2.1))
      (W.getD (level x).length (0, false)).2 then 2 else 1

/-- The label of the arc that leaves the crossing at the level `y.1` at its end number `y.2`. -/
def slotLabel (W : List (ℕ × Bool)) (y : ℕ × ZMod 4) : ℕ :=
  2 * y.1 + if (decide (y.2 = 1 ∨ y.2 = 3) == (W.getD y.1 (0, false)).2) then 2 else 1

/-- The position above the letter `i` of the strand that is at the position `p` below it. -/
def swapPos (p i : ℕ) : ℕ :=
  bif decide (p = i) then i + 1 else bif decide (p = i + 1) then i else p

/-- Whether the strand at the position `p` on the line `l`, given in unary, points down: the
position is carried back to the top of the word, where the strands at the even positions point
down. -/
def down (W : List (ℕ × Bool)) (l : List Unit) (p : ℕ) : Bool :=
  !(((W.take l.length).reverse.foldl (fun q a => swapPos q a.1) p).bits.head?.getD false)

/-- The label of the arc at the end of a crossing at the half-edge `x`, where the strand points
down exactly when `d` is true: the arc leaves the crossing at this end, or it leaves the
crossing at which the walk from the other side of `x` stops after `k` rounds. -/
def arcLabel (W : List (ℕ × Bool)) (k : ℕ) (x : List Unit × ℕ × Bool) (d : Bool) : ℕ :=
  bif x.2.2 == d then label W (walk W k (x.1, x.2.1, !x.2.2)) else label W x

/-- The labels of the arcs at the four ends of the crossing at the level `c` of a letter `i`,
counterclockwise from the lower right end; `d₀` and `d₁` say whether the strands at the positions
`i` and `i + 1` above the crossing point down. -/
def endLabels (W : List (ℕ × Bool)) (k : ℕ) (c : List Unit) (i : ℕ) (d₀ d₁ : Bool) : List ℕ :=
  [arcLabel W k (() :: c, i + 1, false) d₀, arcLabel W k (c, i + 1, true) d₁,
    arcLabel W k (c, i, true) d₀, arcLabel W k (() :: c, i, false) d₁]

/-- The number of the end of a crossing at which the under strand enters: `b` is the sign of the
letter, `d₀` and `d₁` say whether the strands at its left and right positions above the crossing
point down. -/
def underEnd (b d₀ d₁ : Bool) : ℕ :=
  bif b then (bif d₀ then 2 else 0) else (bif d₁ then 1 else 3)

/-- The record of a crossing from the labels `E` of the arcs at its four ends: the labels
counterclockwise from the end at which the under strand enters, and `1` for a positive crossing,
`0` for a negative one. -/
def recordOf (E : List ℕ) (b d₀ d₁ : Bool) : List ℕ :=
  E.drop (underEnd b d₀ d₁) ++ E.take (underEnd b d₀ d₁) ++ [bif (d₀ == !d₁) != b then 1 else 0]

/-- The record of the crossing of the letter at the level `c`, given in unary, of a word with
letters written as numbers, the walks running for `k` rounds. -/
def crossingRecord (W : List (ℕ × Bool)) (k : ℕ) (c : List Unit) : List ℕ :=
  recordOf
    (endLabels W k c (W.getD c.length (0, false)).1
      (down W c (W.getD c.length (0, false)).1) (down W c ((W.getD c.length (0, false)).1 + 1)))
    (W.getD c.length (0, false)).2
    (down W c (W.getD c.length (0, false)).1) (down W c ((W.getD c.length (0, false)).1 + 1))

/-- The permutation of a word carries a position back through the letters, the last letter
first. -/
theorem platPerm_apply (is : List ℕ) (p : ℕ) : platPerm is p = is.reverse.foldl swapPos p := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [platPerm_cons, Equiv.Perm.mul_apply, ih, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Equiv.swap_apply_def]
    generalize is.reverse.foldl swapPos p = m
    unfold swapPos
    by_cases h1 : m = i
    · simp [h1]
    · by_cases h2 : m = i + 1
      · simp [h2]
      · simp [h1, h2]

section Model

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The direction found by the program is the direction `Braid.platDown`. -/
theorem down_map_val (l : List Unit) (p : ℕ) :
    down (w.map fun a => (a.1.val, a.2)) l p = platDown (w.map fun a => a.1.val) l.length p := by
  unfold down platDown
  rw [platPerm_apply, head?_bits_getD, ← List.map_take, ← List.map_take, ← List.map_reverse,
    ← List.map_reverse, List.foldl_map, List.foldl_map]
  generalize (w.take l.length).reverse.foldl (fun q a => swapPos q a.1.val) p = m
  by_cases h : m % 2 = 0
  · have h' : ¬ m % 2 = 1 := by omega
    simp [h]
  · have h' : m % 2 = 1 := by omega
    simp [h']

/-- The label found from a half-edge is the label of the end of a crossing that the half-edge
is. -/
theorem label_map_val (x : List Unit × ℕ × Bool) :
    label (w.map fun a => (a.1.val, a.2)) x =
      slotLabel (w.map fun a => (a.1.val, a.2)) (PlatModel.platSlot w (val x)) := by
  have key : ∀ (l : ℕ) (p : ℕ) (s : Bool),
      (2 * l + bif overBit s (decide (l < (w.map fun a => (a.1.val, a.2)).length) &&
          decide (((w.map fun a => (a.1.val, a.2)).getD l (0, false)).1 = p))
          ((w.map fun a => (a.1.val, a.2)).getD l (0, false)).2 then 2 else 1) =
        slotLabel (w.map fun a => (a.1.val, a.2))
          (l, if (w[l]?).map (fun y => y.1.val) = some p then (if s then 2 else 3)
            else (if s then 1 else 0)) := by
    intro l p s
    unfold slotLabel
    cases h : w[l]? with
    | none =>
      have hl : ¬ l < w.length := fun hl => by
        rw [List.getElem?_eq_getElem hl] at h
        cases h
      have hd : (w.map fun a => (a.1.val, a.2)).getD l (0, false) = (0, false) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
        rfl
      rw [hd, List.length_map, decide_eq_false hl]
      cases s <;> rfl
    | some a =>
      have hl : l < w.length := by
        by_contra hl
        rw [List.getElem?_eq_none (by omega)] at h
        cases h
      rw [getD_map_val w h, List.length_map, decide_eq_true hl, Bool.true_and]
      by_cases hp : a.1.val = p
      · have e : (Option.map (fun y : Fin (2 * n - 1) × Bool => y.1.val) (some a)) = some p := by
          rw [Option.map_some, hp]
        rw [if_pos e, decide_eq_true hp]
        cases s <;> cases a.2 <;> rfl
      · have e : ¬ (Option.map (fun y : Fin (2 * n - 1) × Bool => y.1.val) (some a)) = some p := by
          rw [Option.map_some]
          exact fun h' => hp (Option.some.inj h')
        rw [if_neg e, decide_eq_false hp]
        cases s <;> cases a.2 <;> rfl
  obtain ⟨l, p, s⟩ := x
  cases s
  · refine Eq.trans ?_ (key (l.length - 1) p false)
    rw [← List.length_tail]
    rfl
  · exact key l.length p true

/-- The label of the arc that leaves a crossing of the plat closure at one of its ends, from
the level of the crossing and the number of the end. -/
theorem slotLabel_dart (d : Fin w.length × ZMod 4) :
    (2 * d.1.val + if (platClosure n w).isOver d then 2 else 1) =
      slotLabel (w.map fun a => (a.1.val, a.2)) (d.1.val, d.2) := by
  unfold slotLabel
  rw [getD_map_val w (List.getElem?_eq_getElem d.1.isLt)]
  rfl

/-- The label of the arc at an end of a crossing at which the strand leaves. -/
theorem _root_.Diagram.PD.edgeLabel_of_out {D : Diagram.PD} {o : D.Orientation} {d : D.Dart}
    (h : o.out d = true) : D.edgeLabel o d = 2 * d.1.val + if D.isOver d then 2 else 1 := by
  unfold Diagram.PD.edgeLabel Diagram.PD.leavingEnd
  rw [if_pos h]

/-- The label of the arc at an end of a crossing at which the strand arrives. -/
theorem _root_.Diagram.PD.edgeLabel_of_not_out {D : Diagram.PD} {o : D.Orientation} {d : D.Dart}
    (h : o.out d = false) :
    D.edgeLabel o d = 2 * (D.edge d).1.val + if D.isOver (D.edge d) then 2 else 1 := by
  unfold Diagram.PD.edgeLabel Diagram.PD.leavingEnd
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- **The label of the arc at an end of a crossing of the plat closure**, with the orientation
`Braid.platOrientation`: if the strand leaves the crossing at this end, the label of this end;
otherwise the label of the end at which the walk from the other side of its half-edge stops. -/
theorem edgeLabel_platClosure (h : platPerm (w.map fun x => x.1.val) = 1)
    (d : Fin w.length × ZMod 4) (x : List Unit × ℕ × Bool) (hx : val x = platDart w d) :
    (platClosure n w).edgeLabel (platOrientation w h) d =
      arcLabel (w.map fun a => (a.1.val, a.2)) (4 * n * (w.length + 1)) x
        (platDown (w.map fun a => a.1.val) x.1.length x.2.1) := by
  have hout : (platOrientation w h).out d =
      !(x.2.2 == platDown (w.map fun a => a.1.val) x.1.length x.2.1) := by
    change (!platFlow w (platDart w d)) = _
    rw [← hx]
    rfl
  cases hb : x.2.2 == platDown (w.map fun a => a.1.val) x.1.length x.2.1
  · have ho : (platOrientation w h).out d = true := by rw [hout, hb]; rfl
    calc (platClosure n w).edgeLabel (platOrientation w h) d
        = slotLabel (w.map fun a => (a.1.val, a.2)) (d.1.val, d.2) :=
          (Diagram.PD.edgeLabel_of_out ho).trans (slotLabel_dart w d)
      _ = label (w.map fun a => (a.1.val, a.2)) x := by
          rw [label_map_val, hx, (PlatModel.platDart_spec w d).2.2]
      _ = _ := by unfold arcLabel; rw [hb]; rfl
  · have ho : (platOrientation w h).out d = false := by rw [hout, hb]; rfl
    have hflip : val (x.1, x.2.1, !x.2.2) = PlatModel.platFlip (platDart w d) := by
      rw [← hx]
      rfl
    have e := PlatModel.platClosure_edge_eq w d
    calc (platClosure n w).edgeLabel (platOrientation w h) d
        = slotLabel (w.map fun a => (a.1.val, a.2))
            (((platClosure n w).edge d).1.val, ((platClosure n w).edge d).2) :=
          (Diagram.PD.edgeLabel_of_not_out ho).trans (slotLabel_dart w _)
      _ = slotLabel (w.map fun a => (a.1.val, a.2)) (PlatModel.platStrand w d) := by
          rw [e.1, e.2]
      _ = label (w.map fun a => (a.1.val, a.2))
            (walk (w.map fun a => (a.1.val, a.2)) (4 * n * (w.length + 1))
              (x.1, x.2.1, !x.2.2)) := by
          rw [label_map_val, val_walk, hflip]
          rfl
      _ = _ := by unfold arcLabel; rw [hb]; rfl

/-- The four values of a function of the ends of a crossing, counterclockwise from the end
`u`. -/
theorem drop_append_take_ends (f : ZMod 4 → ℕ) (u : ZMod 4) :
    [f u, f (u + 1), f (u + 2), f (u + 2 + 1)] =
      [f 0, f 1, f 2, f 3].drop u.val ++ [f 0, f 1, f 2, f 3].take u.val := by
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
    revert u
    decide
  rcases hu with rfl | rfl | rfl | rfl <;> rfl

/-- **The record of a crossing of the plat closure** of a word whose strands come back to their
positions, with the orientation `Braid.platOrientation`, is the record written by the
program. -/
theorem recordList_platClosure (h : platPerm (w.map fun x => x.1.val) = 1) (c : Fin w.length) :
    (platClosure n w).recordList (platOrientation w h) c =
      crossingRecord (w.map fun a => (a.1.val, a.2)) (4 * n * (w.length + 1))
        (List.replicate c.val ()) := by
  have hlen : (List.replicate c.val ()).length = c.val := List.length_replicate
  have hget : (w.map fun a => (a.1.val, a.2)).getD (List.replicate c.val ()).length (0, false) =
      ((w.get c).1.val, (w.get c).2) := by
    rw [hlen]
    exact getD_map_val w (List.getElem?_eq_getElem c.isLt)
  have hd₀ : down (w.map fun a => (a.1.val, a.2)) (List.replicate c.val ()) (w.get c).1.val =
      platDown (w.map fun a => a.1.val) c.val (w.get c).1.val := by
    rw [down_map_val, hlen]
  have hd₁ : down (w.map fun a => (a.1.val, a.2)) (List.replicate c.val ())
      ((w.get c).1.val + 1) = platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1) := by
    rw [down_map_val, hlen]
  have hodd : (platClosure n w).oddOver c = (w.get c).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = _
    cases (w.get c).2 <;> rfl
  have ho₀ := platOrientation_out_zero w h c
  have ho₁ := platOrientation_out_one w h c
  -- the labels at the four ends
  obtain ⟨f, hf⟩ : ∃ f : ZMod 4 → ℕ,
      f = fun k => (platClosure n w).edgeLabel (platOrientation w h) (c, k) := ⟨_, rfl⟩
  have hE : endLabels (w.map fun a => (a.1.val, a.2)) (4 * n * (w.length + 1))
      (List.replicate c.val ()) (w.get c).1.val
      (platDown (w.map fun a => a.1.val) c.val (w.get c).1.val)
      (platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1)) =
      [f 0, f 1, f 2, f 3] := by
    have key : ∀ (k : ZMod 4) (x : List Unit × ℕ × Bool), val x = platDart w (c, k) →
        f k = arcLabel (w.map fun a => (a.1.val, a.2)) (4 * n * (w.length + 1)) x
          (platDown (w.map fun a => a.1.val) x.1.length x.2.1) := by
      intro k x hx
      rw [hf]
      exact edgeLabel_platClosure w h (c, k) x hx
    have e₀ := key 0 (() :: List.replicate c.val (), (w.get c).1.val + 1, false)
      (by rw [val, List.length_cons, hlen]; rfl)
    have e₁ := key 1 (List.replicate c.val (), (w.get c).1.val + 1, true)
      (by rw [val, hlen]; rfl)
    have e₂ := key 2 (List.replicate c.val (), (w.get c).1.val, true) (by rw [val, hlen]; rfl)
    have e₃ := key 3 (() :: List.replicate c.val (), (w.get c).1.val, false)
      (by rw [val, List.length_cons, hlen]; rfl)
    simp only [List.length_cons, hlen] at e₀ e₁ e₂ e₃
    rw [platDown_succ_get_add_one] at e₀
    rw [platDown_succ_get] at e₃
    rw [e₀, e₁, e₂, e₃]
    rfl
  -- the end at which the under strand enters
  obtain ⟨u, hu, hval⟩ : ∃ u : ZMod 4,
      (platClosure n w).underIn (platOrientation w h) c = (c, u) ∧
        u.val = underEnd (w.get c).2 (platDown (w.map fun a => a.1.val) c.val (w.get c).1.val)
          (platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1)) := by
    unfold Diagram.PD.underIn
    rw [hodd]
    cases (w.get c).2
    · simp only [Bool.false_eq_true, if_false, ho₁]
      cases platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1)
      · exact ⟨3, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
    · simp only [if_true, ho₀]
      cases platDown (w.map fun a => a.1.val) c.val (w.get c).1.val
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
  have hsign : (if (platClosure n w).sign (platOrientation w h) c = 1 then 1 else 0) =
      bif (platDown (w.map fun a => a.1.val) c.val (w.get c).1.val ==
        !platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1)) != (w.get c).2
      then 1 else 0 := by
    unfold Diagram.PD.sign
    rw [hodd, ho₀, ho₁]
    cases (w.get c).2 <;> cases platDown (w.map fun a => a.1.val) c.val (w.get c).1.val <;>
      cases platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1) <;> rfl
  have hL : (platClosure n w).recordList (platOrientation w h) c =
      [f u, f (u + 1), f (u + 2), f (u + 2 + 1)] ++
        [bif (platDown (w.map fun a => a.1.val) c.val (w.get c).1.val ==
          !platDown (w.map fun a => a.1.val) c.val ((w.get c).1.val + 1)) != (w.get c).2
        then 1 else 0] := by
    unfold Diagram.PD.recordList
    rw [hu, hsign, hf]
    rfl
  rw [hL, drop_append_take_ends f u, hval]
  unfold crossingRecord recordOf
  simp only [hget, hd₀, hd₁]
  rw [hE]

end Model

end PlatRecord

end Braid

namespace JonesApproximation

open Braid

/-- The numbers of the record code of the plat closure of a word on `2 * n` strands with letters
written as numbers, for the orientation in which the strands that start at the even positions
point down: the number of letters, the record of the crossing of each letter, and a zero for
each pair of positions `2 * k`, `2 * k + 1` that no letter crosses. -/
def platRecordNumbers (n : ℕ) (W : List (ℕ × Bool)) : List ℕ :=
  W.length :: (((List.range W.length).flatMap fun c =>
      PlatRecord.crossingRecord W (4 * n * (W.length + 1)) (List.replicate c ())) ++
    List.replicate ((List.range n).filter fun k =>
      W.all fun x => x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length 0)

/-- **The record code of a plat closure.** For a braid word on `2 * n` strands whose strands come
back to their positions, the word that writes the plat closure with the orientation
`Braid.platOrientation` is the word of the numbers written by the program
`JonesApproximation.platRecordNumbers` from the letters of the word. -/
theorem recordCode_platClosure_eq {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : platPerm (w.map fun x => x.1.val) = 1) :
    (platClosure n w).recordCode (platOrientation w h) =
      Complexity.natListCode (platRecordNumbers n (natWord w)) := by
  unfold Diagram.PD.recordCode platRecordNumbers natWord
  have hloops : (platClosure n w).loops = ((List.range n).filter fun k =>
      (w.map fun a => (a.1.val, a.2)).all fun x =>
        x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length := by
    change ((List.range n).filter fun k =>
      w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length = _
    simp only [List.all_map, Function.comp_def]
  have hrec : (List.finRange (platClosure n w).numCrossings).flatMap
      ((platClosure n w).recordList (platOrientation w h)) =
      (List.range (w.map fun a => (a.1.val, a.2)).length).flatMap fun c =>
        PlatRecord.crossingRecord (w.map fun a => (a.1.val, a.2))
          (4 * n * ((w.map fun a => (a.1.val, a.2)).length + 1)) (List.replicate c ()) := by
    rw [List.length_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun c _ => PlatRecord.recordList_platClosure w h c
  rw [hrec, hloops, List.length_map]
  rfl

end JonesApproximation
