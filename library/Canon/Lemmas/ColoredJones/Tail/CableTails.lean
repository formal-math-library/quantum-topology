/-
The tails of the oriented arcs of a cable.
-/
import Canon.Lemmas.ColoredJones.Tail.BandGrid
import Canon.Lemmas.ColoredJones.Tail.BandArcs
import Canon.Lemmas.Diagram.Cable

/-!
# The oriented cable

A cable inherits the orientation of the code.  The tail of one of its arcs is named by the tail
`d` of an arc of the code whose side of a grid it points to, the number of its copy from the left
and the number of crossings of the grid between it and that side.  The three numbers describe the
crossings of the cable and their arriving arcs.

## Main results

* `Diagram.PD.cableOrientation`: the orientation of a cable.
* `Diagram.PD.cableTail_bijective`: the names of the tails.
* `Diagram.PD.cableTail_arriving`, `Diagram.PD.cableCell_spec`: arriving arcs and crossings.
-/

open Finset

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation) (m : D.Component → ℕ)

/-- The over strand leaves next to the under one. -/
theorem outOver_eq_smooth (c : D.Crossing) :
    D.outOver o c = D.smooth (fun _ => !D.crossingKind o c) (D.outUnder o c) := by
  obtain ⟨p, r, hu, hv, hp, -, hk⟩ := D.exists_crossing_darts o c
  rw [hu, hv, smooth, hp]
  rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rw [hk]
  · rfl
  · exact Prod.ext rfl ((by decide : ∀ p : ZMod 4, p + 3 = p - 1) p)

/-- The other strand at the crossing of a leaving dart. -/
theorem strandMult_rot_outDart (over : Bool) (c : D.Crossing) :
    D.strandMult m (D.rot (D.outDart o over c)) = D.strandMult m (D.outDart o (!over) c) := by
  have h : D.isOver (D.rot (D.outDart o over c)) = !over := by
    rw [rot, D.isOver_rot, Prod.mk.eta, isOver_outDart]
  have hc : (D.rot (D.outDart o over c)).1 = c := D.outDart_fst o over c
  cases hout : o.out (D.rot (D.outDart o over c))
  · have h1 : o.out (D.opp (D.rot (D.outDart o over c))) = true := by rw [o.out_opp, hout]; rfl
    have h2 := D.eq_outDart o h1
    have h3 : D.isOver (D.opp (D.rot (D.outDart o over c))) = !over := by
      rw [← h]
      generalize D.rot (D.outDart o over c) = e
      obtain ⟨c', i⟩ := e
      rw [opp, show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
    rw [h3, opp_fst, hc] at h2
    rw [← D.strandMult_opp m (D.rot _), h2]
  · have h2 := D.eq_outDart o hout
    rw [h, hc] at h2
    rw [← h2]

/-- A dart of a drawn strand is kept exactly when the other strand is drawn. -/
theorem inCable_iff_of_pos {d : D.Dart} (h : 0 < D.strandMult m d) :
    D.InCable m d.1 ↔ 0 < D.strandMult m (D.rot d) := by
  refine ⟨fun hd => InCable.strandMult_pos hd _, fun hr => ?_⟩
  obtain ⟨c, i⟩ := d
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl <;>
    simp only [rot, show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] at hr <;>
    constructor <;> dsimp only <;> omega

/-- The dart at the next kept crossing faces against the direction of the strand. -/
theorem out_nextInCableAux (f : ℕ) :
    ∀ d, o.out (D.nextInCableAux m f d) = !o.out d := by
  induction f with
  | zero => exact o.out_edge
  | succ f ih =>
    intro d
    rw [nextInCableAux]
    split_ifs
    · exact o.out_edge d
    · rw [ih, o.out_opp, o.out_edge, Bool.not_not]

/-- The strand to the next kept crossing is on one component. -/
theorem componentOf_nextInCableAux (f : ℕ) :
    ∀ d, D.componentOf (D.nextInCableAux m f d) = D.componentOf d := by
  induction f with
  | zero => exact D.componentOf_edge
  | succ f ih =>
    intro d
    rw [nextInCableAux]
    split_ifs
    · exact D.componentOf_edge d
    · rw [ih, componentOf_opp, componentOf_edge]

/-- **The orientation that a cable inherits.** -/
def cableOrientation : (D.cable m).Orientation where
  out x := o.out (D.cableCoord m x).1
  out_edge x := by
    by_cases hs : (D.cableCoord m x).2.2 = 0
    · rw [D.cableCoord_edge_of_eq_zero m x hs]
      exact D.out_nextInCableAux o m _ _
    · rw [D.cableCoord_edge_of_ne_zero m x hs]
      exact o.out_opp _
  out_opp x := by
    rw [cableCoord_opp]
    exact o.out_opp _
  loopDir _ := true

/-- The number of a copy from the left, for a leaving dart. -/
def leftIndex (z : D.Dart × ℕ × ℕ) : ℕ :=
  if D.isOver z.1 then D.strandMult m z.1 - 1 - z.2.1 else z.2.1

/-- The names of the tails of the arcs of a cable: a leaving dart of the code, a copy from the
left and a place before its side. -/
abbrev CableSlot : Type :=
  (d : {d : D.Dart // o.out d = true}) × Fin (D.strandMult m d.1) × Fin (D.strandMult m (D.rot d.1))

/-- The values of a function on the names, elsewhere `0`. -/
def slotValue (f : D.CableSlot o m → Fin 2) (d : D.Dart) (k j : ℕ) : Fin 2 :=
  if h : o.out d = true ∧ k < D.strandMult m d ∧ j < D.strandMult m (D.rot d) then
    f ⟨⟨d, h.1⟩, ⟨k, h.2.1⟩, ⟨j, h.2.2⟩⟩
  else 0

/-- The value on the segment `j` of a copy through a crossing that it leaves at `d`: beyond the
grid it is that of the last kept crossing before. -/
def cellValue (f : D.CableSlot o m → Fin 2) (d : D.Dart) (k j : ℕ) : Fin 2 :=
  if j < D.strandMult m (D.rot d) then D.slotValue o m f d k j
  else D.slotValue o m f (D.nextInCable m (D.opp d)) k 0

/-- The name of a tail of the cable. -/
def cableTail (x : {x : (D.cable m).Dart // (D.cableOrientation o m).out x = true}) :
    D.CableSlot o m :=
  ⟨⟨(D.cableCoord m x.1).1, x.2⟩,
    ⟨D.leftIndex m (D.cableCoord m x.1), by
      have := (D.cableCoord_lt m x.1).1
      change D.leftIndex m (D.cableCoord m x.1) < D.strandMult m (D.cableCoord m x.1).1
      unfold leftIndex
      split_ifs <;> omega⟩,
    ⟨(D.cableCoord m x.1).2.2, (D.cableCoord_lt m x.1).2⟩⟩

/-- Every tail of the cable has exactly one name. -/
theorem cableTail_bijective : Function.Bijective (D.cableTail o m) := by
  have hext : ∀ {a b : D.CableSlot o m}, a.1.1 = b.1.1 → (a.2.1 : ℕ) = b.2.1 →
      (a.2.2 : ℕ) = b.2.2 → a = b := by
    rintro ⟨⟨d, hd⟩, k, j⟩ ⟨⟨d', hd'⟩, k', j'⟩ (rfl : d = d') h1 h2
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  refine ⟨fun x y h => Subtype.ext (D.cableCoord_injective m ?_), fun z => ?_⟩
  · have h1 : (D.cableCoord m x.1).1 = (D.cableCoord m y.1).1 :=
      congrArg (fun z : D.CableSlot o m => z.1.1) h
    have h2 : D.leftIndex m (D.cableCoord m x.1) = D.leftIndex m (D.cableCoord m y.1) :=
      congrArg (fun z : D.CableSlot o m => (z.2.1 : ℕ)) h
    have h3 : (D.cableCoord m x.1).2.2 = (D.cableCoord m y.1).2.2 :=
      congrArg (fun z : D.CableSlot o m => (z.2.2 : ℕ)) h
    have hx := (D.cableCoord_lt m x.1).1
    have hy := (D.cableCoord_lt m y.1).1
    refine Prod.ext h1 (Prod.ext ?_ h3)
    rw [leftIndex, leftIndex, ← h1] at h2
    rw [← h1] at hy
    split_ifs at h2 <;> omega
  · obtain ⟨⟨d, hd⟩, k, j⟩ := z
    have hk : (k : ℕ) < D.strandMult m d := k.2
    obtain ⟨x, hx⟩ := (D.mem_range_cableCoord m (d,
      (if D.isOver d then D.strandMult m d - 1 - k else k), (j : ℕ))).2
        ⟨by dsimp only; split_ifs <;> omega, by dsimp only; rw [strandMult_smooth]; exact j.2⟩
    refine ⟨⟨x, by rw [cableOrientation]; dsimp only; rw [hx]; exact hd⟩, hext ?_ ?_ ?_⟩
    · exact congrArg Prod.fst hx
    · change D.leftIndex m (D.cableCoord m x) = k
      rw [hx, leftIndex]
      dsimp only
      split_ifs <;> omega
    · exact congrArg (fun z => z.2.2) hx

/-- A function on the names at the name of a tail. -/
theorem apply_cableTail (f : D.CableSlot o m → Fin 2)
    (x : {x : (D.cable m).Dart // (D.cableOrientation o m).out x = true}) :
    f (D.cableTail o m x) = D.slotValue o m f (D.cableCoord m x.1).1
      (D.leftIndex m (D.cableCoord m x.1)) (D.cableCoord m x.1).2.2 := by
  rw [slotValue, dif_pos ⟨x.2, (D.cableTail o m x).2.1.2, (D.cableTail o m x).2.2.2⟩]
  rfl

/-- **The arriving arc of a copy** is one place further from the side, or on the last kept
crossing before. -/
theorem cableTail_arriving (f : D.CableSlot o m → Fin 2) (x : (D.cable m).Dart)
    (h : (D.cableOrientation o m).out ((D.cable m).edge ((D.cable m).opp x)) = true) :
    f (D.cableTail o m ⟨_, h⟩) = D.cellValue o m f (D.cableCoord m x).1
      (D.leftIndex m (D.cableCoord m x)) ((D.cableCoord m x).2.2 + 1) := by
  obtain ⟨hr, hs⟩ := D.cableCoord_lt m x
  rw [D.apply_cableTail o m f]
  have hc := D.cableCoord_opp m x
  obtain ⟨d, r, s, hx⟩ : ∃ d r s, D.cableCoord m x = (d, r, s) := ⟨_, _, _, rfl⟩
  simp only [hx] at hr hs hc ⊢
  have hisOver : D.isOver (D.opp d) = D.isOver d := by
    obtain ⟨c, i⟩ := d
    rw [opp, show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  by_cases hlt : s + 1 < D.strandMult m (D.rot d)
  · have hz : (D.cableCoord m ((D.cable m).opp x)).2.2 ≠ 0 := by
      rw [hc]
      dsimp only
      omega
    rw [D.cableCoord_edge_of_ne_zero m _ hz, hc, cellValue, if_pos hlt]
    simp only [opp_opp, strandMult_opp, strandMult_smooth, leftIndex]
    have hrot : D.strandMult m (D.rot (D.opp d)) = D.strandMult m (D.rot d) := by
      rw [show D.rot (D.opp d) = D.opp (D.rot d) from Prod.ext rfl (by dsimp only [rot, opp]; ring),
        strandMult_opp]
    rw [hrot, show D.strandMult m (D.rot d) - (D.strandMult m (D.rot d) - 1 - s) = s + 1 by omega,
      show D.strandMult m d - 1 - (D.strandMult m d - 1 - r) = r by omega]
  · have hz : (D.cableCoord m ((D.cable m).opp x)).2.2 = 0 := by
      rw [hc]
      dsimp only
      omega
    rw [D.cableCoord_edge_of_eq_zero m _ hz, hc, cellValue, if_neg hlt]
    simp only [leftIndex, strandMult_opp, D.strandMult_nextInCable, hisOver]
    congr 1
    revert hr
    generalize D.isOver d = b₁
    generalize D.isOver (D.nextInCable m (D.opp d)) = b₂
    intro hr
    cases b₁ <;> cases b₂ <;> simp <;> omega

/-- The leaving darts of a crossing of the cable lie over those of the crossing beneath. -/
theorem cableCoord_outDart (over : Bool) (z : (D.cable m).Crossing) :
    (D.cableCoord m ((D.cable m).outDart (D.cableOrientation o m) over z)).1 =
      D.outDart o over (D.cableTriple m z).1 := by
  have h := D.eq_outDart o
    (d := (D.cableCoord m ((D.cable m).outDart (D.cableOrientation o m) over z)).1)
    ((D.cable m).out_outDart (D.cableOrientation o m) over z)
  rwa [← D.cable_isOver_eq m, isOver_outDart,
    show (D.cableCoord m ((D.cable m).outDart (D.cableOrientation o m) over z)).1.1 =
      (D.cableTriple m ((D.cable m).outDart (D.cableOrientation o m) over z).1).1 from rfl,
    outDart_fst] at h

/-- The crossing of a grid that is a crossing of the cable: the copies from the left. -/
def cableCell (z : (D.cable m).Crossing) :
    (c : D.Crossing) ×
      Fin (D.strandMult m (D.outUnder o c)) × Fin (D.strandMult m (D.outOver o c)) :=
  ⟨(D.cableTriple m z).1,
    ⟨D.leftIndex m (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)), by
      have h :=
        (D.cableTail o m ⟨_, (D.cable m).out_outDart (D.cableOrientation o m) false z⟩).2.1.2
      exact h.trans_eq (congrArg (D.strandMult m) (D.cableCoord_outDart o m false z))⟩,
    ⟨D.leftIndex m (D.cableCoord m ((D.cable m).outOver (D.cableOrientation o m) z)), by
      have h := (D.cableTail o m ⟨_, (D.cable m).out_outDart (D.cableOrientation o m) true z⟩).2.1.2
      exact h.trans_eq (congrArg (D.strandMult m) (D.cableCoord_outDart o m true z))⟩⟩

/-- **A crossing of the cable** has the kind of the crossing beneath and its places in the grid
are those of the copies. -/
theorem cableCell_spec (z : (D.cable m).Crossing) :
    (D.cable m).crossingKind (D.cableOrientation o m) z = D.crossingKind o (D.cableCell o m z).1 ∧
    (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)).1 =
      D.outUnder o (D.cableCell o m z).1 ∧
    (D.cableCoord m ((D.cable m).outOver (D.cableOrientation o m) z)).1 =
      D.outOver o (D.cableCell o m z).1 ∧
    (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)).2.2 =
      gridDepth (D.crossingKind o (D.cableCell o m z).1)
        (D.strandMult m (D.outOver o (D.cableCell o m z).1)) (D.cableCell o m z).2.2 ∧
    (D.cableCoord m ((D.cable m).outOver (D.cableOrientation o m) z)).2.2 =
      gridDepth (!D.crossingKind o (D.cableCell o m z).1)
        (D.strandMult m (D.outUnder o (D.cableCell o m z).1)) (D.cableCell o m z).2.1 := by
  have hU := fun b => D.cableCoord_outDart o m b z
  have hk : (D.cable m).crossingKind (D.cableOrientation o m) z =
      D.crossingKind o (D.cableTriple m z).1 := by
    have hs : ∀ b, ((D.cable m).outDart (D.cableOrientation o m) b z).2 =
        (D.outDart o b (D.cableTriple m z).1).2 :=
      fun b => congrArg Prod.snd (hU b)
    unfold crossingKind
    rw [decide_eq_decide]
    simp only [rot, Prod.ext_iff, outOver, outUnder, outDart_fst, hs, true_and]
  obtain ⟨hr, hs⟩ := D.cableCoord_lt m ((D.cable m).outUnder (D.cableOrientation o m) z)
  have ho := (D.cable m).outOver_eq_smooth (D.cableOrientation o m) z
  rw [hk] at ho
  have hrot := D.strandMult_rot_outDart o m false (D.cableTriple m z).1
  have hov := D.isOver_outDart o false (D.cableTriple m z).1
  refine ⟨hk, hU false, hU true, ?_⟩
  have hq : ((D.cableCell o m z).2.2 : ℕ) =
      D.leftIndex m (D.cableCoord m ((D.cable m).outOver (D.cableOrientation o m) z)) := rfl
  have hp : ((D.cableCell o m z).2.1 : ℕ) =
      D.leftIndex m (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)) := rfl
  rw [hp, hq, show (D.cableCell o m z).1 = (D.cableTriple m z).1 from rfl, leftIndex, leftIndex]
  simp only [outUnder, outOver] at ho hr hs ⊢
  simp only [hU, hov, D.isOver_outDart, Bool.false_eq_true, if_false, if_true]
  rw [hU false] at hr hs
  rw [hrot] at hs
  simp only [Bool.not_false] at hs hr hrot
  cases hb : D.crossingKind o (D.cableTriple m z).1 <;> rw [hb] at ho <;> rw [ho]
  · rw [Bool.not_false, cableCoord_smooth_true, strandMult_smooth]
    simp only [hU false, hrot, gridDepth, cond_true, cond_false, and_true]
    omega
  · rw [Bool.not_true, cableCoord_smooth_false]
    simp only [gridDepth, cond_true, cond_false, and_true]
    omega

/-- Every crossing of the cable has exactly one name. -/
theorem cableCell_bijective : Function.Bijective (D.cableCell o m) := by
  refine ⟨fun z z' h => ?_, fun w => ?_⟩
  · obtain ⟨-, hz1, -, hz2, -⟩ := D.cableCell_spec o m z
    obtain ⟨-, hz1', -, hz2', -⟩ := D.cableCell_spec o m z'
    have hx := (D.cableTail_bijective o m).1
      (a₁ := ⟨_, (D.cable m).out_outDart (D.cableOrientation o m) false z⟩)
      (a₂ := ⟨_, (D.cable m).out_outDart (D.cableOrientation o m) false z'⟩)
    have hd : (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)).1 =
        (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z')).1 := by
      rw [hz1, hz1', h]
    have hk : ((D.cableCell o m z).2.1 : ℕ) = (D.cableCell o m z').2.1 := by rw [h]
    have hj : (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z)).2.2 =
        (D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z')).2.2 := by
      rw [hz2, hz2', h]
    have hcoord : D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z) =
        D.cableCoord m ((D.cable m).outUnder (D.cableOrientation o m) z') := by
      change D.leftIndex m _ = D.leftIndex m _ at hk
      have hx := (D.cableCoord_lt m ((D.cable m).outUnder (D.cableOrientation o m) z)).1
      have hy := (D.cableCoord_lt m ((D.cable m).outUnder (D.cableOrientation o m) z')).1
      refine Prod.ext hd (Prod.ext ?_ hj)
      rw [leftIndex, leftIndex, ← hd] at hk
      rw [← hd] at hy
      split_ifs at hk <;> omega
    have := congrArg Prod.fst (D.cableCoord_injective m hcoord)
    rwa [outUnder, outUnder, outDart_fst, outDart_fst] at this
  · obtain ⟨c, p, q⟩ := w
    have hp := p.2
    have hq := q.2
    have hrot : D.strandMult m (D.rot (D.outUnder o c)) = D.strandMult m (D.outOver o c) :=
      D.strandMult_rot_outDart o m false c
    have hd : gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q <
        D.strandMult m (D.outOver o c) := by
      unfold gridDepth
      cases D.crossingKind o c <;> simp only [cond_true, cond_false] <;> omega
    obtain ⟨x, hx⟩ := (D.mem_range_cableCoord m (D.outUnder o c, (p : ℕ),
      gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q)).2
        ⟨hp, by dsimp only; rw [strandMult_smooth, hrot]; exact hd⟩
    have hxo : (D.cableOrientation o m).out x = true := by
      change o.out (D.cableCoord m x).1 = true
      rw [hx]
      exact D.out_outDart o false c
    have hxu : x = (D.cable m).outUnder (D.cableOrientation o m) x.1 := by
      have h := (D.cable m).eq_outDart (D.cableOrientation o m) hxo
      rwa [D.cable_isOver_eq, hx, show D.isOver (D.outUnder o c, (p : ℕ), _).1 = false from
        D.isOver_outDart o false c] at h
    refine ⟨x.1, ?_⟩
    obtain ⟨-, h1, -, h2, -⟩ := D.cableCell_spec o m x.1
    rw [← hxu, hx] at h1 h2
    dsimp only at h1 h2
    have hc : (D.cableCell o m x.1).1 = c := by
      have := congrArg Prod.fst h1
      rwa [outUnder, outUnder, outDart_fst, outDart_fst, eq_comm] at this
    have hpv : ((D.cableCell o m x.1).2.1 : ℕ) = p := by
      change D.leftIndex m _ = _
      rw [← hxu, hx, leftIndex, show D.isOver (D.outUnder o c, (p : ℕ), _).1 = false from
        D.isOver_outDart o false c]
      rfl
    have hqv : ((D.cableCell o m x.1).2.2 : ℕ) = q := by
      revert h2 hc
      generalize D.cableCell o m x.1 = w
      obtain ⟨c', p'', q''⟩ := w
      rintro h2 (rfl : c' = c)
      have hlt := q''.2
      revert h2
      unfold gridDepth
      cases D.crossingKind o c' <;> simp only [cond_true, cond_false] <;> omega
    revert hpv hqv hc
    generalize D.cableCell o m x.1 = w
    obtain ⟨c', p'', q''⟩ := w
    rintro (rfl : c' = c) hpv hqv
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hpv) (Fin.ext hqv)))

end PD

end Diagram
