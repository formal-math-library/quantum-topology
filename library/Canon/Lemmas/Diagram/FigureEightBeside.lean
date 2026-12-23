/-
A diagram beside a figure eight: a component without crossings is reversed by two first moves.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Detach
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# A diagram beside a figure eight

A component without crossings of a link diagram is a round circle away from the rest of the
diagram.  A first Reidemeister move turns it into a figure eight, a component with one crossing and
two loops, and a second first move removes the other loop of the figure eight: what is left is
the circle passed in the other direction.  This file writes the two moves down for the codes
`Diagram.PD`.

## Main definitions

* `Diagram.besideEightEdge`: the arcs of a code beside a figure eight.
* `Diagram.PD.besideEight`: a diagram beside a figure eight.
* `Diagram.PD.Orientation.besideEight`: its orientation.

## Main results

* `Diagram.isPlanarPairing_besideEightEdge`: a planar pairing beside a figure eight is planar.
* `Diagram.PD.addsOrientedCurl_besideEight`: a diagram with a circle without crossings is the
  diagram beside a figure eight with either loop of the figure eight removed.
* `Diagram.PD.exists_isOrientedReidemeisterMove_reverse_loop`: in every oriented diagram, the
  direction of any component without crossings is reversed by two first moves, which keep the
  directions of all other components.
-/

namespace Diagram

/-- The pairing of the four ends at the crossing of a figure eight: `0` with `1` and `2` with
`3`. -/
def eightPartner : ZMod 4 → ZMod 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- The pairing `eightPartner` of the four ends at the crossing of a figure eight is an involution.
-/
theorem eightPartner_eightPartner : ∀ i, eightPartner (eightPartner i) = i := by decide

/-- The pairing `eightPartner` has no fixed point. -/
theorem eightPartner_ne : ∀ i, eightPartner i ≠ i := by decide

/-- The arcs `edge` beside a figure eight: the crossing `0` is that of the figure eight, with its
ends paired by `eightPartner`, and the crossing `c.succ` carries the arcs of the crossing `c`. -/
def besideEightEdge {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (d : Fin (n + 1) × ZMod 4) :
    Fin (n + 1) × ZMod 4 :=
  Fin.cases (motive := fun _ => Fin (n + 1) × ZMod 4) (0, eightPartner d.2)
    (fun c => ((edge (c, d.2)).1.succ, (edge (c, d.2)).2)) d.1

/-- At the crossing `0`, that of the figure eight, `besideEightEdge` pairs the end `i` with the end
`eightPartner i` of the same crossing. -/
@[simp]
theorem besideEightEdge_zero {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (i : ZMod 4) :
    besideEightEdge edge (0, i) = (0, eightPartner i) :=
  rfl

/-- At the crossing `c.succ`, `besideEightEdge edge` is `edge` at the crossing `c` with the crossing
of the other end shifted by one. -/
@[simp]
theorem besideEightEdge_succ {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (c : Fin n)
    (i : ZMod 4) :
    besideEightEdge edge (c.succ, i) = ((edge (c, i)).1.succ, (edge (c, i)).2) := by
  simp [besideEightEdge]

/-- If `edge` is an involution, then so is `besideEightEdge edge`. -/
theorem besideEightEdge_involutive {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (h : ∀ d, edge (edge d) = d) (d : Fin (n + 1) × ZMod 4) :
    besideEightEdge edge (besideEightEdge edge d) = d := by
  obtain ⟨c, i⟩ := d
  induction c using Fin.cases with
  | zero => rw [besideEightEdge_zero, besideEightEdge_zero, eightPartner_eightPartner]
  | succ c => rw [besideEightEdge_succ, besideEightEdge_succ, h]

/-- If `edge` has no fixed point, then neither has `besideEightEdge edge`. -/
theorem besideEightEdge_ne {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (h : ∀ d, edge d ≠ d) (d : Fin (n + 1) × ZMod 4) : besideEightEdge edge d ≠ d := by
  obtain ⟨c, i⟩ := d
  induction c using Fin.cases with
  | zero =>
    rw [besideEightEdge_zero]
    exact fun hh => eightPartner_ne i (congrArg Prod.snd hh)
  | succ c =>
    rw [besideEightEdge_succ]
    intro hh
    have h3 : (edge (c, i)).1.succ = c.succ := congrArg Prod.fst hh
    have h4 : (edge (c, i)).2 = i := congrArg Prod.snd hh
    exact h (c, i) (Prod.ext (Fin.succ_injective _ h3) h4)

/-- The over and under labels of a code beside a figure eight whose strand through the ends `1`
and `3` is the over strand. -/
def besideEightOver {n : ℕ} (isOver : Fin n × ZMod 4 → Bool) (d : Fin (n + 1) × ZMod 4) : Bool :=
  Fin.cases (motive := fun _ => Bool) (decide (d.2 = 1 ∨ d.2 = 3)) (fun c => isOver (c, d.2)) d.1

/-- At the crossing of the figure eight, the ends `1` and `3` are the over ends. -/
@[simp]
theorem besideEightOver_zero {n : ℕ} (isOver : Fin n × ZMod 4 → Bool) (i : ZMod 4) :
    besideEightOver isOver (0, i) = decide (i = 1 ∨ i = 3) :=
  rfl

/-- At the crossing `c.succ`, `besideEightOver isOver` has the labels of `isOver` at the crossing
`c`. -/
@[simp]
theorem besideEightOver_succ {n : ℕ} (isOver : Fin n × ZMod 4 → Bool) (c : Fin n) (i : ZMod 4) :
    besideEightOver isOver (c.succ, i) = isOver (c, i) := by
  simp [besideEightOver]

/-- The directions of a code beside a figure eight whose strand leaves the crossing at the ends
`0` and `3`. -/
def besideEightOut {n : ℕ} (out : Fin n × ZMod 4 → Bool) (d : Fin (n + 1) × ZMod 4) : Bool :=
  Fin.cases (motive := fun _ => Bool) (decide (d.2 = 0 ∨ d.2 = 3)) (fun c => out (c, d.2)) d.1

/-- At the crossing of the figure eight, the strand leaves at the ends `0` and `3`. -/
@[simp]
theorem besideEightOut_zero {n : ℕ} (out : Fin n × ZMod 4 → Bool) (i : ZMod 4) :
    besideEightOut out (0, i) = decide (i = 0 ∨ i = 3) :=
  rfl

/-- At the crossing `c.succ`, `besideEightOut out` has the directions of `out` at the crossing `c`.
-/
@[simp]
theorem besideEightOut_succ {n : ℕ} (out : Fin n × ZMod 4 → Bool) (c : Fin n) (i : ZMod 4) :
    besideEightOut out (c.succ, i) = out (c, i) := by
  simp [besideEightOut]

/-- A face potential on the figure eight: `0` on the face around it, which passes the ends `0`
and `2`, and the values `a`, `b` inside its two loops. -/
def eightPotential (a b : ℚ) : ZMod 4 → ℚ
  | 0 => 0
  | 1 => a
  | 2 => 0
  | 3 => b

/-- Every element of `ZMod 4` is one of `0`, `1`, `2`, `3`. -/
theorem zmod_four_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i

/-- **A planar pairing beside a figure eight is planar.**  A flow on the larger code restricts to
a flow on the given one, which has a face potential; on the figure eight the flow is the
coboundary of the potential with the value zero around it. -/
theorem isPlanarPairing_besideEightEdge {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (h2 : ∀ d, edge d ≠ d) (hp : IsPlanarPairing edge) :
    IsPlanarPairing (besideEightEdge edge) := by
  obtain ⟨h1, hp⟩ := hp
  refine ⟨besideEightEdge_involutive h1,
    faceCount_eq_of_flows _ _ (besideEightEdge_ne h2) fun z hz hc => ?_⟩
  obtain ⟨g, hg, hzg⟩ := exists_flow_potential edge h1 h2 hp (fun d => z (d.1.succ, d.2))
    (fun d => by simpa using hz (d.1.succ, d.2)) fun c => hc c.succ
  have h01 : z (0, 1) = -z (0, 0) := hz (0, 0)
  have h23 : z (0, 3) = -z (0, 2) := hz (0, 2)
  refine ⟨fun d => Fin.cases (motive := fun _ => ℚ)
    (eightPotential (-(z (0, 0) : ℚ)) (-(z (0, 2) : ℚ)) d.2) (fun c => g (c, d.2)) d.1, ?_, ?_⟩
  · rintro ⟨c, i⟩
    induction c using Fin.cases with
    | zero =>
      rw [besideEightEdge_zero]
      rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> rfl
    | succ c =>
      rw [besideEightEdge_succ]
      simpa using hg (c, i)
  · rintro ⟨c, i⟩
    induction c using Fin.cases with
    | zero =>
      rw [besideEightEdge_zero]
      rcases zmod_four_cases i with rfl | rfl | rfl | rfl
      · show (z (0, 0) : ℚ) = 0 - -(z (0, 0) : ℚ)
        ring
      · show (z (0, 1) : ℚ) = -(z (0, 0) : ℚ) - 0
        rw [h01]
        push_cast
        ring
      · show (z (0, 2) : ℚ) = 0 - -(z (0, 2) : ℚ)
        ring
      · show (z (0, 3) : ℚ) = -(z (0, 2) : ℚ) - 0
        rw [h23]
        push_cast
        ring
    | succ c =>
      rw [besideEightEdge_succ]
      simpa using hzg (c, i)

namespace PD

/-- The diagram `D` beside a figure eight, with `loops` components without crossings: the
crossing `0` is that of the figure eight, a positive curl with arcs between its darts `0`, `1`
and between its darts `2`, `3`, the strand through the darts `1` and `3` being the over strand;
the crossing `c.succ` is the crossing `c` of `D`. -/
def besideEight (D : PD) (loops : ℕ) : PD where
  numCrossings := D.numCrossings + 1
  edge := besideEightEdge D.edge
  edge_edge := besideEightEdge_involutive D.edge_edge
  edge_ne := besideEightEdge_ne D.edge_ne
  isOver := besideEightOver D.isOver
  isOver_rot c i := by
    induction c using Fin.cases with
    | zero => exact (by decide : ∀ j : ZMod 4,
        decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3)) i
    | succ c =>
      rw [besideEightOver_succ, besideEightOver_succ]
      exact D.isOver_rot c i
  loops := loops
  planar := ⟨isPlanarPairing_besideEightEdge D.edge_ne D.planar.out⟩

/-- The orientation of the diagram `D` beside a figure eight that is the orientation `o` on the
crossings of `D`, in which the strand of the figure eight leaves its crossing at the darts `0`
and `3`, and in which the components without crossings have the directions `ld`. -/
def Orientation.besideEight {D : PD} (o : D.Orientation) {m : ℕ} (ld : Fin m → Bool) :
    (D.besideEight m).Orientation where
  out := besideEightOut o.out
  out_edge := by
    rintro ⟨c, i⟩
    induction c using Fin.cases with
    | zero => exact (by decide : ∀ j : ZMod 4,
        decide (eightPartner j = 0 ∨ eightPartner j = 3) = !decide (j = 0 ∨ j = 3)) i
    | succ c =>
      show besideEightOut o.out (besideEightEdge D.edge (c.succ, i)) =
        !besideEightOut o.out (c.succ, i)
      rw [besideEightEdge_succ, besideEightOut_succ, besideEightOut_succ]
      exact o.out_edge (c, i)
  out_opp := by
    rintro ⟨c, i⟩
    induction c using Fin.cases with
    | zero => exact (by decide : ∀ j : ZMod 4,
        decide (j + 2 = 0 ∨ j + 2 = 3) = !decide (j = 0 ∨ j = 3)) i
    | succ c =>
      show besideEightOut o.out (c.succ, i + 2) = !besideEightOut o.out (c.succ, i)
      rw [besideEightOut_succ, besideEightOut_succ]
      exact o.out_opp (c, i)
  loopDir := ld

/-- Pulling the strand straight through the crossing of the figure eight beside `D` leaves `D`
with one more component without crossings, all directions at the crossings being kept. -/
theorem erasesCarrying_besideEight (D : PD) (o : D.Orientation) {m : ℕ} (hm : D.loops = m + 1)
    (ld : Fin m → Bool) :
    (D.besideEight m).ErasesCarrying [(0 : Fin (D.numCrossings + 1))] D (o.besideEight ld).out
      o.out := by
  set E : Fin (D.numCrossings + 1) × ZMod 4 → Fin (D.numCrossings + 1) × ZMod 4 :=
    besideEightEdge D.edge with hE
  have h1 : ∀ d, E (E d) = d := besideEightEdge_involutive D.edge_edge
  have h2 : ∀ d, E d ≠ d := besideEightEdge_ne D.edge_ne
  have hab : ((0 : Fin (D.numCrossings + 1)), (0 : ZMod 4)) ≠ (0, 2) :=
    fun hh => (by decide : (0 : ZMod 4) ≠ 2) (congrArg Prod.snd hh)
  refine ⟨Fin.succ, fun _ => 0,
    ⟨?_, Fin.succ_injective _, fun b => ?_, fun x i => ?_, fun x i => ?_⟩, fun x i => ?_⟩
  · -- one strand closes up
    have hp : detach E (0, 0) (0, 2) (0, 1) = (0, 3) := detach_partner h1 h2 hab
    have hq : E (0, 0) ≠ (0, 2) := fun hh => (by decide : (1 : ZMod 4) ≠ 2) (congrArg Prod.snd hh)
    show D.loops = m + (0 + (if E (0, 0) = (0, 2) then 1 else 0) +
      (if detach E (0, 0) (0, 2) (0, 1) = (0, 3) then 1 else 0))
    rw [if_neg hq, if_pos hp, hm]
  · constructor
    · intro hb x hx
      exact Fin.succ_ne_zero x (hx.trans (List.mem_singleton.1 hb))
    · intro hb
      refine List.mem_singleton.2 ?_
      induction b using Fin.cases with
      | zero => rfl
      | succ c => exact absurd rfl (hb c)
  · -- the arcs away from the figure eight are kept
    have ne : ∀ (y : Fin D.numCrossings) (j k : ZMod 4),
        ((y.succ, j) : Fin (D.numCrossings + 1) × ZMod 4) ≠ (0, k) :=
      fun y j k hh => Fin.succ_ne_zero y (congrArg Prod.fst hh)
    have he : E (x.succ, i + 0) = ((D.edge (x, i)).1.succ, (D.edge (x, i)).2 + 0) := by
      rw [add_zero, add_zero]
      exact besideEightEdge_succ D.edge x i
    have e1 : detach E (0, 0) (0, 2) (x.succ, i + 0) =
        ((D.edge (x, i)).1.succ, (D.edge (x, i)).2 + 0) :=
      detach_of_pair h1 he (ne _ _ _) (ne _ _ _) (ne _ _ _) (ne _ _ _)
    exact detach_of_pair (detach_detach h1 _ _) e1 (ne _ _ _) (ne _ _ _) (ne _ _ _) (ne _ _ _)
  · show besideEightOver D.isOver (x.succ, i + 0) = D.isOver (x, i)
    rw [add_zero, besideEightOver_succ]
  · show besideEightOut o.out (x.succ, i + 0) = o.out (x, i)
    rw [add_zero, besideEightOut_succ]

/-- A diagram with a component without crossings is the diagram beside a figure eight with a
loop of the figure eight removed: the loop passed counterclockwise, which the strand enters along
the under strand, or the loop passed clockwise, which it enters along the over strand. -/
theorem addsOrientedCurl_besideEight (D : PD) (o : D.Orientation) {m : ℕ} (hm : D.loops = m + 1)
    (ld : Fin m → Bool) (ccw : Bool) :
    AddsOrientedCurl ccw (!ccw) ⟨D, o⟩ ⟨D.besideEight m, o.besideEight ld⟩ := by
  cases ccw
  · exact ⟨((0 : Fin (D.numCrossings + 1)), (2 : ZMod 4)), rfl, rfl, rfl,
      erasesCarrying_besideEight D o hm ld⟩
  · exact ⟨((0 : Fin (D.numCrossings + 1)), (0 : ZMod 4)), rfl, rfl, rfl,
      erasesCarrying_besideEight D o hm ld⟩

/-- **A component without crossings is reversed by two first moves.**  In an oriented diagram let
`i` be a component without crossings.  A first move adds a curl to it, the new loop being passed
in either sense, and a second first move removes the other loop of the figure eight so obtained:
the result is the diagram with the direction of the component `i` reversed.  The diagram `K` in
between has one crossing more and one component without crossings less, and the other components
without crossings have in `K` the directions that they have in the given diagram. -/
theorem exists_isOrientedReidemeisterMove_reverse_loop (D : PD) (o : D.Orientation)
    (i : Fin D.loops) (ccw : Bool) :
    ∃ (K : PD) (oK : K.Orientation) (h : K.loops + 1 = D.loops),
      K.numCrossings = D.numCrossings + 1 ∧
      (∀ j : Fin K.loops,
        oK.loopDir j = o.loopDir (Fin.cast h ((Fin.cast h.symm i).succAbove j))) ∧
      IsOrientedReidemeisterMove (.inl (ccw, !ccw)) ⟨D, o⟩ ⟨K, oK⟩ ∧
      IsOrientedReidemeisterMove (.inl (!ccw, ccw)) ⟨K, oK⟩
        ⟨D, ⟨o.out, o.out_edge, o.out_opp, Function.update o.loopDir i (!o.loopDir i)⟩⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, D.loops = m + 1 := ⟨D.loops - 1, by have := i.pos; omega⟩
  have hg : Function.Injective fun j : Fin m => Fin.cast hm.symm ((Fin.cast hm i).succAbove j) :=
    (Fin.cast_injective hm.symm).comp Fin.succAbove_right_injective
  have hne : ∀ j : Fin m, Fin.cast hm.symm ((Fin.cast hm i).succAbove j) ≠ i := by
    intro j hj
    have hv : ((Fin.cast hm i).succAbove j).1 = (Fin.cast hm i).1 :=
      congrArg (Fin.val (n := D.loops)) hj
    exact Fin.succAbove_ne (Fin.cast hm i) j (Fin.ext hv)
  refine ⟨D.besideEight m, o.besideEight fun j =>
    o.loopDir (Fin.cast hm.symm ((Fin.cast hm i).succAbove j)), hm.symm, rfl, fun j => rfl,
    Or.inl ⟨addsOrientedCurl_besideEight D o hm _ ccw,
      loopsAmong_of_injective (X := ⟨D, o⟩) _ hg fun j => rfl⟩,
    Or.inr ⟨?_, loopsAmong_of_injective
      (X := ⟨D, ⟨o.out, o.out_edge, o.out_opp, Function.update o.loopDir i (!o.loopDir i)⟩⟩) _ hg
      fun j => Function.update_of_ne (hne j) _ _⟩⟩
  have key := addsOrientedCurl_besideEight D
    ⟨o.out, o.out_edge, o.out_opp, Function.update o.loopDir i (!o.loopDir i)⟩ hm
    (fun j => o.loopDir (Fin.cast hm.symm ((Fin.cast hm i).succAbove j))) (!ccw)
  rw [Bool.not_not] at key
  exact key

end PD

end Diagram
