/-
Tests for the disoriented smoothings of an oriented diagram.
-/
import Canon.ClarkMorrisonWalker.StateSmoothing
import Canon.Lemmas.Diagram.ExampleCodes
import Mathlib.Tactic

/-!
# Tests for the disoriented smoothings of an oriented diagram

The oriented state has no marks and its circles are all the circles of the state; the opposite
state has two marks at every crossing and, on the examples, no circle without marks.  On the curl,
the two orientations of the Hopf link and the two trefoils the resolved crossings, the darts at
the sides of the marks, the intervals, the shifts and the heights are computed.
-/

namespace Diagram.StateSmoothingTest

open Diagram.Example

instance isPlanarPairing_kink : Fact (IsPlanarPairing kinkEdge) := ⟨by decide⟩

instance isPlanarPairing_hopf : Fact (IsPlanarPairing hopfEdge) := ⟨by decide⟩

instance isPlanarPairing_trefoil : Fact (IsPlanarPairing trefoilEdge) := ⟨by decide⟩

/-- The diagram of the unknot with one crossing, the strand through the darts `1`, `3` over. -/
abbrev curl : PD :=
  ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the curl whose strand leaves the crossing at the darts `1` and `2`. -/
abbrev curlOut : curl.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the Hopf link. -/
abbrev hopf : PD :=
  ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the Hopf link whose strands leave the crossings at the darts `0`, `1`. -/
abbrev hopfOut : hopf.Orientation :=
  ⟨fun d => d.2 == 0 || d.2 == 1, by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the Hopf link with one component reversed. -/
abbrev hopfOut' : hopf.Orientation :=
  ⟨fun d : Fin 2 × ZMod 4 => if d.1 = 0 then d.2 == 0 || d.2 == 3 else d.2 == 1 || d.2 == 2,
    by decide, by decide, fun i => i.elim0⟩

/-- The right-handed trefoil. -/
abbrev trefoil : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd fun _ => false,
    PD.overOfOdd_rot _, 0⟩

/-- The orientation of the trefoil whose strands leave every crossing at the darts `2`, `3`. -/
abbrev trefoilOut : trefoil.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- A positive crossing is disoriented by the `B`-smoothing, a negative one by the `A`-smoothing. -/
theorem isDisorientedAt_iff (D : PD) (o : D.Orientation) (s : D.State) (c : D.Crossing) :
    D.IsDisorientedAt o s c ↔ s c = decide (D.sign o c = 1) := by
  have key : ∀ a v x : Bool,
      (x ≠ (a == v)) ↔ x = decide ((if (a != v) = true then (1 : ℤ) else -1) = 1) := by
    decide
  rw [PD.IsDisorientedAt, D.orientedState_apply]
  exact key _ _ _

/-- The oriented state has no marks. -/
theorem isEmpty_source_orientedState (D : PD) (o : D.Orientation) :
    IsEmpty (D.disorientedSmoothing o (D.orientedState o)).Source :=
  ⟨fun c => c.2 rfl⟩

/-- All circles of the oriented state are circles without marks. -/
theorem natCard_circle_orientedState (D : PD) (o : D.Orientation) :
    Nat.card (D.disorientedSmoothing o (D.orientedState o)).Circle =
      Nat.card (D.Circle (D.orientedState o)) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h => absurd rfl h)

/-- The state against the orientation has a source at every crossing. -/
theorem natCard_source_not_orientedState (D : PD) (o : D.Orientation) :
    Nat.card (D.disorientedSmoothing o fun c => !D.orientedState o c).Source =
      D.numCrossings := by
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun c => ?_)).trans (Nat.card_fin _)
  exact fun h => by cases hc : D.orientedState o c <;> simp [hc] at h

/-- The curl with this orientation is positive and its marks lie on one circle: the interval from
either side of the source ends on the same side of the sink. -/
theorem curl_stateInterval :
    ∀ b, ∀ h : curl.IsDisorientedAt curlOut (fun _ => true) (0 : Fin 1),
      ((curl.stateInterval curlOut (fun _ => true) (⟨(0 : Fin 1), h⟩, b)).2) = b := by
  decide +kernel

/-- At the curl the fringed side of the source is at the outgoing dart `1`, which is to the right
of the two, counted counterclockwise, and that of the sink at the incoming dart `0`. -/
theorem curl_markDart :
    ∀ h : curl.IsDisorientedAt curlOut (fun _ => true) (0 : Fin 1),
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, false), true)).1 = (0, 1) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, false), false)).1 = (0, 2) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, true), true)).1 = (0, 0) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, true), false)).1 = (0, 3) := by
  decide +kernel

/-- In the state of the Hopf link against the orientation each interval leads from the source of
a crossing to the sink of the other one, fringed side to fringed side. -/
theorem hopf_stateInterval :
    ∀ (c : Fin 2) (b : Bool) (h : hopf.IsDisorientedAt hopfOut (fun _ => false) c),
      ((hopf.stateInterval hopfOut (fun _ => false) (⟨c, h⟩, b)).1.1,
        (hopf.stateInterval hopfOut (fun _ => false) (⟨c, h⟩, b)).2) = (c + 1, b) := by
  decide +kernel

/-- With one component reversed the same holds in the state of `B`-smoothings. -/
theorem hopf_stateInterval_reversed :
    ∀ (c : Fin 2) (b : Bool) (h : hopf.IsDisorientedAt hopfOut' (fun _ => true) c),
      ((hopf.stateInterval hopfOut' (fun _ => true) (⟨c, h⟩, b)).1.1,
        (hopf.stateInterval hopfOut' (fun _ => true) (⟨c, h⟩, b)).2) = (c + 1, b) := by
  decide +kernel

/-- In the state of the right-handed trefoil against the orientation the interval from a source
leads to the sink of the crossing before it. -/
theorem trefoil_stateInterval :
    ∀ (c : Fin 3) (b : Bool) (h : trefoil.IsDisorientedAt trefoilOut (fun _ => true) c),
      ((trefoil.stateInterval trefoilOut (fun _ => true) (⟨c, h⟩, b)).1.1,
        (trefoil.stateInterval trefoilOut (fun _ => true) (⟨c, h⟩, b)).2) = (c - 1, b) := by
  decide +kernel

/-- When only one crossing of the Hopf link is disoriented, both intervals join its own marks. -/
theorem hopf_stateInterval_single :
    ∀ (b : Bool) (h : hopf.IsDisorientedAt hopfOut (fun c => c != 0) (0 : Fin 2)),
      (hopf.stateInterval hopfOut (fun c => c != 0) (⟨(0 : Fin 2), h⟩, b)).1.1 = 0 := by
  decide +kernel

/-- The circle of that state is marked: no circle without marks is left. -/
theorem hopf_isEmpty_circle_single :
    IsEmpty (hopf.UnmarkedCircle hopfOut fun c => c != 0) := by
  rw [← Fintype.card_eq_zero_iff]
  decide +kernel

/-- The shifts and heights of the positive trefoil and the negative Hopf link at the all `A` and
all `B` states: `q³, q⁶` in heights `0, 3` and `q⁻⁴, q⁻²` in heights `-2, 0`. -/
theorem shifts_and_heights :
    (trefoil.stateShift trefoilOut (fun _ => false) = 3 ∧
      trefoil.stateHeight trefoilOut (fun _ => false) = 0) ∧
    (trefoil.stateShift trefoilOut (fun _ => true) = 6 ∧
      trefoil.stateHeight trefoilOut (fun _ => true) = 3) ∧
    (hopf.stateShift hopfOut (fun _ => false) = -4 ∧
      hopf.stateHeight hopfOut (fun _ => false) = -2) ∧
    (hopf.stateShift hopfOut (fun _ => true) = -2 ∧
      hopf.stateHeight hopfOut (fun _ => true) = 0) := by
  decide +kernel

/-- Disoriented at a mark: the dart at either side of a sink arrives, at either side of a source
leaves, so the direction changes there; and the fringe points to the side whose next dart
counterclockwise leaves, the right seen along the bisector of the two outgoing darts. -/
theorem out_markDart (D : PD) (o : D.Orientation) (s : D.State) (m : D.StateMark o s × Bool) :
    o.out (D.markDart o s m).1 = !m.1.2 ∧ o.out (D.rot (D.markDart o s m).1) = m.2 := by
  have h := D.markSide_markDart o s m
  constructor
  · have h' : (!o.out (D.markDart o s m).1) = m.1.2 := congrArg (fun x => x.1.2) h
    rw [← h', Bool.not_not]
  · exact congrArg Prod.snd h

/-- An interval runs from a source to a sink along one circle of the smoothed diagram. -/
theorem dartCircle_stateInterval (D : PD) (o : D.Orientation) (s : D.State)
    (x : {c : D.Crossing // D.IsDisorientedAt o s c} × Bool) :
    D.dartCircle s (D.markDart o s ((x.1, false), x.2)).1 =
      D.dartCircle s (D.markDart o s (((D.stateInterval o s x).1, true),
        (D.stateInterval o s x).2)).1 := by
  have hsink := D.isSink_farSide o s ((x.1, false), x.2)
  have e : (((D.stateInterval o s x).1, true), (D.stateInterval o s x).2) =
      D.farSide o s ((x.1, false), x.2) :=
    Prod.ext (Prod.ext rfl hsink.symm) rfl
  rw [e, PD.farSide, D.markDart_markSide]
  have key : ∀ u v : D.Dart, Relation.EqvGen (fun u v => D.edge u = v ∨ D.markStop o s u = v) u v →
      D.dartCircle s u = D.dartCircle s v := by
    intro u v h
    induction h with
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
    | rel u v h =>
      rcases h with rfl | rfl
      · exact (D.dartCircle_edge s u).symm
      · rw [PD.markStop]
        split
        · rfl
        · exact (D.dartCircle_smooth s u).symm
  exact key _ _ (PathEnd.eqvGen_otherEnd _ _ _ _)

/-- An interval has no mark inside: the only sides of marks that the edges and the oriented
resolutions join to a side of a mark are itself and the other end of its interval. -/
theorem eq_or_eq_intervalEnd (D : PD) (o : D.Orientation) (s : D.State)
    (d d' : {d : D.Dart // D.IsDisorientedAt o s d.1})
    (h : Relation.EqvGen (fun u v => D.edge u = v ∨ D.markStop o s u = v) d.1 d'.1) :
    d' = d ∨ d' = D.intervalEnd o s d :=
  PathEnd.eq_or_eq_otherEnd D.edge_edge (D.markStop_involutive o s) _
    (D.isDisorientedAt_markStop o s) h

/-- In the smoothing of the trefoil against the orientation the interval leaving the source of a
crossing ends at the sink of the crossing before it, not of the one after it. -/
theorem trefoil_smoothing_interval (c : Fin 3) (b : Bool)
    (h : trefoil.IsDisorientedAt trefoilOut (fun _ => true) c) :
    (((trefoil.disorientedSmoothing trefoilOut fun _ => true).interval (⟨c, h⟩, b)).1.1,
      ((trefoil.disorientedSmoothing trefoilOut fun _ => true).interval (⟨c, h⟩, b)).2) =
      (c - 1, b) :=
  trefoil_stateInterval c b h

/-- The smoothing of the curl against its orientation has the crossing as a source, and the
fringed sides of its two marks are at the darts `1` and `0`. -/
theorem curl_smoothing_marks :
    (∃ c : (curl.disorientedSmoothing curlOut fun _ => true).Source, c.1 = (0 : Fin 1)) ∧
    ∀ h : curl.IsDisorientedAt curlOut (fun _ => true) (0 : Fin 1),
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, false), true)).1 = (0, 1) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, false), false)).1 = (0, 2) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, true), true)).1 = (0, 0) ∧
      (curl.markDart curlOut (fun _ => true) ((⟨(0 : Fin 1), h⟩, true), false)).1 = (0, 3) :=
  ⟨⟨⟨(0 : Fin 1), by decide +kernel⟩, rfl⟩, curl_markDart⟩

/-- The circle of the single disoriented crossing of the Hopf link is no circle without marks of
the smoothing. -/
theorem natCard_hopf_smoothing_circle :
    Nat.card (hopf.disorientedSmoothing hopfOut fun c => c != 0).Circle = 0 := by
  have : IsEmpty (hopf.disorientedSmoothing hopfOut fun c => c != 0).Circle :=
    hopf_isEmpty_circle_single
  exact Nat.card_of_isEmpty

/-- Each mark of a crossing lies on one arc of its smoothing there: the two sides of a mark are
the two ends of that arc, both outgoing at the source and both incoming at the sink. -/
theorem smooth_markDart (D : PD) (o : D.Orientation) (s : D.State) (m : D.StateMark o s) :
    D.smooth s (D.markDart o s (m, true)).1 = (D.markDart o s (m, false)).1 ∧
      (D.markDart o s (m, true)).1.1 = m.1.1 := by
  obtain ⟨d, rfl⟩ : ∃ d, (D.markSide o s d).1 = m :=
    ⟨D.markDart o s (m, true), congrArg Prod.fst (D.markSide_markDart o s (m, true))⟩
  obtain ⟨⟨⟨c, i⟩, hc⟩, hm⟩ :
      ∃ e, D.markSide o s e = ((D.markSide o s d).1, true) :=
    ⟨_, D.markSide_markDart o s ((D.markSide o s d).1, true)⟩
  rw [← hm, D.markDart_markSide]
  refine ⟨?_, congrArg (fun x => x.1.1.1) hm⟩
  have hs : s c = !((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) := by
    rw [← D.orientedState_apply o c]
    exact Bool.eq_not.2 hc
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ j : ZMod 4,
      f (j + 1) = true →
      let k := if (decide (j = 1 ∨ j = 3) == v) = !((f 0 == f 1) == v) then j + 1 else j - 1
      f k = f j ∧ f (k + 1) = false := by
    decide
  have hsmooth : D.smooth s (c, i) = (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) =
      !((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) then i + 1 else i - 1) := by
    unfold PD.smooth
    rw [D.isOver_eq c i, hs]
    split <;> rfl
  have hb : o.out (c, i + 1) = true := congrArg Prod.snd hm
  obtain ⟨hk, hk'⟩ := key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i hb
  have hd' : D.IsDisorientedAt o s (D.smooth s (c, i)).1 := by rw [PD.smooth_fst]; exact hc
  have e : D.markSide o s ⟨D.smooth s (c, i), hd'⟩ = ((D.markSide o s d).1, false) := by
    refine Prod.ext ?_ ?_
    · show _ = (D.markSide o s d).1
      rw [← congrArg Prod.fst hm]
      refine Prod.ext (Subtype.ext (D.smooth_fst s (c, i))) ?_
      show (!o.out (D.smooth s (c, i))) = !o.out (c, i)
      rw [hsmooth]
      exact congrArg (!·) hk
    · show o.out (D.rot (D.smooth s (c, i))) = false
      rw [hsmooth]
      exact hk'
  rw [← e, D.markDart_markSide]

end Diagram.StateSmoothingTest
