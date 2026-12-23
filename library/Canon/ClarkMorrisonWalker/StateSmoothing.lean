/-
The marks, intervals and shifts of the disoriented smoothings of an oriented diagram.
-/
import Canon.ClarkMorrisonWalker.Smoothing
import Canon.Diagram.Circle
import Canon.Diagram.Resolve
import Canon.Lemmas.Perm.OtherEnd
import Mathlib.Data.Fintype.Inv

/-!
# The disoriented smoothings of an oriented diagram

A state of an oriented diagram smooths each crossing either by its oriented resolution, whose arcs
respect the directions of the strands, or by its disoriented resolution, on each of whose two arcs
the direction changes at a mark: a sink on the arc of the two incoming darts and a source on the
arc of the two outgoing ones.  Both marks point to the right, seen along the overall direction of
the crossing.  The state thus gives a closed one-manifold cut by marks into intervals, and circles
without marks.

## Main definitions

* `Diagram.PD.IsDisorientedAt`: the state resolves a crossing in the disoriented way.
* `Diagram.PD.StateMark`, `Diagram.PD.markDart`: the marks, and the dart at a side of a mark.
* `Diagram.PD.stateInterval`: the intervals from sources to sinks.
* `Diagram.PD.UnmarkedCircle`: the circles without marks.
* `Diagram.PD.disorientedSmoothing`: the disoriented smoothing of a state.
* `Diagram.PD.stateShift`, `Diagram.PD.stateHeight`: the gradings of the summand of a state.
-/

namespace Diagram.PD

variable (D : PD) (o : D.Orientation) (s : D.State)

/-- The state resolves the crossing in the disoriented way, against the directions of the
strands: by the `B`-smoothing at a positive crossing and by the `A`-smoothing at a negative
one. -/
def IsDisorientedAt (c : D.Crossing) : Prop := s c ≠ D.orientedState o c

instance : DecidablePred (D.IsDisorientedAt o s) := fun _ => inferInstanceAs (Decidable (_ ≠ _))

/-- The marks of a state: on each crossing with the disoriented resolution a sink, `true`, and a
source, `false`. -/
abbrev StateMark : Type := {c : D.Crossing // D.IsDisorientedAt o s c} × Bool

/-- The mark at a dart of a crossing with the disoriented resolution, and the side of it on which
the dart lies: the dart is on the sink when the strand arrives there, and on the side to which
the mark points when the next dart counterclockwise is outgoing. -/
def markSide (d : {d : D.Dart // D.IsDisorientedAt o s d.1}) : D.StateMark o s × Bool :=
  ((⟨d.1.1, d.2⟩, !o.out d.1), o.out (D.rot d.1))

/-- The darts at one crossing are told apart by their own direction and that of the next one. -/
theorem dirs_bijective (c : D.Crossing) :
    Function.Bijective fun i : ZMod 4 => (o.out (c, i), o.out (c, i + 1)) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) →
      Function.Bijective fun i : ZMod 4 => (f i, f (i + 1)) := by
    decide
  exact key (fun i => o.out (c, i)) fun i => o.out_opp (c, i)

theorem markSide_bijective : Function.Bijective (D.markSide o s) := by
  constructor
  · rintro ⟨⟨c, i⟩, hc⟩ ⟨⟨c', i'⟩, hc'⟩ h
    simp only [markSide, Prod.mk.injEq, Subtype.mk.injEq, rot] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    obtain rfl := (D.dirs_bijective o c).1 (Prod.ext (Bool.not_inj h1) h2)
    rfl
  · rintro ⟨⟨⟨c, hc⟩, t⟩, b⟩
    obtain ⟨i, hi⟩ := (D.dirs_bijective o c).2 (!t, b)
    simp only [Prod.mk.injEq] at hi
    exact ⟨⟨(c, i), hc⟩, by simp [markSide, rot, hi.1, hi.2]⟩

/-- The dart at a side of a mark. -/
def markDart (m : D.StateMark o s × Bool) : {d : D.Dart // D.IsDisorientedAt o s d.1} :=
  Fintype.bijInv (D.markSide_bijective o s) m

theorem markSide_markDart (m : D.StateMark o s × Bool) :
    D.markSide o s (D.markDart o s m) = m :=
  Fintype.rightInverse_bijInv (D.markSide_bijective o s) m

theorem markDart_markSide (d : {d : D.Dart // D.IsDisorientedAt o s d.1}) :
    D.markDart o s (D.markSide o s d) = d :=
  Fintype.leftInverse_bijInv (D.markSide_bijective o s) d

/-- Follows the arcs of the oriented resolutions and stops at the disoriented ones. -/
def markStop (d : D.Dart) : D.Dart := if D.IsDisorientedAt o s d.1 then d else D.smooth s d

theorem markStop_involutive : Function.Involutive (D.markStop o s) := by
  intro d
  by_cases h : D.IsDisorientedAt o s d.1
  · simp [markStop, h]
  · simp [markStop, h, smooth_fst, D.smooth_involutive s d]

/-- An arc of an oriented resolution runs from an incoming dart to an outgoing one. -/
theorem out_markStop {d : D.Dart} (h : ¬ D.IsDisorientedAt o s d.1) :
    o.out (D.markStop o s d) = !o.out d := by
  obtain ⟨c, i⟩ := d
  have hs : s c = ((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) := by
    rw [← D.orientedState_apply o c]
    exact not_not.1 h
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ j : ZMod 4,
      f (if (decide (j = 1 ∨ j = 3) == v) = ((f 0 == f 1) == v) then j + 1 else j - 1) = !f j := by
    decide
  have hd : D.markStop o s (c, i) = (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) =
      ((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) then i + 1 else i - 1) := by
    rw [markStop, if_neg h]
    unfold smooth
    rw [D.isOver_eq c i, hs]
    split <;> rfl
  rw [hd]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i

theorem isDisorientedAt_markStop (d : D.Dart) :
    D.IsDisorientedAt o s (D.markStop o s d).1 ↔ D.IsDisorientedAt o s d.1 := by
  by_cases h : D.IsDisorientedAt o s d.1 <;> simp [markStop, h, smooth_fst]

/-- The dart at the other end of the interval that leaves a dart of a disoriented resolution. -/
def intervalEnd (d : {d : D.Dart // D.IsDisorientedAt o s d.1}) :
    {d : D.Dart // D.IsDisorientedAt o s d.1} :=
  PathEnd.otherEnd (e := D.edge) (σ := D.markStop o s) D.edge_edge (D.markStop_involutive o s)
    (fun _ h => if_pos h) d

theorem intervalEnd_intervalEnd (d : {d : D.Dart // D.IsDisorientedAt o s d.1}) :
    D.intervalEnd o s (D.intervalEnd o s d) = d :=
  PathEnd.otherEnd_otherEnd _ _ _ (D.isDisorientedAt_markStop o s) d

/-- The side of a mark at the other end of the interval that leaves a side of a mark. -/
def farSide (m : D.StateMark o s × Bool) : D.StateMark o s × Bool :=
  D.markSide o s (D.intervalEnd o s (D.markDart o s m))

theorem farSide_farSide (m : D.StateMark o s × Bool) :
    D.farSide o s (D.farSide o s m) = m := by
  simp only [farSide, markDart_markSide, intervalEnd_intervalEnd, markSide_markDart]

/-- Every interval runs from a source to a sink. -/
theorem isSink_farSide (m : D.StateMark o s × Bool) : (D.farSide o s m).1.2 = !m.1.2 := by
  have h : o.out (D.intervalEnd o s (D.markDart o s m)).1 = !o.out (D.markDart o s m).1 :=
    PathEnd.colour_otherEnd _ _ _ o.out o.out_edge (fun _ h => D.out_markStop o s h) _
  conv_rhs => rw [← D.markSide_markDart o s m]
  show (!o.out (D.intervalEnd o s (D.markDart o s m)).1) = !!o.out (D.markDart o s m).1
  rw [h]

/-- The intervals between the marks of a state: from the side of a source, on the arc of two
outgoing darts, at which an interval starts to the side of a sink at which it ends.  The sources
and the sinks are named by their crossings, and a side by whether the fringe points to it. -/
def stateInterval :
    {c : D.Crossing // D.IsDisorientedAt o s c} × Bool ≃
      {c : D.Crossing // D.IsDisorientedAt o s c} × Bool where
  toFun x := ((D.farSide o s ((x.1, false), x.2)).1.1, (D.farSide o s ((x.1, false), x.2)).2)
  invFun x := ((D.farSide o s ((x.1, true), x.2)).1.1, (D.farSide o s ((x.1, true), x.2)).2)
  left_inv x := by
    have h : (D.farSide o s ((x.1, false), x.2)).1.2 = true := D.isSink_farSide o s _
    have e : (((D.farSide o s ((x.1, false), x.2)).1.1, true),
        (D.farSide o s ((x.1, false), x.2)).2) = D.farSide o s ((x.1, false), x.2) :=
      Prod.ext (Prod.ext rfl h.symm) rfl
    simp only [e, farSide_farSide]
  right_inv x := by
    have h : (D.farSide o s ((x.1, true), x.2)).1.2 = false := D.isSink_farSide o s _
    have e : (((D.farSide o s ((x.1, true), x.2)).1.1, false),
        (D.farSide o s ((x.1, true), x.2)).2) = D.farSide o s ((x.1, true), x.2) :=
      Prod.ext (Prod.ext rfl h.symm) rfl
    simp only [e, farSide_farSide]

/-- A circle of a state that passes no crossing with the disoriented resolution. -/
abbrev UnmarkedCircle : Type :=
  {C : D.Circle s // ∀ d : D.Dart, D.IsDisorientedAt o s d.1 → D.dartCircle s d ≠ C}

/-- The quantum shift of the summand of a state: `1` and `2` for the two smoothings of a positive
crossing, `-2` and `-1` for those of a negative one, in the order of `A` and `B`.

See more: clark-morrison-walker-functoriality p.18 -/
def stateShift : ℤ := ∑ c, ((if D.sign o c = 1 then 1 else -2) + if s c then 1 else 0)

/-- The homological height of the summand of a state: its `B`-smoothings less the negative
crossings, so that the oriented state is at height `0` and a positive crossing lives in heights
`0` and `1`, a negative one in `-1` and `0`. -/
def stateHeight : ℤ :=
  ∑ c, ((if s c then 1 else 0) - if D.sign o c = 1 then 0 else 1)

/-- The **disoriented smoothing** of an oriented diagram at a state: at each crossing that the
state resolves in the disoriented way a sink on the arc of the two incoming darts and a source on
the arc of the two outgoing ones, both with the fringe to the right seen along the overall
direction of the crossing, the intervals between them, and the set of circles of the state
without marks.

See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.8
Convention: right of the overall direction of a crossing is the clockwise side of the bisector of its two outgoing darts, the diagram being seen from above. -/
def disorientedSmoothing : ClarkMorrisonWalker.DisorientedSmoothing where
  Circle := D.UnmarkedCircle o s
  Source := {c : D.Crossing // D.IsDisorientedAt o s c}
  Sink := {c : D.Crossing // D.IsDisorientedAt o s c}
  interval := D.stateInterval o s

end Diagram.PD
