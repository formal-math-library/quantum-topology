/-
The crossings of the link diagram drawn by a closed sweep.
-/
import Canon.Lemmas.CGP.Sweep.Events

/-!
# The crossings of the link diagram drawn by a sweep

The crossings of the link diagram drawn by a closed sweep are, in their order, the crossings and
the curls of the sweep: a crossing of the strands `a` and `b` is drawn by the strand `a` from the
bottom left and the strand `b` from the bottom right, and a curl on a strand `a` by `a` from both
sides.  So the over bit, the directions and the colours at the four darts of every crossing of
the link diagram are read off the events of the sweep.

## Main definitions

* `RibbonDiagramB.SweepStep.crossingData`, `RibbonDiagramB.Sweep.crossingData`: the two typed
  strands and the over bit of the crossings drawn by an event and by a sweep.

## Main results

* `RibbonDiagramB.exists_crossings_of_linkCode`: the link diagram drawn by a closed diagram, read
  off the crossing records of its picture.
* `RibbonDiagramB.Sweep.map_crossings_drawAll`: the crossing records of the picture of a sweep.
* `RibbonDiagramB.Sweep.exists_crossings`: the crossings of the link diagram drawn by a closed
  sweep.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Data

variable {C : Type u}

/-- The crossing drawn by an event of a sweep, if it draws one: the signed colour of the strand
that arrives from the bottom left, the signed colour of the strand that arrives from the bottom
right, and the over bit.  A curl is a crossing of a strand with itself. -/
def SweepStep.crossingData : {r r' : List (C × Bool)} → SweepStep C r r' →
    List ((C × Bool) × (C × Bool) × Bool)
  | _, _, SweepStep.cross o a b _ => [(a, b, o)]
  | _, _, SweepStep.curl o a _ => [(a, a, o)]
  | _, _, SweepStep.shift _ s => s.crossingData
  | _, _, _ => []

/-- The crossings drawn by a sweep, in the order of its events. -/
def Sweep.crossingData : {r r' : List (C × Bool)} → Sweep C r r' →
    List ((C × Bool) × (C × Bool) × Bool)
  | _, _, Sweep.nil _ => []
  | _, _, Sweep.cons s S => s.crossingData ++ S.crossingData

/-- The signed colours of the two strands of a crossing record, and its over bit. -/
def crossingType (k : LinkCrossing C) : (C × Bool) × (C × Bool) × Bool :=
  (k.1.2, k.2.1.2, k.2.2.2.2)

/-- An event of a sweep, performed on strands that carry the signed colours of its source row,
leaves strands that carry the signed colours of its target row, and adds to the picture the
crossing of the event, with the signed colours of its two strands and its over bit. -/
theorem SweepStep.draw_event : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r')
    (pre l : List (LinkStrand C)) (st : LinkState C), l.map Prod.snd = r →
    ∃ l' : List (LinkStrand C), ((s.event pre.length).draw (pre ++ l, st)).1 = pre ++ l' ∧
      l'.map Prod.snd = r' ∧
      ((s.event pre.length).draw (pre ++ l, st)).2.crossings.map crossingType =
        st.crossings.map crossingType ++ s.crossingData
  | _, _, SweepStep.cup V r, pre, l, st, hl => by
    refine ⟨(st.fresh, V, true) :: (st.fresh, V, false) :: l, ?_, ?_, ?_⟩
    · show ((SweepEvent.cup pre.length V).draw (pre ++ l, st)).1 = _
      rw [SweepEvent.draw_cup_append]
    · simp [hl]
    · show ((SweepEvent.cup pre.length V).draw (pre ++ l, st)).2.crossings.map crossingType = _
      rw [SweepEvent.draw_cup_append]
      simp [SweepStep.crossingData, LinkState.crossings]
  | _, _, SweepStep.cap V r, pre, l, st, hl => by
    match l, hl with
    | a :: b :: rest, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      refine ⟨rest, ?_, hl.2.2, ?_⟩
      · show ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, st)).1 = _
        rw [SweepEvent.draw_cap_append]
        split <;> rfl
      · show ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, st)).2.crossings.map
          crossingType = _
        rw [SweepEvent.draw_cap_append]
        split <;> simp [SweepStep.crossingData, LinkState.crossings]
    | [_], hl => exact absurd hl (by simp)
    | [], hl => exact absurd hl (by simp)
  | _, _, SweepStep.cross o a b r, pre, l, st, hl => by
    match l, hl with
    | a' :: b' :: rest, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      refine ⟨(LinkState.cross o a' b' st).1 :: (LinkState.cross o a' b' st).2.1 :: rest,
        ?_, ?_, ?_⟩
      · show ((SweepEvent.cross pre.length o).draw (pre ++ a' :: b' :: rest, st)).1 = _
        rw [SweepEvent.draw_cross_append]
      · simp [LinkState.cross, hl.1, hl.2.1, hl.2.2]
      · show ((SweepEvent.cross pre.length o).draw (pre ++ a' :: b' :: rest, st)).2.crossings.map
          crossingType = _
        rw [SweepEvent.draw_cross_append]
        simp [SweepStep.crossingData, LinkState.cross, LinkState.crossings, crossingType, hl.1,
          hl.2.1]
    | [_], hl => exact absurd hl (by simp)
    | [], hl => exact absurd hl (by simp)
  | _, _, SweepStep.curl o a r, pre, l, st, hl => by
    match l, hl with
    | a' :: rest, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      refine ⟨(LinkState.curl o a' st).1 :: rest, ?_, ?_, ?_⟩
      · show ((SweepEvent.curl pre.length o).draw (pre ++ a' :: rest, st)).1 = _
        rw [SweepEvent.draw_curl_append]
      · simp [LinkState.curl, hl.1, hl.2]
      · show ((SweepEvent.curl pre.length o).draw (pre ++ a' :: rest, st)).2.crossings.map
          crossingType = _
        rw [SweepEvent.draw_curl_append]
        simp [SweepStep.crossingData, LinkState.curl, LinkState.crossings, crossingType, hl.1]
    | [], hl => exact absurd hl (by simp)
  | _, _, SweepStep.shift x s, pre, l, st, hl => by
    match l, hl with
    | y :: l₀, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨l', h1, h2, h3⟩ := SweepStep.draw_event s (pre ++ [y]) l₀ st hl.2
      have hlen : (pre ++ [y]).length = pre.length + 1 := by simp
      have happ : pre ++ [y] ++ l₀ = pre ++ y :: l₀ := by simp
      rw [hlen, happ] at h1 h3
      refine ⟨y :: l', ?_, ?_, h3⟩
      · show ((s.event (pre.length + 1)).draw (pre ++ y :: l₀, st)).1 = _
        rw [h1]
        simp
      · simp [hl.1, h2]
    | [], hl => exact absurd hl (by simp)

/-- The events of a sweep, performed one after the other on strands that carry the signed
colours of its source row, leave strands that carry the signed colours of its target row, and
add to the picture the crossings of the sweep, in their order. -/
theorem Sweep.map_crossings_drawAll : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    (l : List (LinkStrand C)) (st : LinkState C), l.map Prod.snd = r →
    (SweepEvent.drawAll S.events (l, st)).1.map Prod.snd = r' ∧
      (SweepEvent.drawAll S.events (l, st)).2.crossings.map crossingType =
        st.crossings.map crossingType ++ S.crossingData
  | _, _, Sweep.nil _, l, st, hl => by
    simp [Sweep.events, Sweep.crossingData, hl]
  | _, _, Sweep.cons s S, l, st, hl => by
    obtain ⟨l', h1, h2, h3⟩ := SweepStep.draw_event s [] l st hl
    simp only [List.length_nil, List.nil_append] at h1 h3
    have hx : (s.event 0).draw (l, st) = (l', ((s.event 0).draw (l, st)).2) :=
      Prod.ext h1 rfl
    obtain ⟨h4, h5⟩ := Sweep.map_crossings_drawAll S l' ((s.event 0).draw (l, st)).2 h2
    rw [Sweep.events, SweepEvent.drawAll_cons, hx]
    refine ⟨h4, ?_⟩
    rw [h5, h3, Sweep.crossingData, List.append_assoc]

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open LinkPicture

/-- The link diagram drawn by a closed diagram, read off the crossing records of its picture:
the crossings of the link diagram are the records, in their order; the over bit of a crossing is
the over bit of its record, the strand through a dart leaves the crossing there according to
the directions of the two strands of the record, and the colour of the component through a
dart is the colour of the strand of the record through it. -/
theorem exists_crossings_of_linkCode
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {D : Diagram.PD}
    {o : D.Orientation} {c : D.Component → C} (h : L.linkCode = some ⟨D, o, c⟩) :
    ∃ k : D.Crossing → LinkCrossing C,
      List.ofFn k = (draw L [] (0, [], fun x => x, [], true)).2.crossings ∧
      ∀ e : D.Crossing, D.oddOver e = (k e).2.2.2.2 ∧
        (∀ i : ZMod 4, o.out (e, i) =
          quad (!(k e).1.2.2, !(k e).2.1.2.2, (k e).1.2.2, (k e).2.1.2.2) i) ∧
        ∀ i : ZMod 4, c (D.componentOf (e, i)) =
          quad ((k e).1.2.1, (k e).2.1.2.1, (k e).1.2.1, (k e).2.1.2.1) i := by
  have hL := h
  unfold linkCode LinkState.toCode at h
  split at h
  · rename_i hc
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
    refine ⟨fun e => (draw L [] (0, [], fun x => x, [], true)).2.crossings.get e,
      List.ofFn_get _, fun e => ⟨?_, fun i => rfl, fun i => ?_⟩⟩
    · simp [Diagram.PD.oddOver, LinkState.diagram, Diagram.PD.overOfOdd]
      rfl
    · exact linkCode_colour_componentOf L _ rfl hc.2.1 hc.2.2.1 _ _ _ hL (e, i)
  · exact absurd h (by simp)

/-- The crossing records of the picture of a closed sweep are the crossings of the sweep. -/
theorem Sweep.map_crossings_draw (S : Sweep C [] []) :
    (draw (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) S.diagram []
      (0, [], fun x => x, [], true)).2.crossings.map crossingType = S.crossingData := by
  have h1 := (drawAll_events S.diagram S.noCoupon_diagram [] rfl [] []
    (0, [], fun x => x, [], true)).1
  rw [List.length_nil, S.events_diagram] at h1
  have h2 := (S.map_crossings_drawAll [] (0, [], fun x => x, [], true) rfl).2
  simp only [List.nil_append, List.append_nil] at h1
  rw [h1] at h2
  exact h2

/-- **The crossings of the link diagram drawn by a closed sweep.**  The crossings of the link
diagram are the crossings of the sweep, in their order; at the crossing of the strands `a` and
`b` with the over bit `o`, the strand through the darts `1` and `3` passes over exactly when `o`
is true, a strand that is directed upwards leaves the crossing at the top (darts `2` and `3`)
and one that is directed downwards at the bottom (darts `0` and `1`), and the components
through the darts `0`, `1`, `2`, `3` have the colours of `a`, `b`, `a`, `b`. -/
theorem Sweep.exists_crossings (S : Sweep C [] []) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩) :
    ∃ q : D.Crossing → (C × Bool) × (C × Bool) × Bool,
      List.ofFn q = S.crossingData ∧
      ∀ e : D.Crossing, D.oddOver e = (q e).2.2 ∧
        (∀ i : ZMod 4, o.out (e, i) = quad (!(q e).1.2, !(q e).2.1.2, (q e).1.2, (q e).2.1.2) i) ∧
        ∀ i : ZMod 4, c (D.componentOf (e, i)) =
          quad ((q e).1.1, (q e).2.1.1, (q e).1.1, (q e).2.1.1) i := by
  obtain ⟨k, hk, hspec⟩ := exists_crossings_of_linkCode h
  refine ⟨fun e => crossingType (k e), ?_, hspec⟩
  rw [← S.map_crossings_draw, ← hk, List.map_ofFn]
  rfl

end RibbonDiagramB
