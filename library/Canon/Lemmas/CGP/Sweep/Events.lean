/-
The elementary events of the picture of a sweep.
-/
import Canon.Lemmas.CGP.Sweep.Basic
import Canon.Lemmas.RibbonDiagram.Sweep.Events
import Canon.Lemmas.RibbonDiagram.LinkCode

/-!
# The events of a sweep

The events of a sweep, with their positions in the rows, are the elementary events of the
picture of its diagram (`RibbonDiagramB.events`), so that two closed diagrams without coupons
with the same events draw the same link diagram.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Events

variable {C : Type u}

/-- The event of the picture drawn by an event of a sweep, when `p` strands of the row lie on
the left of its row. -/
def SweepStep.event : {r r' : List (C × Bool)} → SweepStep C r r' → ℕ → SweepEvent C
  | _, _, SweepStep.cup V _, p => SweepEvent.cup p V
  | _, _, SweepStep.cap _ _, p => SweepEvent.cap p
  | _, _, SweepStep.cross o _ _ _, p => SweepEvent.cross p o
  | _, _, SweepStep.curl o _ _, p => SweepEvent.curl p o
  | _, _, SweepStep.shift _ s, p => s.event (p + 1)

/-- The events of the picture drawn by a sweep. -/
def Sweep.events : {r r' : List (C × Bool)} → Sweep C r r' → List (SweepEvent C)
  | _, _, Sweep.nil _ => []
  | _, _, Sweep.cons s S => s.event 0 :: S.events

/-- The events of a composite sweep are the events of the first sweep, then those of the second. -/
theorem Sweep.events_append : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r''), (S.append S').events = S.events ++ S'.events
  | _, _, _, Sweep.nil _, _ => rfl
  | _, _, _, Sweep.cons s S, S' => by
    rw [Sweep.append, Sweep.events, Sweep.events, Sweep.events_append S S', List.cons_append]

end Events

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open LinkPicture

/-- The diagram of an event of a sweep has no coupon. -/
theorem SweepStep.noCoupon_diagram : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r'),
    NoCoupon s.diagram
  | _, _, SweepStep.cup _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | _, _, SweepStep.cap _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | _, _, SweepStep.cross false _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | _, _, SweepStep.cross true _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | _, _, SweepStep.curl false _ _ => ⟨trivial, trivial⟩
  | _, _, SweepStep.curl true _ _ => ⟨trivial, trivial⟩
  | _, _, SweepStep.shift _ s => ⟨trivial, SweepStep.noCoupon_diagram s⟩

/-- The diagram of a sweep has no coupon. -/
theorem Sweep.noCoupon_diagram : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
    NoCoupon S.diagram
  | _, _, Sweep.nil _ => trivial
  | _, _, Sweep.cons s S => ⟨SweepStep.noCoupon_diagram s, Sweep.noCoupon_diagram S⟩

/-- The events of the diagram of an event of a sweep. -/
theorem SweepStep.events_diagram : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r') (p : ℕ),
    RibbonDiagramB.events s.diagram p = [s.event p]
  | _, _, SweepStep.cup _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event]
  | _, _, SweepStep.cap _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event]
  | _, _, SweepStep.cross false _ _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event, SweepEvent.crossRows,
      SweepEvent.crossOne, width]
  | _, _, SweepStep.cross true _ _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event, SweepEvent.crossRows,
      SweepEvent.crossOne, width]
  | _, _, SweepStep.curl false _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event, SweepEvent.fullTwist,
      SweepEvent.crossRows, SweepEvent.crossOne, width]
  | _, _, SweepStep.curl true _ _, p => by
    simp [SweepStep.diagram, events, SweepStep.event, SweepEvent.fullTwist,
      SweepEvent.crossRows, SweepEvent.crossOne, width]
  | _, _, SweepStep.shift _ s, p => by
    have h := SweepStep.events_diagram s (p + 1)
    simpa [SweepStep.diagram, RibbonDiagramB.events, SweepStep.event, width] using h

/-- The events of the diagram of a sweep are the events of the sweep. -/
theorem Sweep.events_diagram : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
    RibbonDiagramB.events S.diagram 0 = S.events
  | _, _, Sweep.nil _ => rfl
  | _, _, Sweep.cons s S => by
    have h1 := SweepStep.events_diagram s 0
    have h2 := Sweep.events_diagram S
    simp only [Sweep.diagram, RibbonDiagramB.events, Sweep.events, h1, h2,
      List.singleton_append]

/-- Closed diagrams without coupons with the same events draw the same link diagram. -/
theorem linkCode_eq_of_events_eq
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : NoCoupon L) (hL' : NoCoupon L') (h : events L 0 = events L' 0) :
    L.linkCode = L'.linkCode := by
  have e := (drawAll_events L hL [] rfl [] [] (0, [], fun x => x, [], true)).1
  have e' := (drawAll_events L' hL' [] rfl [] [] (0, [], fun x => x, [], true)).1
  simp only [List.length_nil, List.append_nil, List.nil_append] at e e'
  rw [h, e'] at e
  unfold linkCode
  exact LinkPicture.toCode_congr (congrArg Prod.snd e).symm _ _

end RibbonDiagramB
