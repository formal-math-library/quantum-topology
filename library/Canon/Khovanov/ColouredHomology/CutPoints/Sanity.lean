/-
Tests for the places where the components of a link diagram are cut.
-/
import Canon.Khovanov.ColouredHomology.CutPoints
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Component

/-!
# Tests for cut points

Cut points exist on every diagram, lie on their components and leave their crossings along the
orientation.  All choices are counted for round circles, the kink and the Hopf link.
-/

namespace Diagram

namespace PD

namespace CutPointsSanity

open Example

/-- Every component with crossings can be cut. -/
theorem nonempty_cutPoints (P : PD) (o : P.Orientation) : Nonempty (P.CutPoints o) := by
  have h : ∀ q : Quotient P.componentSetoid,
      ∃ d, Quotient.mk P.componentSetoid d = q ∧ o.out d = true := by
    refine fun q => Quotient.inductionOn q fun d => ?_
    cases hd : o.out d
    · refine ⟨P.edge d, Sum.inl_injective (P.componentOf_edge d), ?_⟩
      rw [o.out_edge, hd]
      rfl
    · exact ⟨d, rfl, hd⟩
  choose f hf hf' using h
  exact ⟨⟨f, hf, hf'⟩⟩

/-- Different components are cut at different darts. -/
theorem dart_injective {P : PD} {o : P.Orientation} (cut : P.CutPoints o) :
    Function.Injective cut.dart :=
  Function.LeftInverse.injective cut.mk_dart

/-- The cut of a component is on that component. -/
theorem componentOf_dart {P : PD} {o : P.Orientation} (cut : P.CutPoints o) (d : P.Dart) :
    P.componentOf (cut.dart (Quotient.mk P.componentSetoid d)) = P.componentOf d :=
  congrArg Sum.inl (cut.mk_dart _)

/-- A cut arc leads, along the orientation, into the crossing at its other end. -/
theorem arrives_next (P : PD) (o : P.Orientation) (cut : P.CutPoints o)
    (q : Quotient P.componentSetoid) : o.out (P.edge (cut.dart q)) = false := by
  rw [o.out_edge, cut.out_dart]
  rfl

/-- The dart `i` of the crossing of the kink. -/
def kinkDart (i : ZMod 4) : kink.Dart := (⟨0, Nat.one_pos⟩, i)

/-- The kink has one component. -/
theorem mk_kink : ∀ d : kink.Dart,
    Quotient.mk kink.componentSetoid d = Quotient.mk kink.componentSetoid (kinkDart 1) := by
  have h : ∀ d : kink.Dart, kink.componentOf d = kink.componentOf (kinkDart 1) := by decide +kernel
  exact fun d => Sum.inl_injective (h d)

/-- The kink can be cut along each of its two outgoing darts and along no other. -/
theorem cutPoints_kink (d : kink.Dart) :
    (∃ (cut : kink.CutPoints Example.kinkOrientation) (q : Quotient kink.componentSetoid),
        cut.dart q = d) ↔ d = (kinkDart 1) ∨ d = (kinkDart 2) := by
  constructor
  · rintro ⟨cut, q, rfl⟩
    exact (show ∀ x : kink.Dart, Example.kinkOrientation.out x = true →
        x = (kinkDart 1) ∨ x = (kinkDart 2) by
      decide) _ (cut.out_dart q)
  · intro hd
    refine ⟨⟨fun _ => d,
      fun q => Quotient.inductionOn q fun x => (mk_kink d).trans (mk_kink x).symm,
      fun _ => ?_⟩, Quotient.mk _ d, rfl⟩
    rcases hd with rfl | rfl <;> decide

/-- Choices of cut points are choices, component by component, of an outgoing dart on it. -/
def cutPointsEquiv (P : PD) (o : P.Orientation) :
    P.CutPoints o ≃ ∀ q : Quotient P.componentSetoid,
      {d : P.Dart // Quotient.mk P.componentSetoid d = q ∧ o.out d = true} where
  toFun cut q := ⟨cut.dart q, cut.mk_dart q, cut.out_dart q⟩
  invFun f := ⟨fun q => (f q).1, fun q => (f q).2.1, fun q => (f q).2.2⟩

/-- **All the choices and no more**: the round circles have one, the kink two, and the Hopf link,
with two outgoing darts on each component, four. -/
theorem card_cutPoints :
    Nat.card ((unlink 2).CutPoints (unlinkOrientation 2 fun _ => true)) = 1 ∧
      Nat.card (kink.CutPoints Example.kinkOrientation) = 2 ∧
      Nat.card (hopf.CutPoints hopfOrientation) = 4 := by
  simp only [Nat.card_congr (cutPointsEquiv _ _), Nat.card_eq_fintype_card]
  decide +kernel

end CutPointsSanity

end PD

end Diagram
