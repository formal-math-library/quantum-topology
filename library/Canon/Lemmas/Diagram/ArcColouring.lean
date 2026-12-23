import Canon.Diagram.FoxColouring

/-!
# Fox colourings as colourings of the arcs of a diagram

An arc of a link diagram runs from one undercrossing to the next: it is a class of darts under the
edges and under the passages over a crossing, or a component without crossings.  The Fox colourings
of a diagram are the colourings of its arcs for which, at every crossing, the colours of the two
arcs that end there add up to twice the colour of the arc that passes over.

## Main results

* `Diagram.PD.exists_foxColouring_equiv_arc`: the correspondence.
-/

namespace Diagram.PD

variable (D : PD)

/-- The arcs of a diagram that meet a crossing: the classes of darts, where the two darts of an edge
and the two darts of an overcrossing strand belong to one arc. -/
def Arc : Type :=
  Quot fun d d' : D.Dart ↦ d' = D.edge d ∨ D.isOver d = true ∧ d' = D.opp d

/-- The arc through a dart. -/
def arc (d : D.Dart) : D.Arc :=
  Quot.mk _ d

/-- **Fox colourings are colourings of the arcs.** Giving each dart the colour of its arc makes the
colourings of the arcs and of the components without crossings that satisfy the rule at every
crossing correspond to the Fox colourings of the diagram. -/
theorem exists_foxColouring_equiv_arc (p : ℕ) :
    ∃ e : {f : D.Arc ⊕ Fin D.loops → ZMod p // ∀ d, D.isOver d = false →
        f (.inl (D.arc d)) + f (.inl (D.arc (D.opp d))) = 2 * f (.inl (D.arc (D.rot d)))} ≃
        D.FoxColouring p,
      ∀ f, (∀ d, (e f).dart d = f.1 (.inl (D.arc d))) ∧ ∀ i, (e f).loop i = f.1 (.inr i) := by
  have hedge (d : D.Dart) : D.arc (D.edge d) = D.arc d := (Quot.sound (.inl rfl)).symm
  have hopp (d : D.Dart) (h : D.isOver d = true) : D.arc (D.opp d) = D.arc d :=
    (Quot.sound (.inr ⟨h, rfl⟩)).symm
  exact ⟨{
    toFun f :=
      { dart d := f.1 (.inl (D.arc d))
        loop i := f.1 (.inr i)
        dart_edge d := by rw [hedge]
        dart_opp d h := by rw [hopp d h]
        dart_add := f.2 }
    invFun c :=
      ⟨Sum.elim (Quot.lift c.dart (by
        rintro d _ (rfl | ⟨h, rfl⟩)
        exacts [(c.dart_edge d).symm, (c.dart_opp d h).symm])) c.loop, c.dart_add⟩
    left_inv f := Subtype.ext (funext fun x ↦ by
      obtain a | i := x
      · induction a using Quot.ind with | mk d => rfl
      · rfl)
    right_inv _ := rfl }, fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end Diagram.PD
