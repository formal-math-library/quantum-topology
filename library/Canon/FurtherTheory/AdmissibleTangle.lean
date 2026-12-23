/-
Admissible Kirby tangles.
-/
import Canon.Kirby.TangleCategory

/-!
# Admissible Kirby tangles

The undotted part of a Kirby tangle consists of closed components and of arcs, and the tangle is
admissible when each arc joins the two ends of a pair of neighbours at the bottom or at the top.
Which ends an arc joins is read off from labels: those on the two rows of ends that come from one
label on each undotted component.

## Main definitions

* `FurtherTheory.KirbyArcs.arcLabels T x y`: the labels `x` and `y` on the ends extend to the
  undotted components of the diagram `T`.
* `FurtherTheory.KirbyArcs.IsAdmissible T`: the Kirby tangle `T` is admissible.
-/

open Kirby KirbyDiagram

namespace FurtherTheory.KirbyArcs

variable {α : Type*}

/-- The labels on the two rows of ends that extend to the undotted components. -/
def arcLabels : {a b : ℕ} → KirbyDiagram a b → List α → List α → Prop
  | _, _, KirbyDiagram.id a => fun x y => x = y ∧ x.length = a
  | _, _, comp f g => fun x y => ∃ z, arcLabels f x z ∧ arcLabels g z y
  | _, _, tensor f g => fun x y =>
      ∃ x₁ x₂ y₁ y₂, x = x₁ ++ x₂ ∧ y = y₁ ++ y₂ ∧ arcLabels f x₁ y₁ ∧ arcLabels g x₂ y₂
  | _, _, crossing a b => fun x y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ x = u ++ v ∧ y = v ++ u
  | _, _, crossingInv a b => fun x y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ x = v ++ u ∧ y = u ++ v
  | _, _, cup => fun x y => x = [] ∧ ∃ c, y = [c, c]
  | _, _, cap => fun x y => y = [] ∧ ∃ c, x = [c, c]
  | _, _, ring n => fun x y => x = y ∧ x.length = n

/-- Labels which are equal on the two ends of each of `s` pairs. -/
def Paired : ℕ → List α → Prop
  | 0, x => x = []
  | s + 1, x => ∃ x' c, x = x' ++ [c, c] ∧ Paired s x'

/-- A Kirby tangle is *admissible* when it has an even number `2 s` of bottom ends and an even
number `2 t` of top ends, and its undotted arcs join the first bottom end to the second, the third
to the fourth and so on, and likewise at the top; in particular none runs from the bottom to the
top.  In terms of labels: those on the ends that extend to the undotted components are those that
are constant on each pair.

See more: bbrp-algebraic-presentation-4 p.38 -/
def IsAdmissible {k l : ℕ} (T : KirbyDiagram k l) : Prop :=
  ∃ s t : ℕ, k = 2 * s ∧ l = 2 * t ∧
    ∀ x y : List ℕ, arcLabels T x y ↔ Paired s x ∧ Paired t y

end FurtherTheory.KirbyArcs
