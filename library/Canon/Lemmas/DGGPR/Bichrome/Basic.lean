import Canon.DGGPR.StateSpace.BichromeGraph

/-!
# The colours of bichrome graphs

* `DGGPR.red_ne_blue`: red edges are not blue.
* `DGGPR.blue_injective`: the label of a blue edge is determined by its colour.
-/

open CategoryTheory

universe v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C]

/-- Red edges are not blue. -/
theorem red_ne_blue [Nontrivial C] (V : C) : red C ≠ blue V := by
  intro h
  obtain ⟨X, hX⟩ := exists_ne V
  exact hX (congrArg (fun c : BichromeColour C => c.obj ⟨X⟩) h)

/-- The label of a blue edge is determined by its colour. -/
theorem blue_injective [Nonempty C] : Function.Injective (blue : C → BichromeColour C) :=
  fun _ _ h => congrArg (fun c : BichromeColour C => c.obj ⟨Classical.arbitrary C⟩) h

end DGGPR
