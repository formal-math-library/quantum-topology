/-
Disc systems with two sides or more in every ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem

/-!
# Two sides in every ball

A ball with a single side only is a bump on its disc.  A disc system has two sides in every
ball when there is no such ball.  This file gives the definition only.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.HasTwoSides`.
-/

open Set Metric

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- Every side shares its ball with another side. -/
def HasTwoSides : Prop :=
  ∀ (i : Fin m) (b : Bool), ∃ (i' : Fin m) (b' : Bool), (i', b') ≠ (i, b) ∧
    ∀ z z', D.side i' b' z' ∈ connectedComponentIn D.cut (D.side i b z)

end SkeinStructure.Guts.DiscSystem

end
