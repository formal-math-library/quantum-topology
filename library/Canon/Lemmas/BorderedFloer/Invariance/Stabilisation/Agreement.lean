/-
Structures of two diagrams that agree along a map.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Agreeing structures

Structures of two diagrams agree along a map of the surfaces on a set if the derivative of the map
intertwines them there.

## Main definitions

* `BorderedFloer.StructuresAgreeOn`: the relation.
-/

open scoped Manifold
open Set

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The map carries the structures of the first family at the points of the set to those of the
second family. -/
def StructuresAgreeOn {H H' : AnalyticBorderedDiagram Z} (f : H.Surface → H'.Surface)
    (C : Set H.Surface) (J : H.StructureFamily) (J' : H'.StructureFamily) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ C, ∀ v : ℂ,
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a (J s a v) : ℂ) =
      J' s (f a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a v)

end BorderedFloer
