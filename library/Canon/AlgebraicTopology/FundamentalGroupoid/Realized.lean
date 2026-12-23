/-
Homomorphisms of fundamental groups realised by maps.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Homomorphisms of fundamental groups realised by maps

* `FundamentalGroup.IsRealizedBy φ f`: the map `f` induces the homomorphism `φ` after a change of
  base point along some path.
-/

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The homomorphism `φ : π₁(X, x) → π₁(Y, y)` is realised by the continuous map `f : X → Y`: for
some path `γ` from `f x` to `y`, the image of the class of every loop `α` at `x` is the class of
the loop that runs backwards along `γ`, then along `f ∘ α`, then along `γ`.

See more: purcell-hyperbolic-knot-theory p.117
Convention: realised means induced by the map up to the change of base point along some path, so up to an inner automorphism; paths are concatenated from left to right. -/
def IsRealizedBy (φ : FundamentalGroup X x →* FundamentalGroup Y y) (f : C(X, Y)) : Prop :=
  ∃ γ : Path (f x) y, ∀ α : Path x x,
    φ (fromPath (Path.Homotopic.Quotient.mk α)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.symm.trans (α.map f.continuous)).trans γ))

end FundamentalGroup
