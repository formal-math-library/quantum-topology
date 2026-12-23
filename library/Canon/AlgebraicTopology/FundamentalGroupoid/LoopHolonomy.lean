/-
The holonomy of a loop, with respect to a path from the base point.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The holonomy of a loop

A loop in a topological space `X` is a continuous map `L` of the circle into `X`; it has no base
point.  To read it as an element of the fundamental group of `X` at a base point `x`, choose a
point `L t₀` on the loop and a path `γ` from `x` to this point.  The holonomy of `L` with
respect to `γ` is the class of the loop at `x` that runs along `γ`, then once around `L` in the
direction of the orientation of the circle, and then back along `γ`.

On a marked surface the space `X` is the surface without its marked points.

## Main definitions

* `ContinuousMap.circlePath L t₀`: the closed path at `L t₀` that runs once around `L`.
* `ContinuousMap.loopHolonomy L t₀ γ`: the holonomy of `L` with respect to `γ`.
-/

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The closed path at `L t₀` that runs once around the loop `L`, a continuous map of the circle
into `X`: it starts and ends at the parameter `t₀` and moves in the direction of the orientation
of the circle, counterclockwise: `s ↦ L (t₀ · exp (2πs))` for `s` in the unit interval. -/
noncomputable def circlePath (L : C(Circle, X)) (t₀ : Circle) : Path (L t₀) (L t₀) where
  toFun s := L (t₀ * Circle.exp (2 * Real.pi * s))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The holonomy of a loop `L`, a continuous map of the circle into a topological space `X`,
with respect to a path `γ` from a base point `x` to a point `L t₀` of the loop: the class in the
fundamental group of `X` at `x` of the loop `γ · ℓ · γ⁻¹`, where `ℓ` is the closed path at
`L t₀` that runs once around `L` in the direction of its orientation, `·` is concatenation and
`γ⁻¹` is `γ` run backwards.

On a marked surface, `X` is the surface without its marked points.

See more: thurston-positive-basis-skein p.2 -/
noncomputable def loopHolonomy (L : C(Circle, X)) (t₀ : Circle) {x : X} (γ : Path x (L t₀)) :
    FundamentalGroup X x :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (γ.trans ((L.circlePath t₀).trans γ.symm)))

end ContinuousMap
