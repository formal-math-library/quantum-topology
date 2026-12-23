/-
The conjugacy class of the fundamental group determined by a free loop.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Free loops and the fundamental group

A closed curve in a space `X`, given as a continuous map `γ : C(Circle, X)` with no reference to
a base point, does not determine an element of the fundamental group `π₁(X, x₀)` but a conjugacy
class of it: join `x₀` to a point of the curve by a path, run along that path, once around the
curve and back.  Different connecting paths give conjugate elements.

Instead of choosing a connecting path, this file defines the relation between group elements and
free loops; statements about "the element attached to the closed curve" (the trace of a
representation on a curve, the class of a meridian, …) quantify over all related elements.

## Main definitions

* `FundamentalGroup.circleLoop γ`: the loop `t ↦ γ (exp (2πit))` based at `γ 1`.
* `FundamentalGroup.RepresentsLoop g γ`: the element `g` of `π₁(X, x₀)` lies in the conjugacy
  class determined by the free loop `γ`.
-/

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The loop based at `γ 1` that runs once around the circle map `γ`: the path
`t ↦ γ (exp (2πit))`, `t ∈ [0, 1]`. -/
noncomputable def circleLoop (γ : C(Circle, X)) : Path (γ 1) (γ 1) where
  toFun t := γ (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The element `g` of the fundamental group `π₁(X, x₀)` *represents the free loop* `γ`, a
continuous map from the circle to `X`: the loop `g` is freely homotopic to the closed curve `γ`.
This is stated through a connecting path: there is a path `q` from the base point `x₀` to the
point `γ 1` of the curve such that the change of base point along `q` carries `g` to the homotopy
class of the loop `t ↦ γ (exp (2πit))` based at `γ 1`.  In other words, `g` is the class of the
loop that runs along `q`, once around `γ`, and back along `q`.

The elements representing a given free loop form one conjugacy class of `π₁(X, x₀)` (or none, if
the loop lies in another path component), and this class depends only on the free homotopy class
of `γ`.

See more: bullock-characters p.3
Convention: the loop runs once around the circle counterclockwise, `t ↦ γ (exp (2πit))`, so that precomposing `γ` with complex conjugation inverts the class. -/
def RepresentsLoop {x₀ : X} (g : FundamentalGroup X x₀) (γ : C(Circle, X)) : Prop :=
  ∃ q : Path x₀ (γ 1),
    fundamentalGroupMulEquivOfPath q g = fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))

end FundamentalGroup
