import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Topology.Covering.PathLift

/-!
# The real line as a covering space of the circle

The map `Circle.exp` makes the real line a covering of the unit circle, whose deck transformations
are the translations by the multiples of `2π`.  Rescaling it to have period one gives
`Circle.expCovering`.  Since the line is simply connected, the fundamental group of the circle
based at `1` is the deck group.

## Main definitions

* `Circle.expCovering`: the covering map, normalised to period one.
* `ContinuousMap.IsPathLift`: the relation that one path lifts another through a map, taking the
  lift as the earlier argument.
* `Circle.fundamentalGroupEquivZMultiples`: the identification of the fundamental group at `1` with
  the deck group.
* `Circle.fundamentalGroupGenerator`: the class acting on the line as translation by `2π`.

For the degree of a map from the circle to itself, see `Circle.degree` in
`Canon.Lemmas.Topology.CircleDegree`.
-/

noncomputable section

namespace ContinuousMap

variable {Y : Type*} {B : Type*}
  [TopologicalSpace Y] [TopologicalSpace B]
  (f : Y → B)
  (upper : C(unitInterval, Y))
  (lower : C(unitInterval, B))

/-- `upper` is a lift of the path `lower` through `f`. The root-level `IsPathLift` says the same,
but takes the path below before its lift. -/
def IsPathLift : Prop :=
  _root_.IsPathLift f lower upper

/-- Being a lift of `lower` through `f` amounts to an equality of functions: following the path by
`f` gives `lower`. -/
theorem isPathLift_iff :
    IsPathLift f upper lower ↔ f ∘ upper = lower :=
  ⟨fun lifts => funext lifts, fun same r => congrFun same r⟩

end ContinuousMap

namespace Circle

open Real

/-- The line covers the unit circle with period one by taking `t` to the point whose argument is
`2πt`. As `t` runs over the unit interval, the image goes once round counterclockwise. -/
def expCovering : C(ℝ, Circle) :=
  Circle.exp.comp ⟨fun s => 2 * π * s, by fun_prop⟩

variable (x : ℝ)

/-- The formula for the period-one covering at a point of the line. -/
@[simp]
theorem expCovering_apply :
    expCovering x = Circle.exp (2 * π * x) :=
  rfl

/-- The period-one covering agrees with `Real.fourierChar`, the standard additive character of the
real numbers in Mathlib. -/
theorem expCovering_apply_eq_fourierChar :
    expCovering x = Real.fourierChar x :=
  rfl

/-- The fundamental group of the circle at `1` is isomorphic to the opposite of the group of
translations of the line by multiples of `2π`. The isomorphism is the monodromy of `Circle.exp`,
read off at the point `0` of the fibre over `1`. -/
def fundamentalGroupEquivZMultiples : FundamentalGroup Circle 1 ≃*
    (Multiplicative ↥(AddSubgroup.zmultiples (2 * π)))ᵐᵒᵖ :=
  isAddQuotientCoveringMap_exp.fundamentalGroupEquiv <|
    ⟨0, Circle.exp_zero⟩

/-- The class of loops at `1` whose monodromy translates the line by `+2π`. It is the positive
generator of the fundamental group, here with the product given by concatenation order. -/
def fundamentalGroupGenerator :
    FundamentalGroup.Concat Circle 1 :=
  MulOpposite.op <| fundamentalGroupEquivZMultiples.symm <|
    MulOpposite.op <| Multiplicative.ofAdd ⟨2 * π, AddSubgroup.mem_zmultiples _⟩

end Circle

end
