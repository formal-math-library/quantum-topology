/-
Complex lifts of the coboundary of a class of the boundary of a 4-manifold.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Complex lifts of a coboundary

A class `u` of `H¹(M; ℂ/aℤ)` of the boundary `M` of a 4-manifold `W` has a coboundary `δu` in
`H²(W, M; ℂ/aℤ)`, which may lift to complex classes of the pair `(W, M)`.

## Main definitions

* `FurtherNotions.IsConnectingLift j u x`: the relative class of `x` lifts `δu`.
-/

open scoped Manifold
open AlgebraicTopology

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M]

/-- The complex relative 2-cocycle `x` of the manifold `W` modulo its boundary *lifts* the class
`δu` of `H²(W, M; ℂ/aℤ)`, where `j : M → W` is the boundary of `W` and `u` a class of
`H¹(M; ℂ/aℤ)`: some cochain `b` of `W` extends a cocycle of the class `u`, and its coboundary,
a relative cocycle of the class `δu`, is `x` modulo `aℤ`. -/
def IsConnectingLift {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    (j : C(M, W)) {a : ℂ} (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1)
    (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) : Prop :=
  ∃ (b : singularCochain W (ℂ ⧸ AddSubgroup.zmultiples a) 1)
    (v : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1),
    singularCochainMap ℤ _ 1 j b = v ∧ Submodule.Quotient.mk v = u ∧
      ∀ s, singularCoboundary ℤ W _ 1 b s = ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a)

end FurtherNotions
