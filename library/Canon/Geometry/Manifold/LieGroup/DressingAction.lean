import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Geometry.Manifold.LieGroup.LeftRightAdjoint
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The dressing action of a Lie group with a classical twist

Let `G` be a Lie group with Lie algebra `𝔤`, let `c ∈ 𝔤 ⊗ 𝔤` be nondegenerate, invariant and
symmetric, and let `t ∈ 𝔤 ⊗ 𝔤` be a classical twist for `c`: an antisymmetric tensor with
`½ [t, t] = -[c₁₂, c₁₃]`. Put `r = t + c`. Contracting the first, respectively the second, leg of
`r` with a linear form `ξ` on `𝔤` gives the two elements `r₊(ξ) = (ξ ⊗ id)(r)` and
`r₋(ξ) = -(id ⊗ ξ)(r)` of `𝔤`. The Lie algebra `𝔤 ⊕ 𝔤` acts on `G` by the vector fields
`(x, y) ↦ (h ↦ x h - h y)`, the first summand through left and the second through right
translations, and in the dressing action `ξ` acts by the field of the pair `(r₊(ξ), r₋(ξ))`.

## Main definitions

* `LieGroup.rMatrixVectorField`: the vector field `h ↦ r₊(ξ) h - h r₋(ξ)` of a tensor `r` and a
  linear form `ξ`.
* `LieGroup.dressingVectorField`: the dressing action of `c` and the classical twist `t`, the
  vector fields of `r = t + c`.
-/

open scoped TensorProduct

namespace LieGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The vector field `h ↦ r₊(ξ) h - h r₋(ξ)` on the Lie group `G` attached to a tensor
`r ∈ 𝔤 ⊗ 𝔤` and a linear form `ξ` on the Lie algebra `𝔤`, where `r₊(ξ) = (ξ ⊗ id)(r)` and
`r₋(ξ) = -(id ⊗ ξ)(r)`: its value at `h` is the value of the right-invariant vector field of
`r₊(ξ)` minus the value of the left-invariant vector field of `r₋(ξ)`. -/
noncomputable def rMatrixVectorField (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) : TangentSpace I h :=
  leftRightAdjointVectorFields.right (TensorProduct.lid 𝕜 _ (ξ.rTensor _ r)) h -
    mulInvariantVectorField (-TensorProduct.rid 𝕜 _ (ξ.lTensor _ r)) h

variable [CompleteSpace E] [LieGroup I (minSmoothness 𝕜 3) G]

/-- The dressing action on the Lie group `G` with Lie algebra `𝔤`, for a nondegenerate invariant
symmetric element `c` of `𝔤 ⊗ 𝔤` and a classical twist `t` for `c`: put `r = t + c`,
`r₊(ξ) = (ξ ⊗ id)(r)` and `r₋(ξ) = -(id ⊗ ξ)(r)`; then the linear form `ξ` on `𝔤` acts by the
vector field `h ↦ r₊(ξ) h - h r₋(ξ)`, the field of the pair `(r₊(ξ), r₋(ξ))` for the action of
`𝔤 ⊕ 𝔤` in which the first summand acts through left and the second through right translations.

See more: ganev-jordan-safronov p.12; ganev-jordan-safronov p.12
Convention: `G` is any Lie group over a nontrivially normed field, not only a connected reductive group; the hypothesis asks that `c` is symmetric, nondegenerate and invariant under `𝔤` (under `G` if `G` is connected), `t` antisymmetric and `½[t, t] = -[c₁₂, c₁₃]`. -/
noncomputable def dressingVectorField (c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (_ht : LieAlgebra.IsClassicalTwist 𝕜 c t) (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    TangentSpace I h :=
  rMatrixVectorField (t + c) ξ h

end LieGroup
