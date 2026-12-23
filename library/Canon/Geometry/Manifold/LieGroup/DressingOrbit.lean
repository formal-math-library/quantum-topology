import Canon.Geometry.Manifold.LieGroup.DressingAction
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The open dressing orbit of a Lie group

Let `G` be a real or complex Lie group with Lie algebra `𝔤`, let `c` be a nondegenerate
invariant symmetric element of `𝔤 ⊗ 𝔤` and `t` a classical twist for `c`. The linear forms on `𝔤`
act on `G` by the dressing vector fields of `c` and `t`, and the orbit of the identity for this
action, the set of the points that are joined to the identity by a chain of integral curves of
dressing vector fields, is the open dressing orbit `G°`. The dressing vector field of a complex
group is complex linear in the linear form, so integral curves along real times suffice there.

## Main definitions

* `LieGroup.openDressingOrbit`: the orbit of the identity for the dressing action of `𝔤*`.
-/

open scoped Manifold TensorProduct

namespace LieGroup

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G]

/-- The curve `γ`, defined on the scalars, is an integral curve of the vector field `v` along the
real segment from `0` to `T`: at each of its points it has, within the segment, the derivative
`v` of its value. -/
def openDressingOrbit.IsCurve (γ : 𝕜 → G) (v : (x : G) → TangentSpace I x) (T : ℝ) : Prop :=
  ∀ s ∈ ((↑) : ℝ → 𝕜) '' Set.Icc 0 T, HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ
    (((↑) : ℝ → 𝕜) '' Set.Icc 0 T) s ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (v (γ s)))

variable [CompleteSpace E] [Group G] [LieGroup I (minSmoothness 𝕜 3) G]

/-- The open dressing orbit `G°` of the real or complex Lie group `G` for a nondegenerate
invariant symmetric `c ∈ 𝔤 ⊗ 𝔤` and a classical twist `t` for `c`: the orbit through the identity
`e` of the dressing action of `𝔤*` on `G`, in which a linear form `ξ` acts by its dressing vector
field. A point lies in the orbit when finitely many steps lead to it from `e`, each step running
along an integral curve of the dressing vector field of some `ξ` from its value at time `0` to
its value at a real time `T ≥ 0`.

See more: ganev-jordan-safronov p.12; ganev-jordan-safronov p.12
Convention: `G` is any Lie group over `ℝ` or over `ℂ`, such as a real or complex connected reductive group; the orbit of the action of `𝔤*` by vector fields is taken as the set of the points reached from `e` along chains of integral curves of the dressing vector fields, run for real times: over `ℂ` the complex times are absorbed by the multiples of `ξ`. -/
def openDressingOrbit (c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) : Set G :=
  {g | Relation.ReflTransGen (fun x y : G => ∃ (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G))
    (γ : 𝕜 → G) (T : ℝ), 0 ≤ T ∧
      openDressingOrbit.IsCurve γ (dressingVectorField c t ht ξ) T ∧ γ 0 = x ∧
        γ (T : 𝕜) = y) 1 g}

end LieGroup
