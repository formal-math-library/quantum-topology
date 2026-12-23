/-
The gauge transformation `A^g = g⁻¹ A g + g⁻¹ dg` of a connection with values in the Lie algebra
of a Lie group.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The gauge transformation of a connection by an element of the gauge group

Let `G` be a Lie group with Lie algebra `𝔤`, the tangent space of `G` at the identity, and let `M`
be a smooth manifold.  A connection on `M` is a one-form `A` on `M` with values in `𝔤`, and the
gauge group is the group of smooth maps `g : M → G` under pointwise multiplication.  The gauge
transformation of `A` by `g` is the connection `A^g = g⁻¹ A g + g⁻¹ dg`.

## Main definitions

* `LieGroup.gaugeTransform I J A g`: the connection `A^g`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The **gauge transformation** `A^g = g⁻¹ A g + g⁻¹ dg` of a connection `A`, a one-form on the
manifold `M` with values in the Lie algebra `𝔤` of the Lie group `G`, by an element `g` of the
gauge group, the group of smooth maps from `M` to `G` under pointwise multiplication.  At a point
`x` and a tangent vector `v` at `x`,
`A^g v = Ad (g x)⁻¹ (A v) + (dL_{(g x)⁻¹}) (dg v)`:
the first term is the adjoint action of `(g x)⁻¹` on the value of `A`, the adjoint action
`Ad a` of an element `a` of `G` on `𝔤` being the derivative at the identity of the conjugation
`h ↦ a * h * a⁻¹`; the second is the value on `v` of the pullback by `g` of the Maurer–Cartan
form of `G`, which sends a tangent vector `w` at a point `a` of `G` to its left translate
`(dL_{a⁻¹}) w` in `𝔤`, the derivative at `a` of `h ↦ a⁻¹ * h` applied to `w`.

See more: alekseev-grosse-schomerus-i p.4
Convention: the Lie algebra of `G` is Mathlib's `GroupLieAlgebra I G`, the tangent space at the identity; `M` is a smooth manifold of any dimension, a surface in the source; `A` is any family of continuous linear maps from the tangent spaces of `M` to the Lie algebra, with no smoothness asked. -/
def gaugeTransform [LieGroup I ∞ G] [IsManifold J ∞ M]
    (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (g : C^∞⟮J, M; I, G⟯) :
    ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G := fun x =>
  let Ad : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
    mfderiv I I (fun h : G => (g x)⁻¹ * h * g x) 1
  let θ : TangentSpace I (g x) →L[ℝ] GroupLieAlgebra I G :=
    mfderiv I I (fun h : G => (g x)⁻¹ * h) (g x)
  Ad ∘L A x + θ ∘L mfderiv J I g x

end LieGroup
