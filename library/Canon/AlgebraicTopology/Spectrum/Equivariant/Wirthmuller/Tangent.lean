import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The tangent representation of a homogeneous space

The tangent space of `G/H` at `eH`, for a subgroup `H` of a Lie group `G`, as an orthogonal
representation of `H`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  (I : ModelWithCorners ℝ E M) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- The tangent vectors at `1` to a subgroup `H` of a Lie group `G`: the velocities of the curves
in `H` through `1`. -/
def subgroupTangent (H : Subgroup G) : Set (GroupLieAlgebra I G) :=
  {X | ∃ γ : ℝ → G, (∀ t, γ t ∈ H) ∧ γ 0 = 1 ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (ContinuousLinearMap.toSpanSingleton ℝ X)}

/-- An orthogonal representation `L` of a subgroup `H` of a Lie group `G` as the tangent
representation `T_{eH}(G/H)`: a linear map `T_1 G → L`, the differential of the projection
`G → G/H`, which is onto with kernel `T_1 H` and takes the adjoint action of `H` to the action
on `L`. The invariant inner product on the tangent space is the one of `L`.

See more: schwede-global-homotopy-theory p.279
Convention: the tangent space of `G/H` is taken as `T_1 G / T_1 H`, without the manifold `G/H`; `G` may be any Lie group and `H` any subgroup, where the source takes a closed subgroup of a compact Lie group. -/
structure TangentRepresentation [LieGroup I ∞ G] {H : Subgroup G} (ρL : H →* (L ≃ₗᵢ[ℝ] L)) where
  /-- The differential at `1` of the projection `G → G/H`. -/
  proj : GroupLieAlgebra I G →L[ℝ] L
  surjective_proj : Function.Surjective proj
  proj_eq_zero_iff : ∀ X, proj X = 0 ↔ X ∈ subgroupTangent I H
  proj_adjoint : ∀ (h : H) X, proj (LieGroup.adjoint I G h X) = ρL h (proj X)

end ComplementaryLemmas
