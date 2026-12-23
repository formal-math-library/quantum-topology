/-
The universal connection on the product of the space of connections of a principal bundle with
the bundle.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection

/-!
# The universal connection

The connections on a smooth principal `G`-bundle `π : P → M` form an affine space `𝒜_P`
(`PrincipalBundle.connections`).  The product `𝒜_P × P` is a principal `G`-bundle over
`𝒜_P × M`, with `G` acting on the factor `P`, and it carries a tautological connection: at the
point `(Θ, p)` it is the connection `Θ` in the directions of `P`, and it does not see the
directions of `𝒜_P`.

* `PrincipalBundle.universalConnection I I' P hP Θ p`: the value of the universal connection at
  the point `(Θ, p)` of `𝒜_P × P`, a linear map on the tangent space of `𝒜_P × P` at this
  point.
-/

namespace PrincipalBundle

open Bundle MulOpposite
open scoped Manifold ContDiff

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The universal connection `Θ_P` of a smooth principal `G`-bundle `π : P → M`, a one-form
with values in the Lie algebra `𝔤` of `G` on the product `𝒜_P × P` of the affine space `𝒜_P`
of all connections on `P` with the total space: its value at the point `(Θ, p)` on the tangent
vector `(a, v)`, where `a` is a vector of the affine space `𝒜_P` and `v` is a tangent vector
of `P` at `p`, is `Θ_p (v)`.  So `Θ_P` restricts to `Θ` on the slice `{Θ} × P` and to zero on
the slice `𝒜_P × {p}`, and these two restrictions determine it.

See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.29
Convention: the tangent space of `𝒜_P × P` at `(Θ, p)` is the product of the space of vectors of the affine space `𝒜_P` (Mathlib's `AffineSubspace.direction`) with the tangent space of `P` at `p`, and the one-form is given by its values, linear maps on these tangent spaces; no topology or smooth structure is put on `𝒜_P`. -/
noncomputable def universalConnection (hP : P.IsSmooth IM I I') (Θ : P.connections I I' hP) (p : P.E) :
    (P.connections I I' hP).direction × TangentSpace I' p →ₗ[ℝ] GroupLieAlgebra I G :=
  (Θ.1 p : TangentSpace I' p →ₗ[ℝ] GroupLieAlgebra I G) ∘ₗ
    LinearMap.snd ℝ (P.connections I I' hP).direction (TangentSpace I' p)

end PrincipalBundle
