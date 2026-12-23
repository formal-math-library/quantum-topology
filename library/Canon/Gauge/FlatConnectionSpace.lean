/-
The space of flat connections of a principal bundle and its formal tangent spaces.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection

/-!
# The space of flat connections of a principal bundle

Let `P → S` be a smooth principal `G`-bundle.  A connection on `P` is a one-form `Θ` on the total
space with values in the Lie algebra `𝔤` of `G` (`PrincipalBundle.IsConnection`), and the
connections form an affine space `𝒜` (`PrincipalBundle.connections`).  Its space of translations
consists of the equivariant horizontal one-forms on the total space, which are the one-forms on
`S` with values in the adjoint bundle `ad P`.  The curvature of `Θ` is the two-form
`Ω = dΘ + ½[Θ ∧ Θ]` on the total space (`LieGroup.curvatureForm`), the equivariant horizontal
form that the curvature `F_A`, a two-form on `S` with values in `ad P`, corresponds to.

## Main definitions

* `PrincipalBundle.covariantExtDerivOneForm I I' Θ η`: the covariant exterior derivative
  `d_Θ η = dη + [Θ ∧ η]` of a one-form `η` with values in `𝔤`.
* `PrincipalBundle.flatConnections I I' P hP`: the set `ℱ ⊂ 𝒜` of the flat connections.
* `PrincipalBundle.flatTangentSpace I I' P hP Θ`: the formal tangent space `T_Θ ℱ = Z¹(S; ad P)`
  of `ℱ` at `Θ`, the kernel of `d_Θ` in the space of translations of `𝒜`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

variable {P} in
/-- The covariant exterior derivative `d_Θ η = dη + [Θ ∧ η]` of a one-form `η` on the total space
with values in the Lie algebra `𝔤`, for a one-form `Θ` with values in `𝔤`: on tangent vectors `v`
and `w` at a point `p` its value is `dη (v, w) + ⁅Θ v, η w⁆ - ⁅Θ w, η v⁆`, the exterior derivative
being taken in the preferred chart at `p`. -/
def covariantExtDerivOneForm (Θ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    (p : P.E) (v w : TangentSpace I' p) : GroupLieAlgebra I G :=
  @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I I' η p) (range I')
    (extChartAt I' p p) ![v, w]) + (⁅Θ p v, η p w⁆ - ⁅Θ p w, η p v⁆)

/-- The **space of flat connections** `ℱ ⊂ 𝒜` of a smooth principal `G`-bundle `P`: the set of
the connections `Θ` on `P` that are flat, which means that the curvature `Ω = dΘ + ½[Θ ∧ Θ]` of
`Θ` vanishes at every point of the total space on every pair of tangent vectors.

See more: goldman-symplectic-nature p.10

Convention: a connection is a `𝔤`-valued one-form on the total space (`PrincipalBundle.connections`), and its curvature `F_A`, a two-form on the base with values in `ad P`, is taken as the equivariant horizontal two-form `Ω` on the total space that it corresponds to. -/
def flatConnections (hP : P.IsSmooth IM I I') :
    Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :=
  {Θ | Θ ∈ P.connections I I' hP ∧
    ∀ (p : P.E) (v w : TangentSpace I' p), LieGroup.curvatureForm I I' Θ p v w = 0}

/-- The **formal tangent space** `T_Θ ℱ = Z¹(S; ad P)` of the space of flat connections of a
smooth principal `G`-bundle `P` at a connection `Θ`.  The tangent space of the affine space `𝒜`
of connections is its space of translations, the one-forms on the base with values in `ad P`,
which are the equivariant horizontal `𝔤`-valued one-forms on the total space; `T_Θ ℱ` consists of
those `η` among them with `d_Θ η = dη + [Θ ∧ η] = 0`, the kernel of the linearisation at `Θ` of
the curvature.

See more: goldman-symplectic-nature p.10 ; entries p.10057

Convention: forms on the base with values in `ad P` are taken as the equivariant horizontal forms on the total space, the direction of `PrincipalBundle.connections`, and `d_A η` as `dη + ⁅Θ ∧ η⁆` there; `Θ` may be any one-form, the source's case being a flat connection. -/
def flatTangentSpace (hP : P.IsSmooth IM I I')
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :=
  {η | η ∈ (P.connections I I' hP).direction ∧
    ∀ (p : P.E) (v w : TangentSpace I' p), covariantExtDerivOneForm I I' Θ η p v w = 0}

end PrincipalBundle
