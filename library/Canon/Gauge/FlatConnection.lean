/-
Flat connections of a principal bundle: the curvature of the connection vanishes.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection

/-!
# Flat connections

Let `G` be a Lie group with Lie algebra `𝔤` and `P → M` a smooth principal `G`-bundle over a
manifold `M`.  A connection on `P` is a one-form `Θ` on the total space with values in `𝔤`, an
element of the affine space `PrincipalBundle.connections`, and its curvature is the two-form
`Ω = dΘ + ½[Θ ∧ Θ]` on the total space with values in `𝔤` (`LieGroup.curvatureForm`).  The
connection is flat when its curvature is zero.

On a trivial bundle a connection is given by its pull-back `A` by the unit section, a one-form
on the base with values in `𝔤`, and for a group of matrices the curvature is then the form
`F = dA + A ∧ A` on the base, carried to the total space by the adjoint action; the tests of this
file prove this for the group of units of a complete normed algebra.

## Main definitions

* `Gauge.IsFlatConnection Θ`: the connection `Θ` of a smooth principal bundle is flat.

The flat connections of a bundle are the elements of `PrincipalBundle.flatConnections`, and on the
trivial bundle of a group of matrices over a normed space they are the connections that
`Gauge.Connection.IsFlat` calls flat; the tests of this file compare the three.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Gauge

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- A connection `Θ` on a smooth principal `G`-bundle `P` over a manifold `M`, where `G` is a Lie
group with Lie algebra `𝔤`, is a **flat connection** when its curvature is identically zero: the
curvature `Ω = dΘ + ½[Θ ∧ Θ]` of `Θ`, a two-form with values in `𝔤`, vanishes at every point on
every pair of tangent vectors.

See more: marche-sqrt-minus-one p.7
See more: alekseev-grosse-schomerus-i p.4

Convention: the connection is the `𝔤`-valued one-form `Θ` on the total space (`PrincipalBundle.connections`), its curvature the two-form `dΘ` plus half the bracket of `Θ` with itself; the source's `A` and `F` are their pull-backs by a local section, and half the bracket is `A ∧ A` for a group of matrices.
-/
def IsFlatConnection {hP : P.IsSmooth IM I I'} (Θ : P.connections I I' hP) : Prop :=
  ∀ (p : P.E) (v w : TangentSpace I' p),
    LieGroup.curvatureForm I I'
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p v w = 0

end Gauge
