/-
Irreducible connections on the trivial principal bundle for a matrix group.
-/
import Canon.Gauge.GaugeEquivalence
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Irreducible connections

A connection `A` on the trivial principal `G`-bundle over a manifold `M` is irreducible when its
stabiliser in the group of gauge transformations is as small as possible: the gauge transformations
`g` with `g⁻¹ A g + g⁻¹ dg = A` are exactly the locally constant maps with values in the centre of
`G`.  On a connected manifold these are the constant maps with a central value; for `G = SU(2)`
the stabiliser of an irreducible connection is then the set of the two constant gauge
transformations `1` and `-1`, and irreducibility is equivalent to the vanishing of the cohomology
`H^0(M, d_A)`.  On a manifold with `n` connected components the stabiliser of an irreducible
`SU(2)`-connection is the group `(±1)^n` of the maps that are `1` or `-1` on each component (see
the tests of this file).

The setting is that of Chern–Simons theory on a closed 3-manifold: the group is `SU(2)`, or a
group of matrices, a connection is a one-form on the manifold with values in the Lie algebra,
that is a connection on the trivial bundle, and the classes of the irreducible flat connections
are those over which the semi-classical approximation of the path integral is summed.

## Main definitions

* `Gauge.Connection.IsIrreducible A`: the gauge transformations fixing `A` are the locally
  constant maps with central values.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The connection `A` on the trivial principal `G`-bundle over `M`, a one-form on `M` with
values in the Lie algebra of `G`, is irreducible: its stabiliser in the group of gauge
transformations is as small as it can be, one copy of the centre of `G` for each connected
component of `M`.  That is, a gauge transformation `g` fixes `A`, in the sense that
`g⁻¹ A g + g⁻¹ dg = A`, if and only if it is a locally constant map each of whose values is an
element of `G` that commutes with every element of `G`.  In a complete algebra such maps fix
every connection, so that only the other implication has content.  On a connected manifold the
locally constant maps are the constant ones: for `G = SU(2)`, whose centre is `{1, -1}`, the
stabiliser of an irreducible connection is the set of the two constants `1` and `-1`.  On a
manifold with `n` connected components it is `(±1)^n`, and a connection on a disjoint union is
irreducible exactly when it is so on each part.  On the empty manifold every connection is
irreducible.

For `G = SU(2)` a connection `A` is irreducible exactly when the cohomology `H^0(M, d_A)` of the
complex `d_A f = df + [A, f]` vanishes.  The flat `SU(2)`-connections on a closed 3-manifold
that are irreducible are those over whose classes the semi-classical approximation of the
Chern–Simons path integral is summed.

See more: ohtsuki-problems-invariants p.103 ; freed-remarks-chern-simons p.24
Convention: the sources use the word without a definition, and it is read as the usual notion of gauge theory, the stabiliser being the centre of `G`, which is `±1` for `SU(2)`; as in the sources, a connection is a form on `M` with values in the Lie algebra, a connection on the trivial bundle, every principal `SU(2)`-bundle over a 3-manifold being trivial; for a group `G` other than `SU(2)` the centre of `G` replaces `±1`; on a manifold that is not connected the stabiliser is the centre on each component, that is the locally constant maps to the centre; `g⁻¹` is Mathlib's `Ring.inverse`, the inverse of `g x`, as every value of `g` is invertible. -/
def Connection.IsIrreducible (A : Connection I M G) : Prop :=
  ∀ g : GaugeTransformation I M G, g.Carries A A ↔
    IsLocallyConstant g.toFun ∧ ∀ x : M, ∀ h ∈ G, g x * h = h * g x

end Gauge
