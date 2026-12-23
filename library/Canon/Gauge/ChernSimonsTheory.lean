/-
Classical Chern–Simons theory: its fields, its Lagrangian and its phase spaces.
-/
import Canon.Gauge.ChernSimons
import Canon.Geometry.Manifold.ChernSimons.FlatRestriction
import Canon.Manifold.Framing
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Chern–Simons fields

For a compact, simply connected gauge group `G`, a field on a closed three-manifold is a framing of
the manifold with a `G`-connection.

## Main definitions

* `Gauge.ChernSimonsField o G`: a framing of an oriented three-manifold and a connection on it.
-/

open CategoryTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- A field of Chern–Simons theory on an oriented three-manifold: a framing of the tangent bundle,
positive for the orientation, and a gauge field, that is a connection on a principal `G`-bundle.
The group `G` is connected and simply connected, so every such bundle is trivial, and the connection
is one on the trivial bundle.

See more: atiyah-tqft-1988 p.11
Convention: the gauge group is connected and simply connected, the usual setting, in which every principal bundle on a three-manifold is trivial; so the gauge field lives on the trivial bundle, where the Chern–Simons function is defined. -/
structure ChernSimonsField {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    [SimplyConnectedSpace G] where
  /-- The framing: a trivialisation of the tangent bundle, positive for the orientation. -/
  framing : {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p //
    Manifold.IsFraming o F}
  /-- The gauge field. -/
  connection : Connection (𝓡 3) M G

end Gauge

end
