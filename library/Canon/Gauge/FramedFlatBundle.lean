/-
Framed three-manifolds with a flat connection, up to the diffeomorphisms that carry them along.
-/
import Canon.Bordism.Basic
import Canon.Gauge.FlatConnection
import Canon.Manifold.OrientedDiffeomorphic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Framed three-manifolds with a flat connection

A topological invariant of a framed manifold with the gauge class of a flat connection is a
function of a closed oriented three-manifold `M`, a smooth trivialisation of its tangent bundle, a
smooth principal `G`-bundle and a flat connection on it, unchanged when all of this is carried
along an orientation-preserving diffeomorphism of `M` covered by an isomorphism of bundles.  An
isomorphism over the identity of `M` is a gauge transformation.

## Main definitions

* `Gauge.FramedFlatBundle I G`: such data.
* `Gauge.FramedFlatBundle.IsCarriedTo`: one is carried to the other.
-/

open MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- A **framed three-manifold with a flat `G`-connection**: a closed oriented smooth three-manifold,
a framing, that is, a smooth trivialisation of its tangent bundle, a smooth principal `G`-bundle
over it and a flat connection on this bundle.

See more: ohtsuki-problems-invariants p.104
Convention: the framing need not agree with the orientation; the total space is modelled on `ℝⁿ` for a number `n` that is part of the data. -/
structure FramedFlatBundle where
  /-- The manifold. -/
  manifold : BordismB.ClosedOrientedManifold 3
  /-- The framing. -/
  framing : (x : manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x
  /-- The framing is smooth. -/
  isLocalFrameOn_framing : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i x => framing x (EuclideanSpace.single i 1)) Set.univ
  /-- The dimension of the total space. -/
  dim : ℕ
  /-- The bundle. -/
  bundle : PrincipalBundle.{0} G manifold.carrier
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) bundle.E]
  [isManifold : IsManifold (𝓡 dim) ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth (𝓡 3) I (𝓡 dim)
  /-- The connection form. -/
  form : ∀ p : bundle.E, TangentSpace (𝓡 dim) p →L[ℝ] GroupLieAlgebra I G
  /-- The form is a connection. -/
  mem_connections : form ∈ bundle.connections I (𝓡 dim) isSmooth
  /-- The connection is flat. -/
  isFlat : IsFlatConnection (⟨form, mem_connections⟩ : bundle.connections I (𝓡 dim) isSmooth)

instance (X : FramedFlatBundle I G) : ChartedSpace (EuclideanSpace ℝ (Fin X.dim)) X.bundle.E :=
  X.chartedSpace

instance (X : FramedFlatBundle I G) : IsManifold (𝓡 X.dim) ∞ X.bundle.E :=
  X.isManifold

variable {I G}

/-- The data `X` are **carried to** `Y`: an orientation-preserving diffeomorphism of the manifolds
carries the framing of `X` to that of `Y` and is covered by an equivariant diffeomorphism of the
bundles under which the connection of `Y` pulls back to that of `X`.  Over the identity of the
manifold these are the gauge transformations.

See more: ohtsuki-problems-invariants p.104
Convention: the framing is carried by the differential. -/
def FramedFlatBundle.IsCarriedTo (X Y : FramedFlatBundle I G) : Prop :=
  ∃ (φ : X.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier)
    (Φ : X.bundle.E ≃ₘ⟮𝓡 X.dim, 𝓡 Y.dim⟯ Y.bundle.E),
    X.manifold.orientation.Preserves Y.manifold.orientation φ ∧
    (∀ x v, Y.framing (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (X.framing x v)) ∧
    (∀ p, Y.bundle.proj (Φ p) = φ (X.bundle.proj p)) ∧
    (∀ (a : G) p, Φ (op a • p) = op a • Φ p) ∧
    ∀ p v, Y.form (Φ p) (mfderiv (𝓡 X.dim) (𝓡 Y.dim) Φ p v) = X.form p v

end Gauge

end
