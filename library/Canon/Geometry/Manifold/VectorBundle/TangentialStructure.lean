/-
Tangential structures on smooth manifolds given by a vector bundle over a space.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `(X, E)`-structures on smooth manifolds

For a real vector bundle `E` of rank `n` over a space `X` and a smooth manifold `M` of dimension
`k`, `VectorBundle.TangentialStructure n k I M E` is the type of `(X, E)`-structures on `M`: a
continuous map `f : M → X` with an isomorphism of vector bundles over `M` from the sum of `TM`
and a trivial bundle of rank `n - k` onto the pullback `f*E`.
-/

open Bundle
open scoped Manifold ContDiff

namespace VectorBundle

/-- An `(X, E)`-structure on the smooth `k`-dimensional manifold `M`, for a real vector bundle
`E` of rank `n` over the space `X`: a continuous map `f : M → X` (`toContinuousMap`) and, over
every point `x` of `M`, a linear isomorphism `triv x` from `T_x M × ℝ^(n - k)` onto the fibre of
`E` at `f x`, such that these fit together to a homeomorphism from the total space of
`TM ⊕ (M × ℝ^(n - k))` onto the total space of the pullback `f*E`. For `n = k` the trivial
summand is zero and the structure is an isomorphism of `TM` with `f*E`. The manifold `M` is
modelled on `I`, so it may have boundary or corners.

See more: dsps-dualizable-tensor-categories p.91
See more: freed-teleman-gapped-boundary-3d p.34
See more: dsps-dualizable-tensor-categories p.91
See more: freed-teleman-gapped-boundary-3d p.34
Convention: `k ≤ n` is not assumed; if `n < k`, the summand is `ℝ^0` and a nonempty `M` has none. -/
structure TangentialStructure (n k : ℕ) {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] (E : X → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] where
  toContinuousMap : C(M, X)
  triv : ∀ x : M,
    (TangentSpace I x × EuclideanSpace ℝ (Fin (n - k))) ≃L[ℝ] E (toContinuousMap x)
  isHomeomorph_triv : IsHomeomorph fun v : TotalSpace
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
      ((TangentSpace I : M → Type _) ×ᵇ Bundle.Trivial M (EuclideanSpace ℝ (Fin (n - k)))) =>
    (⟨v.proj, triv v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) (toContinuousMap *ᵖ E))

end VectorBundle
