import Mathlib.Analysis.InnerProductSpace.PiL2


open Set
open scoped Topology

namespace Topology

/-- The upper half-space `H^n` of `ℝ^n`: the set of the points `(x_1, …, x_n)` whose last
coordinate `x_n` is nonnegative. The coordinates are indexed by `Fin n`, so that the last one has
index `n - 1`.

See more: standard textbooks
Convention: for `n = 0` there is no last coordinate and the set is the whole one-point space `ℝ^0`; the source takes `n` positive. -/
def upperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ x i}

structure IsTopologicalManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  t2Space : T2Space M
  exists_homeomorph : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- The space `M` is an `n`-manifold with boundary: it is Hausdorff and second countable, and
every point has an open neighbourhood homeomorphic to `ℝⁿ` or to the closed upper half-space
`Topology.upperHalfSpace n`.

See more: standard textbooks
Convention: for `n = 0` the half-space is the one-point space `ℝ⁰`, so the two alternatives coincide. -/
structure IsManifoldWithBoundary (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  t2Space : T2Space M
  secondCountableTopology : SecondCountableTopology M
  exists_homeomorph : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    (Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) ∨ Nonempty (U ≃ₜ upperHalfSpace n))

structure IsSecondCountableManifoldWithBoundary (n : ℕ) (M : Type*) [TopologicalSpace M] :
    Prop where
  t2Space : T2Space M
  secondCountableTopology : SecondCountableTopology M
  exists_homeomorph : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ V : Set (upperHalfSpace n), IsOpen V ∧
    Nonempty (U ≃ₜ V)

def manifoldInterior (n : ℕ) (M : Type*) [TopologicalSpace M] : Set M :=
  {x | ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))}

def manifoldBoundary (n : ℕ) (M : Type*) [TopologicalSpace M] : Set M :=
  (manifoldInterior n M)ᶜ

structure IsClosedManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  compactSpace : CompactSpace M
  isManifoldWithBoundary : IsManifoldWithBoundary n M
  boundary_eq_empty : manifoldBoundary n M = ∅

structure CollarNeighborhood (n : ℕ) (M : Type*) [TopologicalSpace M] where
  carrier : Set M
  isOpen_carrier : IsOpen carrier
  boundary_subset : manifoldBoundary n M ⊆ carrier
  homeomorph : carrier ≃ₜ manifoldBoundary n M × Ico (0 : ℝ) 1
  mem_boundary_iff : ∀ x : carrier, (x : M) ∈ manifoldBoundary n M ↔ ((homeomorph x).2 : ℝ) = 0

end Topology
