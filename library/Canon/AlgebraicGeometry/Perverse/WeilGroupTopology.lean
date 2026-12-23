import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Mathlib.Topology.Order

namespace MonoidHom

open FiniteField

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] {G : Type*} [Group G] [TopologicalSpace G]

/-- The topology of the Weil group `W(X₀, x) = π₁(X₀, x) ×_{Gal(F̄/F_q)} W(F̄/F_q)`: the product
topology, `W(F̄/F_q) ≅ ℤ` being discrete. On `ρ.weilGroup ⊆ G` it is the coarsest topology finer
than the subspace topology of `G` and making Deligne's degree `ρ.weilDegree` continuous to the
discrete `ℤ`; so `π₁(X, x) = Ker ρ` is open and closed. A definition, not an instance: the
subspace topology that `ρ.weilGroup` inherits as a `Subgroup G` is in general not this one.
Not claimed: that `G` is the fundamental group of a scheme with its profinite topology (`G`, its
topology and `ρ` are parameters).
See more: Deligne, *La conjecture de Weil. II*.
Catalogue: rt-lem-topology-weil-group-scheme-product-topology-geometric-fundam. -/
@[instance_reducible]
noncomputable def weilTopology (ρ : G →* Gal(Ω/K)) : TopologicalSpace ρ.weilGroup :=
  (‹TopologicalSpace G›.induced Subtype.val) ⊓
    ((⊥ : TopologicalSpace (Multiplicative ℤ)).induced ρ.weilDegree)

end MonoidHom
