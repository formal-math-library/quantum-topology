/-
The reduced phase space of Chern–Simons theory on a surface.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The reduced phase space of Chern–Simons theory

In Chern–Simons theory with gauge group `G` on `Σ × ℝ`, the constraint of the temporal gauge
leaves the flat connections on the surface `Σ`, up to gauge transformations.  A flat connection
is given by its monodromies along the loops of `Σ`, so the phase space is the space of
homomorphisms from the fundamental group of `Σ` to `G`, up to conjugation by elements of `G`.

## Main definitions

* `ChernSimons.ReducedPhaseSpace S x₀ G`: the topological space of the homomorphisms from the
  fundamental group of `S` at `x₀` to `G`, up to conjugation.
* `ChernSimons.ReducedPhaseSpace.mk ρ`: the point given by a homomorphism `ρ`.
-/

namespace ChernSimons

universe u v

/-- The **reduced phase space** `V_Σ = Hom(π₁(Σ), G) / G` of Chern–Simons theory with gauge
group `G` on a surface: the space of the flat connections on the surface up to gauge
transformations.  A flat connection is recorded by its monodromy, a homomorphism `ρ` from the
fundamental group of `S` at `x₀` to `G`; two homomorphisms give the same point when one is the
conjugate of the other by an element `g` of `G`, the same `g` for all loops.  The homomorphisms
carry the topology of pointwise convergence, the coarsest one in which the monodromy along each
loop is a continuous function of the homomorphism, and the phase space is their quotient.

See more: alekseev-grosse-schomerus-i p.3
See more: gukov-a-polynomial p.11
Convention: stated for every topological space `S` with a base point `x₀`, where the source has a closed oriented surface, and for every group `G` with a topology, where the source has a Lie group; along a path the phase spaces at two base points are homeomorphic. -/
noncomputable def ReducedPhaseSpace (S : Type u) [TopologicalSpace S] (x₀ : S) (G : Type v)
    [Group G] [TopologicalSpace G] : TopCat.{max u v} :=
  @TopCat.of (Quot fun ρ σ : FundamentalGroup S x₀ →* G => ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹)
    (TopologicalSpace.coinduced (Quot.mk _)
      (TopologicalSpace.induced
        (fun (ρ : FundamentalGroup S x₀ →* G) (γ : FundamentalGroup S x₀) => ρ γ)
        Pi.topologicalSpace))

/-- The point of the phase space given by a homomorphism `ρ` from the fundamental group to the
gauge group: the gauge class of the flat connections with monodromy `ρ`. -/
def ReducedPhaseSpace.mk {S : Type u} [TopologicalSpace S] {x₀ : S} {G : Type v} [Group G]
    [TopologicalSpace G] (ρ : FundamentalGroup S x₀ →* G) : ReducedPhaseSpace S x₀ G :=
  Quot.mk _ ρ

end ChernSimons
