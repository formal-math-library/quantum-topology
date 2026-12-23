/-
The Cheeger–Chern–Simons invariant of boundary-unipotent representations.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Gauge.CheegerChernSimons.RelativeClass
import Canon.Lemmas.Covering.TransportCochain
import Canon.Manifold.FundamentalCycle

/-!
# The Cheeger–Chern–Simons invariant of a representation

A representation `ρ` of the fundamental group of a compact connected oriented three-manifold `M`
in a group `G` that takes the peripheral subgroups into conjugates of a subgroup `H` has a
classifying map `Bρ : (M, ∂M) → (BG, BH)`, and the image of the fundamental class `[M, ∂M]` in
`H₃(G, H; ℤ)` is the fundamental class of `ρ`. For `G = SL(n, ℂ)` and the group `N` of upper
unitriangular matrices the value of the Cheeger–Chern–Simons class on it is the
Cheeger–Chern–Simons invariant of the boundary-unipotent representation `ρ`, which is `i` times
its complex volume.

## Main definitions

* `Gauge.IsFundamentalClass o H ρ x`: the class `x` is the fundamental class of `ρ`.
* `Gauge.IsCheegerChernSimonsInvariant o ρ v`: the class `v` is the invariant of `ρ`.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The class `x` in `H₃(G, H; ℤ)` is the fundamental class `Bρ_*([M, ∂M])` of the representation
`ρ` of the fundamental group of `M` in `G`, for a classifying map `Bρ : (M, ∂M) → (BG, BH)`. The
map is given by a path transport `τ`, that is, by the transport of the flat bundle of `ρ` with a
point chosen in every fibre: the loops at `x₀` have the transports that `ρ` gives them, up to
conjugation, and the paths in `∂M` have transports in `H`. A singular simplex of `M` goes to the
tuple of the transports along its edges `01`, `12`, `23`, and a chain `z` that represents
`[M, ∂M]` to a chain that represents `x`. As products run the other way in Mathlib's fundamental
group, where the right factor is run through first, a loop has the transport `ρ` of its inverse. -/
def IsFundamentalClass (o : Manifold.Orientation (𝓡∂ 3) M) {G : Type} [Group G] (H : Subgroup G)
    {x₀ : M} (ρ : FundamentalGroup M x₀ →* G) (x : relativeGroupHomology H 3) : Prop :=
  ∃ (τ : PathTransport M G) (a : G) (z : AlgebraicTopology.singularChain M 3),
    (∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) → τ.toFun γ ∈ H) ∧
    (∀ γ : Path x₀ x₀, τ.toFun γ =
      a * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) * a⁻¹) ∧
    Manifold.IsFundamentalCycle o z ∧
    x = relativeGroupHomology.ofChain H 3 (z.mapDomain fun s i => τ.edgeValue s i.castSucc i.succ)

/-- The class `v` in `ℂ / 4π²ℤ` is the Cheeger–Chern–Simons invariant `ĉ(ρ) = i Vol_ℂ(ρ)` of
the boundary-unipotent representation `ρ` of the fundamental group of the compact connected
oriented three-manifold `M` in `SL(n, ℂ)`: it is the value of the Cheeger–Chern–Simons class
`ĉ : H₃(SL(n, ℂ), N; ℤ) → ℂ / 4π²ℤ` on the fundamental class `Bρ_*([M, ∂M])` of `ρ`.

See more: gtz-complex-volume-sl p.12 ; gtz-complex-volume-sl p.3
Convention: `ĉ` is extended to the relative homology by integrals over chains of `SL(n, ℂ)`, the bar resolution being mapped so that tuples in `N` go to chains in `N`; `M` is compact and connected; a representation that is not boundary-unipotent has no invariant. -/
def IsCheegerChernSimonsInvariant {n : ℕ} [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ)
    (v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) : Prop :=
  ∃ c x, IsCheegerChernSimonsClass c ∧
    IsFundamentalClass o (Ptolemy.unipotentSubgroup n) ρ x ∧ c x = v

end Gauge

end
