/-
The amplitude of an oriented bordism in the gauge theory with finite gauge group twisted by a
group cocycle, and the action of a homomorphism of the fundamental group.
-/
import Canon.Bordism.Ends
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.HolonomyTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The amplitude of a bordism in Dijkgraaf–Witten theory

Let `G` be a finite group, `d` a natural number and `α` a `(d + 1)`-cocycle of `G` with values
in the circle group.  The gauge theory with group `G` twisted by `α` gives every compact
oriented manifold `W` of dimension `d + 1`, read as a bordism from a closed manifold `S` to a
closed manifold `S'`, a linear map from the state space of `S` to the state space of `S'`: its
matrix elements are the sums, over the flat `G`-bundles on `W` with given restrictions to the
two ends, of the action of the bundle, the value of the pulled back cocycle `α` on the
fundamental class of `W`, each bundle counted with the inverse of the number of its
automorphisms.  On a closed connected manifold this sum is the Dijkgraaf–Witten invariant
`|G|⁻¹ ∑ ⟨γ^*α, [M]⟩` over the homomorphisms `γ` from the fundamental group to `G`, and on a
closed manifold it is the product of the invariants of the connected components.

## Main definitions

* `FiniteGauge.IsAmplitude α hα W Φ`: the linear map `Φ` between the state spaces of the ends is
  the amplitude of the bordism `W`.
* `FiniteGauge.holonomyAction α x γ w`: the action `⟨γ^*α, w⟩` of the flat bundle with holonomy
  `γ` at `x`, on a singular chain `w`.
* `FiniteGauge.IsDijkgraafWittenInvariant α hα o z`: the number `z` is the Dijkgraaf–Witten
  invariant of a closed oriented manifold.
-/

open AlgebraicTopology
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

open BordismB in
/-- The linear map `Φ` from the state space of `S` to the state space of `S'` is the
**amplitude** (the path integral) of the oriented bordism `W` of dimension `d + 1` from `S` to
`S'` in the gauge theory with finite gauge group `G` twisted by a circle-valued
`(d + 1)`-cocycle `α`: for every state `f` of `S` and every path transport `τ'` on `S'`,

`(Φ f) τ' y' = ∑ ⟨ρ^*α, w⟩ * f (ρ restricted to S) y / #Aut ρ`,

the sum over the flat `G`-bundles on `W` whose restriction to the outgoing end is `τ'`, each
with the inverse of the number of its automorphisms as mass.  In detail: the sum is over the
classes of the path transports `ρ` on `W` with restriction `τ'` along the inclusion of `S'`,
under the gauge transformations that are `1` on the outgoing end, and `#Aut ρ` is the number of
such gauge transformations which leave `ρ` unchanged; `⟨ρ^*α, w⟩`, the action of `ρ`, is the
product over the simplices of the chain `w` of `α` of the transports of `ρ` along the edges
`01`, `12`, …, `d (d + 1)`, with the coefficients as exponents; and `w`, `y`, `y'` are any
fundamental cycles of `W`, `S`, `S'` with `∂w = y' - y`, the cycle `y'` being carried to the
outgoing end of `W` and `y` to the incoming end by the inclusions of the ends.  So a state is
pulled back to the bundles on `W`, multiplied by the action, and integrated over the bundles
with a given restriction to the outgoing end.  For a closed manifold `W`, a bordism between
empty manifolds, the sum is the partition function `∑ ⟨ρ^*α, w⟩ / #Aut ρ` over the classes of
flat bundles.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.6
See more: freed-quinn-finite-gauge-group p.40
Convention: the linear map from incoming to outgoing states that gluing makes of the source's boundary value, and that value if the incoming end is empty; `∂w = y' - y`, outgoing minus incoming. -/
def IsAmplitude [Finite G] {d : ℕ} (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {S S' : ClosedOrientedManifold d} (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') : Prop :=
  ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (y' : singularChain S'.carrier d),
    Manifold.IsFundamentalCycle W.orientation w → Manifold.IsFundamentalCycle S.orientation y →
    Manifold.IsFundamentalCycle S'.orientation y' →
    singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y →
    Φ f τ' y' =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y

/-- The action `⟨γ^*α, w⟩` of a homomorphism `γ` from the fundamental group of `X` at `x` to
the group `G`, for a function `α` of `n` elements of `G` with values in the circle group (an
`n`-cocycle), on a singular `n`-chain `w` of `X`: the product, over the simplices of `w` with
the coefficients as exponents, of `α` of the transports along the edges `01`, `12`, …,
`(n - 1) n`, for a path transport `τ` on `X` whose holonomy at `x` is `γ`; this means that `γ`
sends the class of a loop `p` at `x` to the inverse of the transport of `p`.  Such a path
transport exists for every `γ` (`FiniteGauge.exists_pathTransport_holonomy`), and the definition
takes one. -/
def holonomyAction {n : ℕ} (α : (Fin n → G) → Circle) {X : Type} [TopologicalSpace X] (x : X)
    (γ : FundamentalGroup X x →* G) (w : singularChain X n) : Circle :=
  chainPhase ((exists_pathTransport_holonomy x γ).choose.cochain α) w

/-- The complex number `z` is the **Dijkgraaf–Witten invariant** of the closed oriented
manifold `M` of dimension `n`, with orientation `o`, for the finite group `G` and the
circle-valued `n`-cocycle `α` of `G`.  For a connected manifold,

`z = |G|⁻¹ ∑ ⟨γ^*α, [M]⟩`,

the sum over the homomorphisms `γ` from the fundamental group of `M` to `G`; in general `z` is
the product of these numbers over the connected components of `M`, and it is `1` for the empty
manifold.  Here `⟨γ^*α, [M]⟩` is the value on the fundamental class of the pull-back of `α`
along a classifying map of the flat `G`-bundle with holonomy `γ`: for a base point `x` and a
fundamental cycle `w` without boundary, it is the product, over the simplices of `w` with the
coefficients as exponents, of `α` of the transports along the edges `01`, `12`, …,
`(n - 1) n`, for a path transport on `M` whose holonomy at `x` is `γ`, the homomorphism which
sends the class of a loop to the inverse of its transport.  In the definition every connected
component `c` has a base point `x c` and a cycle `w c` carried by the component, and the sum of
these cycles is a fundamental cycle of `M`.  As `α` is a cocycle, the phase is the same for all
such path transports.  Only closed manifolds have such a number: a finite chain is a fundamental
cycle only of a compact manifold, and a fundamental cycle relative to a boundary with a point is
never a cycle, so no `z` qualifies for a manifold with non-empty boundary.

See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.31
See more: freed-quinn-finite-gauge-group p.11
Convention: a relation, for base points and cycles in the components; the holonomy is the inverse of the transport of a loop; `|G|⁻¹` is `0` for an infinite group, a sum `0` and a product `1` if infinitely many terms count: not so for finite `G`, compact `M`. -/
def IsDijkgraafWittenInvariant {n : ℕ} (α : (Fin n → G) → Circle)
    (_hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : ℂ) : Prop :=
  ∃ (x : ConnectedComponents M → M) (w : ConnectedComponents M → singularChain M n),
    (∀ c, ConnectedComponents.mk (x c) = c) ∧
    (∀ c, w c ∈ singularChainsIn M (connectedComponent (x c)) n) ∧
    (∀ c, singularChainBoundary M n (w c) = 0) ∧
    Manifold.IsFundamentalCycle o (∑ᶠ c, w c) ∧
    z = ∏ᶠ c, (Nat.card G : ℂ)⁻¹ *
      ∑ᶠ γ : FundamentalGroup M (x c) →* G, (holonomyAction α (x c) γ (w c) : ℂ)

end FiniteGauge
