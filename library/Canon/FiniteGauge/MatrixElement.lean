/-
The matrix element of a bordism between flat bundles on its two ends, in gauge theory with a
finite gauge group twisted by a group cocycle.
-/
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Matrix elements in Dijkgraaf–Witten theory

Let `G` be a finite group and `α` a `(d + 1)`-cocycle of `G` with values in the circle group.  A
compact oriented manifold `W` of dimension `d + 1`, read as a bordism from `S` to `S'`, has one
number for every flat bundle on `S` and every flat bundle on `S'`, each with a point chosen in
every fibre: the path integral over the bundles on `W` with these boundary values.

## Main definitions

* `FiniteGauge.StateSpace.value τ y`: the value of a state at a path transport `τ` and a
  fundamental cycle `y`.
* `FiniteGauge.matrixElement α hα w τ τ'`: this number, for the path transports `τ`, `τ'` and a
  fundamental chain `w` of the bordism.
-/

open AlgebraicTopology

noncomputable section

namespace FiniteGauge

open BordismB in
/-- The **value of a state** at a flat bundle with a point chosen in every fibre, given by its
path transport `τ`, and at a fundamental cycle `y`: the linear functional `f ↦ f τ y` on the
state space.  A state is an invariant section of the hermitian line bundle on the flat bundles;
the choice of points and the cycle trivialise the line of the bundle, and this is the number
that the section becomes there.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.8
Convention: the element of the line of a bundle is given by its number in the trivialisation of a choice of points and a fundamental cycle. -/
def StateSpace.value {G : Type*} [Group G] [Finite G] {d : ℕ}
    {α : (Fin (d + 1) → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {S : ClosedOrientedManifold d} (τ : PathTransport S.carrier G) (y : FundamentalCycle S) :
    StateSpace α hα S →ₗ[ℂ] ℂ where
  toFun f := f τ y.chain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open BordismB in
/-- The **matrix element** of a bordism `W` of dimension `d + 1` from `S` to `S'` between the
flat `G`-bundle `τ` on `S` and the flat `G`-bundle `τ'` on `S'`, both given by path transports,
in the theory twisted by the cocycle `α`: the value of the path integral at the boundary value
`(τ, τ')`,

`∑ ⟨ρ^*α, w⟩ / #Aut ρ`.

The sum is over the path transports `ρ` on `W` that restrict to `τ` and to `τ'` along the
inclusions of the two ends, up to the gauge transformations equal to `1` on both ends, and
`#Aut ρ` counts the gauge transformations of this kind that fix `ρ`; so it is `1` when every
component of `W` meets the boundary.  The phase `⟨ρ^*α, w⟩` is the value of the pulled back
cocycle on the fundamental chain `w`, whose boundary is the cycle `y'` of the outgoing end minus
the cycle `y` of the incoming end.  The number depends on `w` only through `y` and `y'`.  For a
closed `W` it is the partition function.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.9
Convention: the boundary is the outgoing end and the reversed incoming end; the element of the line of the boundary value is given by its value at the points that the two path transports choose and at the cycles `y`, `y'`; isomorphisms of bundles are trivial on both ends. -/
def matrixElement {G : Type*} [Group G] [Finite G] {d : ℕ} (α : (Fin (d + 1) → G) → Circle)
    (_hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {S S' : ClosedOrientedManifold d} {W : BordismB S S'} {y : FundamentalCycle S}
    {y' : FundamentalCycle S'} (w : W.FundamentalChain y y') (τ : PathTransport S.carrier G)
    (τ' : PathTransport S'.carrier G) : ℂ :=
  bundleIntegral (Set.range W.inEnd ∪ Set.range W.outEnd)
    {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'}
    fun ρ => (chainPhase (ρ.cochain α) w.chain : ℂ)

end FiniteGauge
