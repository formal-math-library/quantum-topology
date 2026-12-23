/-
The amplitude of a bordism between surfaces and the Dijkgraaf–Witten invariant for a group
3-cocycle written as a function of three arguments, and their identification with the notions
of dimension three.
-/
import Canon.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.StateSpaceThree

/-!
# Amplitudes of bordisms between surfaces, for a cocycle of three arguments

The amplitude `FiniteGauge.IsAmplitude` and the invariant
`FiniteGauge.IsDijkgraafWittenInvariant` are defined in every dimension, for a cocycle given as
a function of tuples of group elements.  The lemmas on the field theory in dimension three work
with a `3`-cocycle given as a function of three arguments and with the cochain
`PathTransport.cochain₃`.  This file has the amplitude and the invariant in that form, and
shows that the general notions for a cocycle `α` on triples are these for the function
`fun a b c => α ![a, b, c]`.

## Main definitions

* `FiniteGauge.IsAmplitude₃ α hα W Φ`: the linear map `Φ` between the state spaces
  `FiniteGauge.StateSpace₃` of the ends is the amplitude of the bordism `W`.
* `FiniteGauge.holonomyAction₃ α x γ w`: the action of the flat bundle with holonomy `γ`.
* `FiniteGauge.IsDijkgraafWittenInvariant₃ α hα o z`: the Dijkgraaf–Witten invariant of a
  closed oriented `3`-manifold.

## Main results

* `FiniteGauge.isAmplitude_iff_isAmplitude_three`,
  `FiniteGauge.holonomyAction_three`,
  `FiniteGauge.isDijkgraafWittenInvariant_iff_three`: the comparison with the general notions.
-/

open AlgebraicTopology
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

open BordismB in
/-- The linear map `Φ` from the state space of the surface `S` to that of `S'`, for a function
`α` of three group elements, is the amplitude of the oriented bordism `W` from `S` to `S'`: for
every state `f` of `S`, every path transport `τ'` on `S'` and all fundamental cycles `w`, `y`,
`y'` of `W`, `S`, `S'` with `∂w = y' - y`, the value `(Φ f) τ' y'` is the integral of
`⟨ρ.cochain₃ α, w⟩ * f (ρ restricted to S) y` over the flat bundles `ρ` on `W` whose
restriction to the outgoing end is `τ'`. -/
def IsAmplitude₃ (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α)
    {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    (Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S') : Prop :=
  ∀ (f : StateSpace₃ α hα S) (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier 3)
    (y : singularChain S.carrier 2) (y' : singularChain S'.carrier 2),
    Manifold.IsFundamentalCycle W.orientation w → Manifold.IsFundamentalCycle S.orientation y →
    Manifold.IsFundamentalCycle S'.orientation y' →
    singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y →
    Φ f τ' y' =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} fun ρ =>
        (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y

/-- The action `⟨γ^*α, w⟩` of a homomorphism `γ` from the fundamental group of `X` at `x` to
the group `G`, for a function `α` of three elements of `G` with values in the circle group, on
a singular `3`-chain `w` of `X`: the value on `w` of the cochain `PathTransport.cochain₃` of a
path transport on `X` whose holonomy at `x` is `γ`, the one that `FiniteGauge.holonomyAction`
takes. -/
def holonomyAction₃ (α : G → G → G → Circle) {X : Type} [TopologicalSpace X] (x : X)
    (γ : FundamentalGroup X x →* G) (w : singularChain X 3) : Circle :=
  chainPhase ((exists_pathTransport_holonomy x γ).choose.cochain₃ α) w

/-- The complex number `z` is the Dijkgraaf–Witten invariant of the closed oriented
`3`-manifold `M`, with orientation `o`, for the group `G` and the function `α` of three group
elements: the product over the connected components of `M` of the numbers
`|G|⁻¹ ∑ ⟨γ^*α, w⟩`, the sums being over the homomorphisms `γ` from the fundamental group of
the component to `G`, for base points and cycles in the components whose sum is a fundamental
cycle of `M`. -/
def IsDijkgraafWittenInvariant₃ (α : G → G → G → Circle)
    (_hα : groupCohomology.IsMulCocycle₃B α) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (z : ℂ) : Prop :=
  ∃ (x : ConnectedComponents M → M) (w : ConnectedComponents M → singularChain M 3),
    (∀ c, ConnectedComponents.mk (x c) = c) ∧
    (∀ c, w c ∈ singularChainsIn M (connectedComponent (x c)) 3) ∧
    (∀ c, singularChainBoundary M 3 (w c) = 0) ∧
    Manifold.IsFundamentalCycle o (∑ᶠ c, w c) ∧
    z = ∏ᶠ c, (Nat.card G : ℂ)⁻¹ *
      ∑ᶠ γ : FundamentalGroup M (x c) →* G, (holonomyAction₃ α (x c) γ (w c) : ℂ)

open BordismB in
/-- A linear map between the state spaces of two surfaces, for a cocycle `α` of degree three on
triples of group elements, is the amplitude of a bordism exactly when the map that it induces
between the state spaces for the function `fun a b c => α ![a, b, c]` of three arguments is. -/
theorem isAmplitude_iff_isAmplitude_three [Finite G] {α : (Fin 3 → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    IsAmplitude α hα W Φ ↔
      IsAmplitude₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B W
        ((StateSpace.equivThree hα S').toLinearMap ∘ₗ Φ ∘ₗ
          (StateSpace.equivThree hα S).symm.toLinearMap) := by
  constructor
  · intro h f τ' w y y' hw hy hy' hb
    have := h ((StateSpace.equivThree hα S).symm f) τ' w y y' hw hy hy' hb
    simp only [PathTransport.cochain_three] at this
    exact this
  · intro h f τ' w y y' hw hy hy' hb
    have := h (StateSpace.equivThree hα S f) τ' w y y' hw hy hy' hb
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply] at this
    simp only [PathTransport.cochain_three]
    exact this

namespace StateSpace

open BordismB

variable [Finite G] {α : (Fin 3 → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' S'' : ClosedOrientedManifold 2}

/-- The linear maps between the state spaces of two surfaces, for a cocycle `α` of degree three
on triples of group elements, are the linear maps between the state spaces for the function
`fun a b c => α ![a, b, c]` of three arguments: a map is carried along the identifications
`FiniteGauge.StateSpace.equivThree` of its source and its target. -/
def mapEquivThree (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S S' : ClosedOrientedManifold 2) :
    (StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') ≃ₗ[ℂ]
      (StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S →ₗ[ℂ]
        StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S') :=
  (equivThree hα S).arrowCongr (equivThree hα S')

/-- The values of a linear map carried to the state spaces for the function of three
arguments. -/
theorem mapEquivThree_apply (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S')
    (f : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S) :
    mapEquivThree hα S S' Φ f = equivThree hα S' (Φ ((equivThree hα S).symm f)) :=
  rfl

/-- The values of a linear map carried back from the state spaces for the function of three
arguments. -/
theorem mapEquivThree_symm_apply
    (Ψ : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S →ₗ[ℂ]
      StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S')
    (f : StateSpace α hα S) :
    (mapEquivThree hα S S').symm Ψ f = (equivThree hα S').symm (Ψ (equivThree hα S f)) :=
  rfl

/-- The identity is carried to the identity. -/
@[simp]
theorem mapEquivThree_id : mapEquivThree hα S S LinearMap.id = LinearMap.id :=
  LinearMap.ext fun f => (equivThree hα S).apply_symm_apply f

/-- A composite is carried to the composite. -/
theorem mapEquivThree_comp (Φ₂ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S'')
    (Φ₁ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    mapEquivThree hα S S'' (Φ₂ ∘ₗ Φ₁) =
      mapEquivThree hα S' S'' Φ₂ ∘ₗ mapEquivThree hα S S' Φ₁ :=
  LinearMap.ext fun f => by
    simp only [mapEquivThree_apply, LinearMap.comp_apply, LinearEquiv.symm_apply_apply]

/-- A linear map is carried to the identity exactly when it is the identity. -/
theorem mapEquivThree_eq_id_iff (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S) :
    mapEquivThree hα S S Φ = LinearMap.id ↔ Φ = LinearMap.id := by
  rw [← mapEquivThree_id (hα := hα), (mapEquivThree hα S S).injective.eq_iff]

/-- A linear map is carried to a multiple of the identity exactly when it is that multiple of
the identity. -/
theorem mapEquivThree_eq_smul_id_iff (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S) (c : ℂ) :
    mapEquivThree hα S S Φ = c • LinearMap.id ↔ Φ = c • LinearMap.id := by
  rw [← mapEquivThree_id (hα := hα), ← map_smul, (mapEquivThree hα S S).injective.eq_iff]

end StateSpace

open BordismB in
/-- A linear map between the state spaces of two surfaces, for a cocycle `α` of degree three on
triples of group elements, is the amplitude of a bordism exactly when the map that it is
carried to by `FiniteGauge.StateSpace.mapEquivThree` is the amplitude for the function
`fun a b c => α ![a, b, c]` of three arguments. -/
theorem isAmplitude_iff_mapEquivThree [Finite G] {α : (Fin 3 → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    IsAmplitude α hα W Φ ↔
      IsAmplitude₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B W
        (StateSpace.mapEquivThree hα S S' Φ) :=
  isAmplitude_iff_isAmplitude_three W Φ

open BordismB in
/-- A linear map between the state spaces of two surfaces for the function
`fun a b c => α ![a, b, c]` of three arguments is the amplitude of a bordism exactly when the
map that it gives between the state spaces for the cocycle `α` on triples is. -/
theorem isAmplitude_three_iff_symm [Finite G] {α : (Fin 3 → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    (Ψ : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S →ₗ[ℂ]
      StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S') :
    IsAmplitude₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B W Ψ ↔
      IsAmplitude α hα W ((StateSpace.mapEquivThree hα S S').symm Ψ) := by
  rw [isAmplitude_iff_mapEquivThree, LinearEquiv.apply_symm_apply]

omit [Group G] in
/-- A function of triples of group elements is the function `fun g => α ![g 0, g 1, g 2]`. -/
theorem tuple_three_eta {A : Type*} (α : (Fin 3 → G) → A) :
    (fun g : Fin 3 → G => α ![g 0, g 1, g 2]) = α := by
  funext g
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The action of a homomorphism of the fundamental group for a function `α` of triples of
group elements is its action for the function `fun a b c => α ![a, b, c]` of three
arguments. -/
theorem holonomyAction_three (α : (Fin 3 → G) → Circle) {X : Type} [TopologicalSpace X] (x : X)
    (γ : FundamentalGroup X x →* G) (w : singularChain X 3) :
    holonomyAction α x γ w = holonomyAction₃ (fun a b c => α ![a, b, c]) x γ w := by
  simp only [holonomyAction, holonomyAction₃, PathTransport.cochain_three]

/-- The Dijkgraaf–Witten invariants of a closed oriented `3`-manifold for a cocycle `α` of
degree three on triples of group elements are its invariants for the function
`fun a b c => α ![a, b, c]` of three arguments. -/
theorem isDijkgraafWittenInvariant_iff_three {α : (Fin 3 → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα o z ↔
      IsDijkgraafWittenInvariant₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B o z := by
  simp only [IsDijkgraafWittenInvariant, IsDijkgraafWittenInvariant₃, holonomyAction_three]

end FiniteGauge
