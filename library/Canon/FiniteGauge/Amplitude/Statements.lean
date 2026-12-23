/-
Dijkgraaf–Witten theory is a topological quantum field theory.
-/
import Canon.Bordism.InducedMap
import Canon.Bordism.Reverse
import Canon.Bordism.TQFT
import Canon.Bordism.Tensor
import Canon.FiniteGauge.Amplitude
import Canon.FiniteGauge.MatrixElement
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Dijkgraaf–Witten theory is a topological quantum field theory

The state spaces and the amplitudes of the gauge theory with finite gauge group twisted by a
group `3`-cocycle form a symmetric monoidal functor on the category of closed oriented surfaces
and oriented bordisms of dimension three, with values in finite-dimensional Hilbert spaces.  On
a connected surface with a base point the state space consists of twisted class functions of
the homomorphisms from the fundamental group to the gauge group, and the amplitude of a bordism
is given by its matrix elements between such homomorphisms.
-/

open CategoryTheory MonoidalCategory BordismB
open scoped ComplexConjugate TensorProduct InnerProductSpace Manifold ContDiff

namespace FiniteGauge

/-- **Dijkgraaf–Witten theory is a topological quantum field theory** (Dijkgraaf–Witten,
Section 6.3; Freed–Quinn, Theorem 2.13).  Let `G` be a finite group and `α` a `3`-cocycle of `G`
with values in the circle group.

Every closed oriented surface `S` has a fundamental cycle, and its state space is a
finite-dimensional Hilbert space whose inner product is the hermitian form of the theory.  The
state space of the empty surface has dimension one.  The state space of the surface with the
opposite orientation is the conjugate one, by the map that conjugates the values of a state and
negates the fundamental cycle; this map is antiunitary.

There is a symmetric monoidal functor `Z` from the category of closed oriented surfaces and
classes of oriented bordisms of dimension three to the complex vector spaces, with linear
isomorphisms `e S` from `Z S` to the state space of `S`, such that:

* for every bordism `W` from `S` to `S'` the map `Z W`, read through `e`, is the amplitude of
  `W`, and the amplitude of the bordism with the opposite orientation, from `S'` to `S`, is its
  adjoint.  As `Z` is a monoidal functor, amplitudes compose under gluing, the cylinder has the
  identity, disjoint unions go to tensor products and the empty surface to `ℂ`; as it is
  defined on classes, they do not change under diffeomorphisms that fix the ends;
* for a connected surface `S` with a base point `x` and a fundamental cycle `y` there are flat
  bundles `τ γ` with points chosen in their fibres, one with each holonomy
  `γ : π₁(S, x) → G`, and phases `c g γ`, such that evaluation at them identifies the state
  space with the functions `φ` of the homomorphisms with `φ (g γ g⁻¹) = c g γ φ γ`, with the
  inner product `|G|⁻¹ ∑ conj φ φ'`.  In these terms the amplitude of every bordism from `S` to
  `S'` is given by its matrix elements: the value of the image of `u` at a flat bundle `τ'` on
  `S'` is `|G|⁻¹ ∑_γ Φ(γ, τ') u(γ)`, where `Φ(γ, τ')` is the sum of the phases of the flat
  bundles on the bordism which restrict to `τ γ` and to `τ'`;
* orientation-preserving diffeomorphisms of surfaces act by isometries;
* the state space of a disjoint union is the tensor product of the state spaces, as a Hilbert
  space;
* a closed manifold `M` has a Dijkgraaf–Witten invariant and acts by it: by
  `|G|⁻¹ ∑ ⟨γ^*α, [M]⟩`, the sum over the homomorphisms from the fundamental group of `M` to
  `G`, if `M` is connected, and by the product over the components in general.

That the identification `μ` takes a tensor of two states to their product state isn't stated; it's
natural, coherent and isometric.

Catalogue: qt-prop-the-dijkgraaf-witten-assignment-satisfies-the-tqft-axioms
Convention: we take Freed–Quinn's normalisation in based form: (φ,ψ) = |G|⁻¹∑_γ φ̄ψ, (Φu)(γ') = |G|⁻¹∑_γ Φ(γ,γ')u(γ), Φ(γ,γ') the phase sum over bundles restricting to γ, γ', mass 1/#Aut rel ends; Hilbert spaces: vector spaces with these products.
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology [statement]; Wakui (1992), On Dijkgraaf-Witten invariant for 3-manifolds [proof with triangulations]; Freed, Quinn (1993), Chern-Simons theory with finite gauge group [proof with path integrals]. -/
theorem dijkgraafWitten_isTQFT {G : Type} [Group G] [Finite G] (α : (Fin 3 → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    (∀ S : ClosedOrientedManifold 2, Nonempty (FundamentalCycle S) ∧
        FiniteDimensional ℂ (StateSpace α hα S) ∧
        StateSpace.IsInner fun f g : StateSpace α hα S => ⟪f, g⟫_ℂ) ∧
      Module.finrank ℂ (StateSpace α hα (𝟙_ (ClosedOrientedManifold 2))) = 1 ∧
      (∀ S : ClosedOrientedManifold 2,
        ∃ J : StateSpace α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace α hα S.reverse,
          (∀ (f : StateSpace α hα S) (τ : PathTransport S.carrier G) (y : FundamentalCycle S)
              (y' : FundamentalCycle S.reverse), y'.chain = -y.chain →
            StateSpace.value (S := S.reverse) τ y' (J f) = conj (StateSpace.value τ y f)) ∧
          ∀ f g : StateSpace α hα S, ⟪J f, J g⟫_ℂ = conj ⟪f, g⟫_ℂ) ∧
      ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
        (e : ∀ S : ClosedOrientedManifold 2, Z.obj S ≃ₗ[ℂ] StateSpace α hα S),
        (∀ {S S' : ClosedOrientedManifold 2} (W : BordismB S S'),
          IsAmplitude α hα W
              ((e S').toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom ∘ₗ (e S).symm.toLinearMap) ∧
            ∀ (u : Z.obj S) (v : Z.obj S'), ⟪e S' ((Z.map (Hom.mk W)).hom u), e S' v⟫_ℂ =
              ⟪e S u, e S ((Z.map (Hom.mk W.reverse)).hom v)⟫_ℂ) ∧
        (∀ (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (x : S.carrier)
            (y : FundamentalCycle S),
          ∃ (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
            (c : G → (FundamentalGroup S.carrier x →* G) → Circle),
            (∀ γ (p : Path x x),
              γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
                ((τ γ).toFun p)⁻¹) ∧
            (∀ φ : (FundamentalGroup S.carrier x →* G) → ℂ,
              (∀ g γ, φ ((MulAut.conj g).toMonoidHom.comp γ) = c g γ * φ γ) ↔
                ∃ f : StateSpace α hα S, ∀ γ, StateSpace.value (τ γ) y f = φ γ) ∧
            (∀ f g : StateSpace α hα S, ⟪f, g⟫_ℂ = (Nat.card G : ℂ)⁻¹ *
              ∑ᶠ γ, conj (StateSpace.value (τ γ) y f) * StateSpace.value (τ γ) y g) ∧
            ∀ {S' : ClosedOrientedManifold 2} (W : BordismB S S') (y' : FundamentalCycle S'),
              Nonempty (W.FundamentalChain y y') ∧
                ∀ (w : W.FundamentalChain y y') u τ',
                  StateSpace.value τ' y' (e S' ((Z.map (Hom.mk W)).hom u)) =
                    (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ, matrixElement α hα w (τ γ) τ' *
                      StateSpace.value (τ γ) y (e S u)) ∧
        (∀ {S S' : ClosedOrientedManifold 2} (h : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
            (hh : S.orientation.Preserves S'.orientation h) (u v : Z.obj S),
          ⟪e S' (Z.inducedMap h hh u), e S' (Z.inducedMap h hh v)⟫_ℂ = ⟪e S u, e S v⟫_ℂ) ∧
        (∀ (S₁ S₂ : ClosedOrientedManifold 2) (u₁ v₁ : Z.obj S₁) (u₂ v₂ : Z.obj S₂),
          ⟪e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (u₁ ⊗ₜ[ℂ] u₂)),
              e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (v₁ ⊗ₜ[ℂ] v₂))⟫_ℂ =
            ⟪e S₁ u₁, e S₁ v₁⟫_ℂ * ⟪e S₂ u₂, e S₂ v₂⟫_ℂ) ∧
        ∀ M : BordismB (𝟙_ (ClosedOrientedManifold 2)) (𝟙_ (ClosedOrientedManifold 2)),
          (∃ z : ℂ, IsDijkgraafWittenInvariant α hα M.orientation z) ∧
            ∀ z : ℂ, IsDijkgraafWittenInvariant α hα M.orientation z →
              ∀ u : Z.obj (𝟙_ (ClosedOrientedManifold 2)), (Z.map (Hom.mk M)).hom u = z • u :=
  sorry

end FiniteGauge
