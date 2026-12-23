/-
The field theory axioms of Dijkgraaf–Witten theory, for a cocycle of three arguments.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.FiniteGauge.AmplitudeAdjoint
import Canon.Lemmas.FiniteGauge.ClosedAmplitude
import Canon.Lemmas.FiniteGauge.FieldTheory
import Canon.Lemmas.FiniteGauge.StateSpaceConj
import Canon.Lemmas.FiniteGauge.StateSpaceFinite
import Canon.Lemmas.FiniteGauge.StateSpaceTensorInner

/-!
# The field theory axioms in dimension three, for a cocycle of three arguments

The state spaces `FiniteGauge.StateSpace₃` of the closed oriented surfaces and the amplitudes
`FiniteGauge.IsAmplitude₃` of the oriented bordisms of dimension three, for a `3`-cocycle given
as a function of three arguments, form a symmetric monoidal functor with values in
finite-dimensional Hilbert spaces.  The functor is `FiniteGauge.dwTQFT`: a closed oriented
surface goes to its state space and the class of a bordism to its amplitude
`FiniteGauge.amplitude`, the one linear map which is an amplitude of the bordism
(`FiniteGauge.exists_isAmplitude`, `FiniteGauge.IsAmplitude₃.unique`).  The comparison
isomorphisms with the state spaces are identities.

* `FiniteGauge.dijkgraafWitten_isTQFT_three`: the statement.
-/

open CategoryTheory MonoidalCategory BordismB
open scoped ComplexConjugate TensorProduct

namespace FiniteGauge

/-- Dijkgraaf–Witten theory is a topological quantum field theory, for a `3`-cocycle `α` given
as a function of three arguments: the state spaces of the closed oriented surfaces are
finite-dimensional Hilbert spaces, that of the empty surface is a line and that of the surface
with the opposite orientation is the conjugate; the amplitudes form a symmetric monoidal
functor on the bordism category whose tensor comparison is isometric, the amplitude of the
reversed bordism is the adjoint, and a closed manifold acts by its Dijkgraaf–Witten
invariant. -/
theorem dijkgraafWitten_isTQFT_three {G : Type} [Group G] [Finite G] (α : G → G → G → Circle)
    (hα : groupCohomology.IsMulCocycle₃B α) :
    (∀ S : ClosedOrientedManifold 2, FiniteDimensional ℂ (StateSpace₃ α hα S) ∧
        ∃ c : InnerProductSpace.Core ℂ (StateSpace₃ α hα S), StateSpace₃.IsInner c.inner) ∧
      Module.finrank ℂ (StateSpace₃ α hα (𝟙_ (ClosedOrientedManifold 2))) = 1 ∧
      (∀ S : ClosedOrientedManifold 2,
        ∃ J : StateSpace₃ α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace₃ α hα S.reverse,
          ∀ (B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ)
            (B' : StateSpace₃ α hα S.reverse → StateSpace₃ α hα S.reverse → ℂ),
            StateSpace₃.IsInner B → StateSpace₃.IsInner B' →
              ∀ f g : StateSpace₃ α hα S, B' (J f) (J g) = conj (B f g)) ∧
      ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
        (e : ∀ S : ClosedOrientedManifold 2, Z.obj S ≃ₗ[ℂ] StateSpace₃ α hα S),
        (∀ {S S' : ClosedOrientedManifold 2} (W : BordismB S S'),
          IsAmplitude₃ α hα W
            ((e S').toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom ∘ₗ (e S).symm.toLinearMap)) ∧
        (∀ (S₁ S₂ : ClosedOrientedManifold 2) (B₁ : StateSpace₃ α hα S₁ → StateSpace₃ α hα S₁ → ℂ)
          (B₂ : StateSpace₃ α hα S₂ → StateSpace₃ α hα S₂ → ℂ)
          (B : StateSpace₃ α hα (S₁ ⊗ S₂) → StateSpace₃ α hα (S₁ ⊗ S₂) → ℂ),
          StateSpace₃.IsInner B₁ → StateSpace₃.IsInner B₂ → StateSpace₃.IsInner B →
            ∀ (u₁ v₁ : Z.obj S₁) (u₂ v₂ : Z.obj S₂),
              B (e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (u₁ ⊗ₜ[ℂ] u₂)))
                  (e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (v₁ ⊗ₜ[ℂ] v₂))) =
                B₁ (e S₁ u₁) (e S₁ v₁) * B₂ (e S₂ u₂) (e S₂ v₂)) ∧
        (∀ {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
          (B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ)
          (B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ),
          StateSpace₃.IsInner B → StateSpace₃.IsInner B' → ∀ (u : Z.obj S) (v : Z.obj S'),
            B' (e S' ((Z.map (Hom.mk W)).hom u)) (e S' v) =
              B (e S u) (e S ((Z.map (Hom.mk W.reverse)).hom v))) ∧
        ∀ M : BordismB (𝟙_ (ClosedOrientedManifold 2)) (𝟙_ (ClosedOrientedManifold 2)),
          (∃ z : ℂ, IsDijkgraafWittenInvariant₃ α hα M.orientation z) ∧
            ∀ z : ℂ, IsDijkgraafWittenInvariant₃ α hα M.orientation z →
              ∀ u : Z.obj (𝟙_ (ClosedOrientedManifold 2)), (Z.map (Hom.mk M)).hom u = z • u := by
  refine ⟨fun S => ⟨StateSpace₃.finiteDimensional S, StateSpace₃.exists_core_isInner S⟩, ?_,
    fun S => StateSpace₃.exists_conj_isInner S, dwTQFT α hα, fun S => LinearEquiv.refl ℂ _,
    ?_, ?_, ?_, ?_⟩
  · exact (LinearEquiv.finrank_eq (StateSpace₃.unitEquiv α hα)).symm.trans (Module.finrank_self ℂ)
  · intro S S' W
    exact isAmplitude_amplitude W
  · intro S₁ S₂ B₁ B₂ B h₁ h₂ h u₁ v₁ u₂ v₂
    exact h₁.tensorEquiv_tmul h₂ h u₁ v₁ u₂ v₂
  · intro S S' W B B' hB hB' u v
    exact (isAmplitude_amplitude W).adjoint (isAmplitude_amplitude W.reverse) hB hB' u v
  · intro M
    refine ⟨exists_isDijkgraafWittenInvariant M, fun z hz u => ?_⟩
    have h := (isAmplitude_amplitude (α := α) (hα := hα) M).eq_smul_id hz
    exact LinearMap.congr_fun h u

end FiniteGauge
