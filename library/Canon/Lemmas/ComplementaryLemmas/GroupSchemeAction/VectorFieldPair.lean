/-
Harish-Chandra pairs of vector fields.
-/
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.Derivations
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.AlgebraAction
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Conjugation
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Harish-Chandra pairs of vector fields

Let an affine group `K` act algebraically on an affine scheme `Z`, and let a Lie algebra `𝔩` act
faithfully on `Z` by vector fields.  Suppose that `K` acts on `𝔩` so that this is equivariant, and
that the Lie algebra of `K` embeds into `𝔩` so that its vector fields are the derivative of the
action of `K`.  Then `(𝔩, K)` is a Harish-Chandra pair.  The Lie algebra `𝔩` may have infinite
dimension.
-/

noncomputable section

open HopfAlgebra LieAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k l K A : Type*} [Field k] [LieRing l] [LieAlgebra k l] [Group K] [CommRing A]
  [Algebra k A] {S : RegularFunctions k K} {σ : K →* (A ≃ₐ[k] A)}
  {a : PointDerivation k S.Ring → Module.End k A}
  (h : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ) a)
  {α : l →ₗ⁅k⁆ Derivation k A A} (hα : Function.Injective α)
  {ι : PointDerivation k S.Ring →ₗ⁅k⁆ l} (hι : Function.Injective ι)
  (hαι : ∀ ξ, (α (ι ξ) : A →ₗ[k] A) = a ξ)
  {Ad : Representation k K l} (hAd : ∀ x v, α (Ad x v) = derivationRepresentation σ x (α v))

include h hα hι hαι hAd

/-- A Lie algebra of vector fields on a scheme with an action of `K`, as a Harish-Chandra pair. -/
def vectorFieldPair : HarishChandraPair k l K where
  regular := S
  Ad := Ad.toHomUnits
  map_lie x v w := hα <| by
    change α (Ad x ⁅v, w⁆) = α ⁅Ad x v, Ad x w⁆
    rw [hAd, LieHom.map_lie, derivationRepresentation_lie, LieHom.map_lie, hAd, hAd]
  lieAlgebra := ι.range
  lieEquiv := LieEquiv.ofInjective ι hι
  lieEquiv_adjoint x ξ := hα <| Derivation.ext fun f ↦ by
    have e := h.apply_derivative x ξ ((σ x).symm f)
    rw [← hαι, ← hαι] at e
    change α (ι _) f = α (Ad x (ι ξ)) f
    rw [hAd, derivationRepresentation_apply]
    exact (congrArg _ ((σ x).apply_symm_apply f).symm).trans e.symm
  exists_hasDerivative v hv := by
    obtain ⟨f, hf⟩ := not_forall.1 fun e ↦ (map_ne_zero_iff α hα).2 hv (Derivation.ext e)
    obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 hf)
    refine ⟨{ toFun w := ℓ (α w f), map_add' w w' := by simp, map_smul' c w := by simp }, hℓ,
      fun w ↦ ?_⟩
    obtain ⟨g, hg, hg'⟩ := h.hasDerivative_linHom h f ℓ (α w)
    refine ⟨g, fun x ↦ (hg x).trans (congrArg ℓ ?_), fun ξ ↦ (hg' ξ).trans (congrArg ℓ ?_)⟩
    · change _ = α (Ad x w) f
      rw [hAd]
      rfl
    · change _ = α ⁅ι ξ, w⁆ f
      rw [LieHom.map_lie, Derivation.commutator_apply]
      exact congrArg (fun b : Module.End k A ↦ b (α w f) - α w (b f)) (hαι ξ).symm

end ComplementaryLemmas.RegularFunctions
