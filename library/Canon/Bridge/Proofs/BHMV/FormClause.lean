/-
The sesquilinear form of the field theory of Blanchet, Habegger, Masbaum and Vogel, carried to
this library.
-/
import Canon.Bridge.Proofs.BHMV.LinkedReversal
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction
import Canon.WRT.TQFT

/-!
# The form of gluing with reversed bordisms

A form on the spaces of the other part of the library with `⟨x, y⟩ = θ(x ∪ (-y))` gives, along linear
isomorphisms that carry vectors to vectors, one on `V_p(S)` with the same rule for gluings here.

## Main results

* `WRT.exists_form_of_equiv`: the form.
-/

open BordismB Skein
open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- **The form of `V_p(S)`**, from the form of the space of the other part of the library. -/
theorem exists_form_of_equiv {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hcongr : ∀ x y, x.IsEquivalent y → θ x = θ y)
    (hvalue : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X L z → θ (X.toLinked L).withEmptySource.withEmptyTarget = z)
    (e : StateSpace p A S ≃ₗ[ℂ] Canon.bhmvSpace θ S.toOther)
    (he : ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      e (StateSpace.mk p A M L) = Canon.bhmvSpace.vector θ (M.toLinked L).withEmptySource)
    (hform : ∃ B : Canon.bhmvSpace θ S.toOther →ₗ[ℂ] Canon.bhmvSpace θ S.toOther →ₗ⋆[ℂ] ℂ,
      ∀ x y : Canon.LinkedBordism Canon.ExtendedSurface.empty S.toOther,
        B (Canon.bhmvSpace.vector θ x) (Canon.bhmvSpace.vector θ y) = θ (x.comp y.reverse)) :
    ∃ B : StateSpace p A S →ₗ[ℂ] StateSpace p A S →ₗ⋆[ℂ] ℂ,
      ∀ (E₁ E₂ : ExtendedSurface) [IsEmpty E₁.surface.carrier] [IsEmpty E₂.surface.carrier]
        (M₁ : ExtendedBordismB E₁ S) (L₁ : FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
        (M₂ : ExtendedBordismB E₂ S) (L₂ : FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
        (X : ExtendedBordismB E₁ E₂) (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
        (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
        M₁.IsGluing M₂.reverse X j₁ j₂ →
        (L : Set X.toBordismB.carrier) =
          j₁ '' (L₁ : Set M₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set M₂.toBordismB.carrier) →
        ∀ z : ℂ, IsExtendedValue p A X L z →
          B (StateSpace.mk p A M₁ L₁) (StateSpace.mk p A M₂ L₂) = z := by
  obtain ⟨B, hB⟩ := hform
  refine ⟨(B.comp e.toLinearMap).compl₂ e.toLinearMap, ?_⟩
  intro E₁ E₂ _ _ M₁ L₁ M₂ L₂ X L j₁ j₂ hg hL z hz
  rw [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he, he, hB,
    ← hvalue E₁ E₂ X L z hz]
  refine hcongr _ _ ?_
  exact (((M₁.toLinked L₁).withEmptySource).comp_withEmptyTarget (M₂.toLinked L₂).reverse).trans
    (((M₁.toLinked L₁).withEmptySource_comp (M₂.toLinked L₂).reverse).trans
      (hg.toLinked_comp_reverse_isEquivalent hL).withEmptySource).withEmptyTarget

end WRT

end
