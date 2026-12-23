import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CircleStates
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.SlideImages

/-!
# The values of the powers sliding off the evaluation

In a model with an additive family of endomorphisms whose members slide off the evaluation with
endomorphisms of the dual, and whose first member makes the right adjoint, the diagonal powers
have the values of these pairs and a circle before closing has the value of the coevaluation
followed by a member.

## Main results

* `CobordismLow.FreeFramed.nonempty_map_circlePowers_diag_iso`: the diagonal powers.
* `CobordismLow.FreeFramed.nonempty_map_evLeft_comp_pow_iso`: the circles before closing.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FreeFramed

open Canon Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalPresentation.Free

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : presentation.Model M) {ℓ : ℤ → (I.obj .plus ⟶ I.obj .plus)}
  (h₀ : Nonempty (ℓ 0 ≅ 𝟙 _)) (step : ∀ n, Nonempty (ℓ n ≫ ℓ 1 ≅ ℓ (n + 1)))
  (hR : Nonempty ((FullyDualData.ofModel I).evRight ≅
    (FullyDualData.ofModel I).coev ≫ tensorHom (ℓ 1) (𝟙 (I.obj .minus))))

include h₀ step hR

/-- The left adjoint followed by a power on the object alone has the value of the coevaluation
followed by the member of one turn less. -/
theorem nonempty_map_evLeft_comp_pow_iso (q : ℤ) :
    Nonempty ((evalPseudofunctor I).map
        (universalData.evLeft ≫ universalData.circlePowers.pow (q, 0)) ≅
      (FullyDualData.ofModel I).coev ≫ tensorHom (ℓ (q - 1)) (𝟙 (I.obj .minus))) := by
  obtain ⟨c⟩ := universalData.nonempty_evLeft_comp_pow_iso_state q
  obtain ⟨i⟩ := nonempty_evalHom_serrePow_iso I h₀ step hR (q - 1)
  exact ⟨(evalPseudofunctor I).map₂Iso c ≪≫ whiskerLeftIso _ (tensorIso i (Iso.refl _))⟩

/-- The diagonal powers have the values of the pairs sliding off the evaluation. -/
theorem nonempty_map_circlePowers_diag_iso {ℓ' : ℤ → (I.obj .minus ⟶ I.obj .minus)}
    (hev : ∀ n, Nonempty (tensorHom (ℓ n) (ℓ' n) ≫ (FullyDualData.ofModel I).ev ≅
      (FullyDualData.ofModel I).ev)) (k : ℤ) :
    Nonempty ((evalPseudofunctor I).map (universalData.circlePowers.pow (k, k)) ≅
      tensorHom (ℓ k) (ℓ' k)) := by
  obtain ⟨g, hg⟩ := universalData.exists_circlePowers_diag_iso k
  exact nonempty_evalHom_slide_iso I h₀ step hR hev hg ⟨universalData.circlePowers.slide k⟩

end CobordismLow.FreeFramed
