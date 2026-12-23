import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CircleImages
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.SlidePartner

/-!
# The images of slides in a model

Where the lines of an additive family slide off the evaluation with lines on the dual, the
partner of a power of the Serre automorphism has the value of such a line, as partners are unique,
and the slide of the power has the value of the pair of lines.

## Main results

* `CobordismLow.FreeFramed.nonempty_evalHom_slide_iso`,
  `CobordismLow.FreeFramed.exists_slide_image`: the values of slides.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

namespace FreeFramed

open Bicategory
open Canon.SymmetricMonoidalPresentation.Free

variable (I : presentation.Model M) {ℓ : ℤ → (I.obj .plus ⟶ I.obj .plus)}
    {ℓ' : ℤ → (I.obj .minus ⟶ I.obj .minus)}
  (h₀ : Nonempty (ℓ 0 ≅ 𝟙 _)) (step : ∀ n, Nonempty (ℓ n ≫ ℓ 1 ≅ ℓ (n + 1)))
  (hR : Nonempty ((FullyDualData.ofModel I).evRight ≅
    (FullyDualData.ofModel I).coev ≫ tensorHom (ℓ 1) (𝟙 (I.obj .minus))))
  (hev : ∀ n, Nonempty (tensorHom (ℓ n) (ℓ' n) ≫ (FullyDualData.ofModel I).ev ≅
    (FullyDualData.ofModel I).ev))

include h₀ step hR hev

/-- Where the members of an additive family slide off the evaluation with endomorphisms of the
dual, an endomorphism made of a power of the Serre automorphism which slides off it has the value
of that pair. -/
theorem nonempty_evalHom_slide_iso {n : ℤ} {g : universalData.minus ⟶ universalData.minus}
    {t : tensorObj universalData.plus universalData.minus ⟶
      tensorObj universalData.plus universalData.minus}
    (ht : Nonempty (t ≅ tensorHom (universalData.serrePow n) g))
    (he : Nonempty (t ≫ universalData.ev ≅ universalData.ev)) :
    Nonempty ((evalPseudofunctor I).map t ≅ tensorHom (ℓ n) (ℓ' n)) := by
  let D := FullyDualData.ofModel I
  let J := evalPseudofunctor I
  obtain ⟨c⟩ := ht
  obtain ⟨i⟩ := nonempty_evalHom_serrePow_iso I h₀ step hR n
  obtain ⟨u⟩ := (universalData.nonempty_serrePow_add (-n) n).map J.map₂Iso
  obtain ⟨he'⟩ := he.map fun e ↦ J.map₂Iso (whiskerRightIso c.symm _ ≪≫ e)
  exact (nonempty_tensorHom_iso_of_slide D.dualData (a := J.map (universalData.serrePow n))
    (g := J.map g) (Iso.refl _) i (f' := J.map (universalData.serrePow (-n)))
    ⟨whiskerLeftIso _ i.symm ≪≫ u ≪≫
      J.map₂Iso (eqToIso (congrArg universalData.serrePow (neg_add_cancel n))) ≪≫ J.mapId _⟩
    he' (hev n)).map (J.map₂Iso c ≪≫ ·)

/-- Where the members of an additive family slide off the evaluation with endomorphisms of the
dual, some slide of a power of the Serre automorphism has the value of that pair. -/
theorem exists_slide_image (n : ℤ) :
    ∃ t : tensorObj universalData.plus universalData.minus ⟶
        tensorObj universalData.plus universalData.minus,
      Nonempty ((evalPseudofunctor I).map t ≅ tensorHom (ℓ n) (ℓ' n)) ∧
        Nonempty (t ≫ universalData.ev ≅ universalData.ev) ∧
          ∀ m, Nonempty (universalData.state m ≫ t ≅ universalData.state m) := by
  obtain ⟨g, -, -, -, he, hs⟩ := universalData.exists_slide_serrePow n
  exact ⟨_, nonempty_evalHom_slide_iso I h₀ step hR hev ⟨Iso.refl _⟩ he, he, hs⟩

end FreeFramed

end CobordismLow
