import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.Stable.LoopCriterion
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.LoopShift
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits

/-!
# Spectra are stable

Spectrum objects of pointed spaces have a zero object and fibres, both taken vertex by vertex, and
invertible loops, so they form a stable ∞-category.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.17.

## Main results

* `InfinityFoundations.isStableCategory_spectrumObjects`
* `InfinityFoundations.isStableCategory_spectra`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

/-- **Spectrum objects of a quasicategory with a zero object and pullbacks form a stable
∞-category.** -/
theorem isStableCategory_spectrumObjects {X : SSet.{u}} [Quasicategory X]
    (h₀ : ∃ z, IsZeroVertex X z)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y) :
    IsStableCategory (spectra.objects X : SSet.{u}) :=
  have : Quasicategory (spectra.objects X : SSet.{u}) := InfinityCat.quasicategory_fullSubcomplex _
  InfinityCat.isStableCategory_of_loop (spectra.objects.exists_isZeroVertex h₀)
    (fun f => spectra.objects.exists_fibreSquare hX h₀ f)
    (spectra.objects.isEquivalence_loopFirstCorner (exists_loopSquare h₀ hX))

/-- **Spectra form a stable ∞-category.** -/
theorem isStableCategory_spectra : IsStableCategory spectra.{w} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory kanComplexNerve.{w} := SSet.kanComplexNerve_isQuasicategory
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  exact isStableCategory_spectrumObjects
    ⟨_, InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt⟩
    (InfinityCat.exists_isFinalCone_pointedObject
      (fun p => InfinityCat.exists_isFinalCone_kanComplexNerve (fun n => inferInstance) p)
      ⟨_, isHomTerminal_pt⟩)

end InfinityFoundations
