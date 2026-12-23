import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# `Ω^∞` identifies exact functors to spectra with left exact functors to spaces

Out of a stable `∞`-category, the right exact functors to spectra are, by composition with `Ω^∞`,
the left exact functors to spaces: a section of the trivial fibration from spectrum diagrams of
spaces to spectra reduces this to the equivalence for spectrum diagrams.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main result

* `InfinityFoundations.exists_isEquivalence_omegaInfinity_leftExact`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityFoundations

open InfinityCat (IsEquivalence Band)

/-- **`Ω^∞` identifies right exact functors to spectra with left exact functors to spaces.** -/
theorem exists_isEquivalence_omegaInfinity_leftExact {C : SSet.{w + 1}}
    (hC : IsStableCategory C) (hSp : IsStableCategory spectra.{w}) :
    ∃ R : (rightExactFunctors C spectra.{w} : SSet.{w + 1}) ⟶
        (InfinityCat.fullSubcomplex ((ihom C).obj SSet.kanComplexNerve.{w})
          {G | SSet.IsLeftExact (SSet.homOfVertex G)} : SSet.{w + 1}),
      R ≫ (InfinityCat.fullSubcomplex ((ihom C).obj SSet.kanComplexNerve.{w})
          {G | SSet.IsLeftExact (SSet.homOfVertex G)}).ι =
        (rightExactFunctors C spectra.{w}).ι ≫ (ihom C).map omegaInfinity.{w} ∧
        IsEquivalence R := by
  have := hC.quasicategory
  have := hSp.quasicategory
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have hS := fun p : (Λ[2, 2] : SSet.{w + 1}) ⟶ kanComplexNerve.{w} =>
    InfinityCat.exists_isFinalCone_kanComplexNerve (fun n => Countable.toSmall _) p
  have : Quasicategory (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨ψ, hψ, hψlift⟩ := exists_map_spectrumObjects hS
  have hψe : IsEquivalence (Y := spectra.{w}) ψ :=
    InfinityCat.isEquivalence_of_trivialFibration (Y := spectra.{w}) ψ hψlift
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over (Y := spectra.{w}) ψ hψlift
  have hse : IsEquivalence s :=
    hψe.of_comp_right (by rw [hs]; exact InfinityCat.isEquivalence_identity _)
  have hD : IsStableCategory (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) :=
    InfinityCat.isStableCategory_of_isEquivalence hse hSp
  obtain ⟨R₀, hR₀, hR₀e⟩ :=
    exists_isEquivalence_leftExact_evalAt hS ⟨_, isHomTerminal_pt⟩ hD hC
  obtain ⟨P, hP, hPe⟩ := InfinityCat.exists_isEquivalence_rightExactFunctors_map (W := C) hse
  refine ⟨P ≫ R₀, ?_, hPe.comp hR₀e⟩
  rw [Category.assoc, hR₀, reassoc_of% hP, ← Functor.map_comp]
  refine congrArg ((rightExactFunctors C spectra.{w}).ι ≫ (ihom C).map ·) ?_
  rw [← hψ, ← Category.assoc]
  exact (congrArg (· ≫ _) hs).trans (Category.id_comp _)

end InfinityFoundations
