import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.HomotopyCurry
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Injective
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Loop

/-!
# The spectrum of maps to an injective `Ω`-spectrum

The spectrum of maps from any symmetric spectrum to an injective `Ω`-spectrum is an `Ω`-spectrum.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.isOmegaSpectrum_homSpectrum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A E F : SSet.SymmetricSpectrum.{u}}

/-- If `f ≫ g` and `g ≫ h` are weak equivalences, so is `f`. -/
theorem isWeakEquivalence_of_two_of_six {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (h₁ : HigherCat.IsWeakEquivalence (f ≫ g)) (h₂ : HigherCat.IsWeakEquivalence (g ≫ h)) :
    HigherCat.IsWeakEquivalence f := by
  have hg : HigherCat.IsWeakEquivalence g := by
    intro V _
    have h₁ := h₁ V
    have h₂ := h₂ V
    rw [HigherCat.HomotopyClass.precomp_comp] at h₁ h₂
    exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩
  exact hg.of_comp_right h₁

/-- The levels of a morphism homotopic to the identity are weak equivalences. -/
theorem isWeakEquivalence_of_homotopy_id {f : E ⟶ E} (h : Nonempty (Homotopy f (𝟙 E))) (n : ℕ) :
    HigherCat.IsWeakEquivalence (Hom.app f n) := by
  obtain ⟨H⟩ := h
  exact (HigherCat.isWeakEquivalence_id _).of_homotopyClass_eq
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (H.app n)).symm

/-- Composition with a level equivalence of injective spectra is a level equivalence of the spectra
of maps. -/
theorem isWeakEquivalence_homCompose (A : SSet.SymmetricSpectrum.{u}) (hE : IsInjective E)
    (hF : IsInjective F) (f : E ⟶ F) (hf : ∀ n, SSet.IsWeakEquivalence (Hom.app f n)) (n : ℕ) :
    HigherCat.IsWeakEquivalence (Hom.app (homCompose A f) n) := by
  obtain ⟨b, hb⟩ := exists_homotopy_comp f hf hE (𝟙 E)
  have hb' (n : ℕ) : SSet.IsWeakEquivalence (Hom.app b n) :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (HigherCat.IsWeakEquivalence.of_comp_left
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (hf n))
      (isWeakEquivalence_of_homotopy_id hb n))
  obtain ⟨c, hc⟩ := exists_homotopy_comp b hb' hF (𝟙 F)
  exact isWeakEquivalence_of_two_of_six (f := Hom.app (homCompose A f) n)
    (g := Hom.app (homCompose A b) n) (h := Hom.app (homCompose A c) n)
    (isWeakEquivalence_of_homotopy_id (nonempty_homotopy_homCompose A hb) n)
    (isWeakEquivalence_of_homotopy_id (nonempty_homotopy_homCompose A hc) n)

/-- The adjoint structure maps of a spectrum of maps. -/
theorem homCompose_loopUnit (A E : SSet.SymmetricSpectrum.{u}) :
    homCompose A (loopUnit E) ≫ exchange A E ∂Δ[1] 1 = loopUnit (homSpectrum A E) :=
  hom_ext_app fun _ _ φ => coval_val_ext fun _ k'' θ η _ t a =>
    (mv_refl (st ((E.X _).map (𝟙 k'') (val φ (θ ≫ η) a)) ((Δ[1] : SSet.{u}).map η t))).trans
      (congrArg (fun z => st z ((Δ[1] : SSet.{u}).map η t)) (Functor.map_id_apply (E.X _) k'' _))

/-- The adjoint structure maps of an `Ω`-spectrum form a level equivalence. -/
theorem isWeakEquivalence_loopUnit (hE : IsOmegaSpectrum E) (n : ℕ) :
    SSet.IsWeakEquivalence (Hom.app (loopUnit E) n) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (loopIso E n).hom)
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (hE n).2))

/-- The spectrum of maps to an injective `Ω`-spectrum is an `Ω`-spectrum. -/
theorem isOmegaSpectrum_homSpectrum (A : SSet.SymmetricSpectrum.{u}) (hE : IsInjective E)
    (hE' : IsOmegaSpectrum E) : IsOmegaSpectrum (homSpectrum A E) := by
  refine fun n => ⟨kanComplex_homSpectrum A hE n, ?_⟩
  have h := isWeakEquivalence_homCompose A hE (isInjective_cotensor hE) (loopUnit E)
    (isWeakEquivalence_loopUnit hE') n
  have h' : IsIso (Hom.app (exchange A E ∂Δ[1] 1) n) :=
    isIso_app (exchangeIso A E ∂Δ[1] 1).hom n
  have e : adjointStructureMap (homSpectrum A E) n = (Hom.app (homCompose A (loopUnit E)) n ≫
      Hom.app (exchange A E ∂Δ[1] 1) n) ≫ (loopIso (homSpectrum A E) n).hom :=
    congrArg (fun f => Hom.app f n ≫ (loopIso (homSpectrum A E) n).hom)
      (homCompose_loopUnit A E).symm
  rw [SSet.Ulift.isWeakEquivalence_iff_higherCat, e]
  exact (h.comp (HigherCat.isWeakEquivalence_of_isIso _)).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

end ComplementaryLemmas.SymmetricSmash
