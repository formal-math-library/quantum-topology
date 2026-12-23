import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismProgram.Completion.Proofs.Completed
import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.CobordismProgram.SpectrumMaps

/-!
# Invertible theories as maps of spectra, from the realisation of bordisms

Invertible theories on bordisms are coherent maps of Γ-spaces from their realisation into the
spaces of invertible objects, and these depend on the source only up to weak equivalence. So an
identification of the realisation with the Γ-space of a spectrum `T`, together with one of the
coherent maps out of that Γ-space with the maps of spectra out of `T`, identifies the invertible
theories on the bordisms, and on every completion of them, with maps of spectra out of `T`.

## Main results

* `CobordismProgram.areWeaklyEquivalent_picardGammaSpace_coherentFunctor`: invariance in the
  source.
* `CobordismProgram.invertibleTheories_spectrumMaps_of_realisation`: the reduction.
* `CobordismProgram.AreWeaklyEquivalent.nonempty_π₀_equiv`: classes correspond.
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- Weakly equivalent diagrams have the same classes of points at every object. -/
theorem AreWeaklyEquivalent.nonempty_π₀_equiv {D : Type*} [Category D] {F G : D ⥤ SSet.{0}}
    (h : AreWeaklyEquivalent F G) (x : D) :
    Nonempty (SSet.π₀ (F.obj x) ≃ SSet.π₀ (G.obj x)) := by
  induction h with
  | rel F G h => exact ⟨Equiv.ofBijective _ (h.choose_spec x).bijective_mapπ₀⟩
  | refl F => exact ⟨Equiv.refl _⟩
  | symm F G _ ih => exact ⟨ih.some.symm⟩
  | trans F G H _ _ ih ih' => exact ⟨ih.some.trans ih'.some⟩

/-- Coherent maps into the spaces of invertible objects of a target depend on the source only up
to weak equivalence, naturally in the target. -/
theorem areWeaklyEquivalent_picardGammaSpace_coherentFunctor {n : ℕ}
    {F F' : SegalGamma ⥤ SSet.{0}} (h : AreWeaklyEquivalent F F') :
    AreWeaklyEquivalent (picardGammaSpace n ⋙ coherentFunctor F)
      (picardGammaSpace n ⋙ coherentFunctor F') := by
  induction h with
  | rel F F' h =>
    exact Relation.EqvGen.symm _ _ (.rel _ _
      ⟨Functor.whiskerLeft (picardGammaSpace n) (coherentFunctorPrecomp h.choose),
        fun C => HigherCat.Bridge.isWeakEquivalence_precomp h.choose_spec
          fun k => kanComplex_picardGammaSpace C k⟩)
  | refl F => exact Relation.EqvGen.refl _
  | symm F F' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans F F' F'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Invertible theories are maps of spectra** out of `T` when the realisation of their source
`A` is the Γ-space of `T` and coherent maps out of that Γ-space into spaces of invertible objects
are, naturally, maps of spectra out of `T`: for `A` and for every completion of it. -/
theorem invertibleTheories_spectrumMaps_of_realisation {d : ℕ} {T : SequentialSpectrum.{0}}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (hA : AreWeaklyEquivalent (A ⋙ realisation d) (infiniteLoopGamma T))
    (hT : AreWeaklyEquivalent (picardGammaSpace d ⋙ coherentFunctor (infiniteLoopGamma T))
      (picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T))) :
    AreWeaklyEquivalent (invertibleTheoriesFunctor A)
        (picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)) ∧
      (∀ C : Target.{0} d,
        Nonempty (SSet.π₀ (invertibleTheories A C.obj : SSet.{0}) ≃
          SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C))))) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : A ⟶ B),
        CobordismLurie.IsCompletionOfGamma k →
        AreWeaklyEquivalent (invertibleTheoriesFunctor B)
            (picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)) ∧
          ∀ C : Target.{0} d,
            Nonempty (SSet.π₀ (invertibleTheories B C.obj : SSet.{0}) ≃
              SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))) := by
  have key : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d,
      AreWeaklyEquivalent (B ⋙ realisation d) (infiniteLoopGamma T) →
        AreWeaklyEquivalent (invertibleTheoriesFunctor B)
          (picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)) :=
        fun B hB =>
    Relation.EqvGen.trans _ _ _ (areWeaklyEquivalent_invertibleTheoriesFunctor B)
      (Relation.EqvGen.trans _ _ _
        (areWeaklyEquivalent_picardGammaSpace_coherentFunctor hB) hT)
  refine ⟨key _ hA, fun C => (key _ hA).nonempty_π₀_equiv C, fun B k hk => ?_⟩
  have hB := key B (areWeaklyEquivalent_realisation_of_isCompletionOfGamma hk hA)
  exact ⟨hB, fun C => hB.nonempty_π₀_equiv C⟩

end CobordismProgram
