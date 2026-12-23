import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaAdjunction

/-!
# A Γ-space in the Γ-space of maps into its spectrum

The map of Γ-spaces of the identity of the spectrum of a Γ-space `A` is a map from `A` to the
Γ-space of maps into that spectrum, natural in `A`.

## Main definitions

* `CobordismProgram.gammaUnit`: the natural map `A ⟶ mappingGamma (deloopingSpectrumSSet A)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap

/-- The vertex of the identity read on both sides of a map of spectra. -/
theorem source_ofHom_id {E F : SSet.Spectrum.{0}} (g : E ⟶ F) :
    source g (coherentMapsSpace.ofHom (𝟙 F)) =
      (coherentMapsSpace.ofHom (𝟙 E)).postcomp g :=
  ext_apply (fun _ _ _ _ => rfl) fun n k x _ e _ => (hom_σ_apply g n k x e).symm

/-- **A Γ-space maps naturally to the Γ-space of maps into its spectrum.** -/
def gammaUnit :
    𝟭 (SegalGamma ⥤ SSet.{0}) ⟶ deloopingSpectrumSSetFunctor ⋙ mappingGamma where
  app A :=
    ({ app := fun r => lift (𝟙 (A.obj r)) (SSet.stdSimplex.isTerminalObj₀.from (A.obj r))
       naturality := fun r s g => CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) } :
      A ⟶ A ⊗ (Functor.const SegalGamma).obj (SSet.stdSimplex.obj ⦋0⦌)) ≫
      toMapping (coherentMapsSpace.ofHom (𝟙 (deloopingSpectrumSSet A)))
  naturality A B g := by
    have h : (g ▷ (Functor.const SegalGamma).obj (SSet.stdSimplex.obj ⦋0⦌)) ≫
        toMapping (coherentMapsSpace.ofHom (𝟙 (deloopingSpectrumSSet B))) =
        toMapping (coherentMapsSpace.ofHom (𝟙 (deloopingSpectrumSSet A))) ≫
          mappingGamma.map (deloopingSpectrumSSet.map g) :=
      (gammaAdjunctionEquiv A _ _).injective (by
        show ofMapping _ = ofMapping _
        exact (ofMapping_source g _).trans ((congrArg (source _) (ofMapping_toMapping _)).trans
          ((source_ofHom_id _).trans ((congrArg (postcomp _) (ofMapping_toMapping _)).symm.trans
            (ofMapping_postcomp _ _).symm))))
    refine NatTrans.ext (funext fun r => SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ ?_)
    intro x
    exact congrArg (fun α :
      (A ⊗ (Functor.const SegalGamma).obj (SSet.stdSimplex.obj ⦋0⦌) :
        SegalGamma ⥤ SSet.{0}) ⟶
      mappingGamma.obj (deloopingSpectrumSSet B) => (α.app r).app j
      ((x, (SSet.stdSimplex.isTerminalObj₀.from (A.obj r)).app j x) :
        (A.obj r ⊗ SSet.stdSimplex.obj ⦋0⦌).obj j)) h

end CobordismProgram
