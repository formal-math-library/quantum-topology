import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Reduced
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaUnit
import Canon.Lemmas.CobordismProgram.SpectrumMaps.RealisationUnit
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SphereEvaluation

/-!
# The space of invertible objects as maps into its spectrum

A Γ-space maps to the Γ-space of maps into the singular complex of its spectrum. For a special
Γ-space with Kan values this is a weak equivalence at `⟨1⟩`, evaluation at the generic simplex
being one, and so at every finite set as soon as the Γ-space of maps is special. The spaces of
invertible objects of the targets are grouplike special, so they are replaced, naturally, by the
Γ-spaces of maps into their spectra.

## Main definitions

* `CobordismProgram.mappingUnit`: the natural map `A ⟶ Map(-, Sing |BA|)`.

## Main results

* `CobordismProgram.isWeakEquivalence_mappingUnit`
* `CobordismProgram.isGrouplikeSpecial_picardGammaSpace`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

/-- **A Γ-space maps naturally to the maps into the singular complex of its spectrum.** -/
def mappingUnit :
    𝟭 (SegalGamma ⥤ SSet.{0}) ⟶ deloopingSpectrum ⋙ singularSpectrum ⋙ mappingGamma where
  app A := gammaUnit.app A ≫ mappingGamma.map (realisationUnit.app (deloopingSpectrumSSet A))
  naturality A B g := by
    refine Eq.trans (Category.assoc _ _ _).symm
      ((congrArg (· ≫ _) (gammaUnit.naturality g)).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (gammaUnit.app A ≫ ·) ?_)).trans
      (Category.assoc _ _ _).symm
    exact ((mappingGamma.map_comp _ _).symm.trans ((congrArg mappingGamma.map
      (realisationUnit.naturality (deloopingSpectrumSSet.map g))).trans
        (mappingGamma.map_comp _ _)))

variable (A : SegalGamma ⥤ SSet.{0})

/-- At `⟨1⟩` the evaluation of the map is the map to the level `0` of the spectrum, realised. -/
theorem mappingUnit_evalGeneric :
    (mappingUnit.app A).app (1 : ℕ) ≫
        evalGeneric (singularSpectrum.obj (deloopingSpectrum.obj A)) =
      ((Segal.toReduced A).app (1 : ℕ) : A.obj (1 : ℕ) ⟶ deloopingLevel A 0) ≫
        sSetTopAdj.unit.app (deloopingLevel A 0) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg ((sSetTopAdj.unit.app (deloopingLevel A 0)).app k) ?_
  refine congrArg (fun y => Quot.mk _ (some y)) ?_
  show (A.map (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))).app k
    ((SSet.yonedaEquiv.symm x).app k (genericSimplex k)) = x
  rw [A.map_id]
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- At `⟨1⟩` the map is a weak equivalence when the value at `⟨0⟩` is contractible. -/
theorem isWeakEquivalence_mappingUnit_one
    (h : IsWeakEquivalence (Pi.lift fun β : Fin 0 => A.map (SegalGamma.segalMorphism 0 β))) :
    IsWeakEquivalence ((mappingUnit.app A).app (1 : ℕ)) := by
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_evalGeneric (kanComplex_singularSpectrum (deloopingSpectrum.obj A))) ?_
  rw [mappingUnit_evalGeneric]
  exact (Segal.isWeakEquivalence_toReduced_app h (1 : ℕ)).comp
    (Realization.isWeakEquivalence_sSetTopAdj_unit _)

/-- **The map is a levelwise weak equivalence** when the Γ-space is special and so is the Γ-space
of maps. -/
theorem isWeakEquivalence_mappingUnit
    (hA : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      A.map (SegalGamma.segalMorphism m β)))
    (hK : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj (deloopingSpectrum.obj A))).map
        (SegalGamma.segalMorphism m β))) (r : SegalGamma) :
    IsWeakEquivalence ((mappingUnit.app A).app r) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (show SegalGamma from m) = r := ⟨r, rfl⟩
  refine IsWeakEquivalence.of_comp_right (hK m) ?_
  have key : ∀ {B B' : SegalGamma ⥤ SSet.{0}} (g : B ⟶ B'),
      g.app (m : ℕ) ≫ (Pi.lift fun β : Fin m => B'.map (SegalGamma.segalMorphism m β)) =
      (Pi.lift fun β : Fin m => B.map (SegalGamma.segalMorphism m β)) ≫
        Limits.Pi.map fun _ : Fin m => g.app (1 : ℕ) :=
    fun g => Limits.Pi.hom_ext _ _ fun β => by simp
  have e : (mappingUnit.app A).app (m : ℕ) ≫ (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj (deloopingSpectrum.obj A))).map
        (SegalGamma.segalMorphism m β)) =
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β)) ≫
        Limits.Pi.map fun _ : Fin m => (mappingUnit.app A).app (1 : ℕ) :=
    key (mappingUnit.app A)
  exact e.symm ▸ (hA m).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.isWeakEquivalence_piMap _ fun _ => (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_mappingUnit_one A (hA 0))))

/-- **The space of invertible objects of a target is grouplike special.** -/
theorem isGrouplikeSpecial_picardGammaSpace {n : ℕ} (C : Target.{0} n) :
    Segal.IsGrouplikeSpecial ((picardGammaSpace n).obj C) := by
  have hS := isSymmetricMonoidalComplete_picardSubgroupoid C.property
  refine ⟨fun m => hS.1.2 m (op (zeroIndex n)), fun x => ?_⟩
  obtain ⟨y, p, e, h₀, -, h₂⟩ := (isHigherPicardGroupoid_picardSubgroupoid C.property).2.1 x
  exact ⟨p, e, (isEquivalentObj_iff_π₀ hS _ _).1 h₀,
    (isEquivalentObj_iff_π₀ hS _ _).1 h₂⟩

/-- Coherent maps into the spaces of invertible objects are, naturally in the target, coherent
maps into the maps into their spectra, when the latter Γ-spaces are special. -/
theorem areWeaklyEquivalent_picardGammaSpace_mappingGamma {n : ℕ} (G : SegalGamma ⥤ SSet.{0})
    (hK : ∀ (C : Target.{0} n) (m : ℕ), IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj
        (deloopingSpectrum.obj ((picardGammaSpace n).obj C)))).map
          (SegalGamma.segalMorphism m β))) :
    AreWeaklyEquivalent (picardGammaSpace n ⋙ coherentFunctor G)
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ singularSpectrum ⋙ mappingGamma ⋙
        coherentFunctor G) :=
  .rel _ _ ⟨Functor.whiskerRight (Functor.whiskerLeft (picardGammaSpace n) mappingUnit)
      (coherentFunctor G), fun C =>
    HigherCat.Bridge.isWeakEquivalence_postcomp G
      (isWeakEquivalence_mappingUnit _ (isGrouplikeSpecial_picardGammaSpace C).segal (hK C))
      (kanComplex_picardGammaSpace C) fun _ =>
        coherentMapsSpace.kanComplex (kanComplex_singularSpectrum _) _⟩

end CobordismProgram
