import Canon.CobordismProgram.Excision.Proofs.GammaPart
import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.CobordismProgram.Excision.Proofs.RealiseLocal
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SourceZigzag
import Canon.Lemmas.HigherCat.WeaklyEquivalentDiagrams

/-!
# Theories of infinite loop spaces are maps of spectra, naturally in the spectrum

A grouplike target in dimension zero is a grouplike special Γ-space `P`, so theories of the
infinite loop space of a spectrum with values in it are maps of the spectrum into the spectrum of
`P`, naturally in the spectrum.  In particular a square of spectra gives a homotopy pullback square
of theories as soon as it gives one of maps into spectra with Kan levels.

## Main definitions

* `CobordismProgram.Excision.restrictIndex`: coherent transformations restricted along a functor
  of indices.
* `CobordismProgram.Excision.targetGamma C`: the Γ-space of a target in dimension zero.

## Main results

* `CobordismProgram.Excision.isGrouplikeSpecial_targetGamma`
* `CobordismProgram.Excision.areWeaklyEquivalent_gammaDiagram_maps`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismProgram

namespace Excision

section Restrict

variable {I J : Type} [SmallCategory I] [SmallCategory J] (Ψ : I ⥤ J)

/-- Coherent transformations restrict along a functor of indices. -/
def restrictIndex (F G : J ⥤ SSet.{0}) :
    coherentNat F G ⟶ coherentNat (Ψ ⋙ F) (Ψ ⋙ G) :=
  (HigherCat.Bridge.coherentNatIso F G).hom ≫
    Powers.reindexMap Ψ F (Canon.InjectiveReplacement.obj G) ≫
      Canon.mapSpace.postcomp (Ψ ⋙ F) (Canon.InjectiveReplacement.reindex Ψ G) ≫
        (HigherCat.Bridge.coherentNatIso (Ψ ⋙ F) (Ψ ⋙ G)).inv

/-- Restriction commutes with precomposition. -/
theorem precomp_restrictIndex {F F' : J ⥤ SSet.{0}} (α : F' ⟶ F) (G : J ⥤ SSet.{0}) :
    coherentNat.precomp α G ≫ restrictIndex Ψ F' G =
      restrictIndex Ψ F G ≫ coherentNat.precomp (Functor.whiskerLeft Ψ α) (Ψ ⋙ G) := by
  have h : Canon.mapSpace.postcomp (Ψ ⋙ F) (Canon.InjectiveReplacement.reindex Ψ G) ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft Ψ α)
        (Canon.InjectiveReplacement.obj (Ψ ⋙ G)) =
      Canon.mapSpace.precomp (Functor.whiskerLeft Ψ α) (Ψ ⋙ Canon.InjectiveReplacement.obj G) ≫
        Canon.mapSpace.postcomp (Ψ ⋙ F') (Canon.InjectiveReplacement.reindex Ψ G) := rfl
  simp only [restrictIndex, HigherCat.Bridge.precomp_eq, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (Powers.precomp_comp_reindexMap Ψ α), reassoc_of% h]

/-- Restriction along an equivalence of indices is a weak equivalence. -/
theorem isWeakEquivalence_restrictIndex [Ψ.IsEquivalence] (F : J ⥤ SSet.{0}) {G : J ⥤ SSet.{0}}
    (hG : ∀ j, SSet.KanComplex (G.obj j)) :
    HigherCat.IsWeakEquivalence (restrictIndex Ψ F G) := by
  let r := Canon.InjectiveReplacement.reindex Ψ G
  have hZ : Canon.IsInjectivelyFibrant (Ψ ⋙ Canon.InjectiveReplacement.obj G) :=
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG).comp_equivalence Ψ.asEquivalence
  have hr : Canon.IsLevelwiseWeakEquivalence r := fun i => by
    have hu := NatTrans.congr_app (Canon.InjectiveReplacement.whiskerLeft_unit_reindex Ψ G) i
    rw [NatTrans.comp_app, Functor.whiskerLeft_app] at hu
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G (Ψ.obj i))).1 ?_
    rw [hu]
    exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ i
  exact (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hr hZ
        (Canon.InjectiveReplacement.isInjectivelyFibrant fun i => hG _) _)).comp
      (isWeakEquivalence_of_isIso _)))

end Restrict

/-- The Γ-space of a target in dimension zero. -/
abbrev targetGamma (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0) : SegalGamma ⥤ SSet.{0} :=
  C ⋙ (evaluation _ _).obj (op (zeroIndex 0))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}

/-- The Γ-space of a grouplike target is grouplike special. -/
theorem isGrouplikeSpecial_targetGamma (hC : IsGrouplikeTarget C) :
    Segal.IsGrouplikeSpecial (targetGamma C) :=
  ⟨fun m => hC.target.special m (op (zeroIndex 0)), fun x => by
    obtain ⟨_, p, e, h₀, -, h₂⟩ := hC.invertible x
    exact ⟨p, e, h₀, h₂⟩⟩

/-- The diagram of the Γ-space of a target is the target. -/
def targetGammaIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0) :
    CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ ⋙ targetGamma C ≅
      Functor.uncurry.obj C :=
  NatIso.ofComponents (fun d => (C.obj d.1).mapIso
    (eqToIso (Opposite.unop_injective (funext fun i => i.elim0)))) fun {d d'} f => by
      show (C.map f.1).app (op (zeroIndex 0)) ≫ (C.obj d'.1).map _ =
        (C.obj d.1).map _ ≫ (C.map f.1).app d.2 ≫ (C.obj d'.1).map f.2
      rw [NatTrans.naturality_assoc, ← Functor.map_comp]
      exact congrArg (_ ≫ (C.obj d'.1).map ·)
        (Quiver.Hom.unop_inj (funext fun i => i.elim0))

/-- The diagram of the infinite loop space, as a functor of the spectrum. -/
abbrev diagramFunctor : SequentialSpectrum.{0} ⥤ Local.Diagram 0 :=
  gammaFunctor ⋙ (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.fst _ _)

/-- **Theories of infinite loop spaces with values in a grouplike target are maps of spectra**,
naturally in the spectrum. -/
theorem areWeaklyEquivalent_gammaDiagram_maps {J : Type*} [Category J]
    (E : J ⥤ SequentialSpectrum.{0}) (hC : IsGrouplikeTarget C)
    (hK : ∀ m : ℕ, HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      (mappingGamma.obj (targetSpectrum (targetGamma C))).map (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ n, HigherCat.IsWeakEquivalence
      ((targetSpectrum (targetGamma C)).adjointStructureMap n))
    (hasm : ∀ (i : J) (n : ℕ), HigherCat.IsWeakEquivalence ((assembly (E.obj i)).app n)) :
    AreWeaklyEquivalent
      (E.op ⋙ diagramFunctor.op ⋙
        HigherCat.Bridge.coherentNatFunctor (Functor.uncurry.obj C))
      (E.op ⋙ singularSpectrum.op ⋙
        coherentMapsSpace.restrictionFunctor (targetSpectrum (targetGamma C))) := by
  have hkan : ∀ m, SSet.KanComplex ((targetGamma C).obj m) :=
    fun m => hC.target.kan (m, op (zeroIndex 0))
  have := isEquivalence_fst
  let Ψ := CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ
  let t : E.op ⋙ gammaFunctor.op ⋙ HigherCat.Bridge.coherentNatFunctor (targetGamma C) ⟶
      E.op ⋙ diagramFunctor.op ⋙
        HigherCat.Bridge.coherentNatFunctor (Functor.uncurry.obj C) :=
    { app := fun i => restrictIndex Ψ (infiniteLoopGamma (E.obj i.unop)) (targetGamma C) ≫
        coherentNat.postcomp _ (targetGammaIso C).hom
      naturality := fun _ _ g => by
        show coherentNat.precomp (infiniteLoopGammaMap (E.map g.unop)) _ ≫ _ ≫ _ =
          (_ ≫ _) ≫ coherentNat.precomp (gammaDiagramMap (E.map g.unop)) _
        rw [← Category.assoc, precomp_restrictIndex, Category.assoc, Category.assoc,
          coherentNat.precomp_postcomp] }
  refine Relation.EqvGen.trans _ _ _ (.symm _ _ (.rel _ _ ⟨t, fun i => ?_⟩))
    (areWeaklyEquivalent_coherentNat_maps E (targetGamma C)
      (isGrouplikeSpecial_targetGamma hC).segal hkan hK hΩ hasm)
  have := Powers.isIso_coherentNat_postcomp (gammaDiagram (E.obj i.unop)) (targetGammaIso C)
  exact (isWeakEquivalence_restrictIndex Ψ _ hkan).comp
    (isWeakEquivalence_of_isIso (coherentNat.postcomp _ (targetGammaIso C).hom))

end Excision

end CobordismProgram
