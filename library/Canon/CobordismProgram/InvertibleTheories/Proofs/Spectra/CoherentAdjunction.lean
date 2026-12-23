import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaAdjunction
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.CoherentBarTranspose

/-!
# Coherent maps into the Γ-space of maps to a spectrum

The space of coherent maps from a Γ-space `G` to the Γ-space of maps into a spectrum `K` is the
space of maps from the spectrum of the bar resolution of `G` to `K`; when `K` has Kan levels it is
therefore weakly equivalent to the space of maps from the spectrum of `G`, naturally in both.

## Main definitions

* `CobordismProgram.coherentMappingIso G`: the identification, natural in `K`.
* `CobordismProgram.coherentComparison G`: the comparison with the maps out of the spectrum of
  `G`.

## Main statements

* `CobordismProgram.isWeakEquivalence_coherentComparison`
* `CobordismProgram.coherentComparison_natural`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

open CoherentSpectrumMap

section Bar

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{0}} {L L' : SSet.{0}}

/-- The map of bar resolutions of a natural transformation. -/
def coherentBarMap (α : F ⟶ F') : coherentBar F ⟶ coherentBar F' where
  app d :=
    { app := fun Δ => ↾fun a => (⟨a.chain, (α.app a.chain.left).app Δ a.val, a.arrow⟩ :
        coherentBar.Simplex F' d Δ)
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine congrArg (fun v => (⟨_, v, _⟩ : coherentBar.Simplex F' d Δ')) ?_
        let f := (a : coherentBar.Simplex F d Δ).chain.map
          (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
        exact (congrArg (fun t => t.app Δ' ((F.obj _).map θ (a : coherentBar.Simplex F d Δ).val))
          (α.naturality f)).trans (congrArg ((F'.map f).app Δ')
            (NatTrans.naturality_apply (α.app _) θ (a : coherentBar.Simplex F d Δ).val)) }
  naturality _ _ _ := rfl

/-- The maps of bar resolutions commute with the counits. -/
theorem coherentBarMap_counit (α : F ⟶ F') :
    coherentBarMap α ≫ coherentBar.counit F' = coherentBar.counit F ≫ α := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun a => ?_)
  exact (congrArg (fun t => t.app Δ (a : coherentBar.Simplex F d Δ).val)
    (α.naturality ((a : coherentBar.Simplex F d Δ).chain.hom ≫
      (a : coherentBar.Simplex F d Δ).arrow))).symm

/-- The natural transformation of a reparametrised family. -/
theorem toNatTrans_comap {φ : CoherentFamily F G L} (h : φ.IsCoherent) (κ : L' ⟶ L) :
    coherentBar.toNatTrans (h.comap κ) =
      (coherentBar F ◁ (Functor.const D).map κ) ≫ coherentBar.toNatTrans h :=
  rfl

/-- The natural transformation of a family composed with a map of the sources. -/
theorem toNatTrans_precomp {φ : CoherentFamily F' G L} (h : φ.IsCoherent) (α : F ⟶ F') :
    coherentBar.toNatTrans (h.precomp α) =
      (coherentBarMap α ▷ (Functor.const D).obj L) ≫ coherentBar.toNatTrans h :=
  rfl

/-- The natural transformation of a family composed with a map of the targets. -/
theorem toNatTrans_postcomp {φ : CoherentFamily F G L} (h : φ.IsCoherent) (β : G ⟶ G') :
    coherentBar.toNatTrans (h.postcomp β) = coherentBar.toNatTrans h ≫ β := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => ?_)
  exact (congrArg (fun t => t.app Δ ((φ _ (a : coherentBar.Simplex F d Δ).chain).app Δ
    ((a : coherentBar.Simplex F d Δ).val, genericSimplex Δ, κ)))
      (β.naturality (a : coherentBar.Simplex F d Δ).arrow)).symm

end Bar

variable (G : SegalGamma ⥤ SSet.{0})

/-- The coherent maps into the Γ-space of maps to `K`, simplexwise. -/
noncomputable def coherentMappingEquiv (K : SSet.Spectrum.{0}) (L : SSet.{0}) :
    {φ : CoherentFamily G (mappingGamma.obj K) L // φ.IsCoherent} ≃
      CoherentSpectrumMap (deloopingSpectrumSSet (coherentBar G)) K L :=
  (coherentBar.familyEquiv G (mappingGamma.obj K) L).trans
    (gammaAdjunctionEquiv (coherentBar G) K L)

/-- The identification at one spectrum. -/
noncomputable def coherentMappingIsoAt (K : SSet.Spectrum.{0}) :
    coherentNat G (mappingGamma.obj K) ≅
      coherentMapsSpace (deloopingSpectrumSSet (coherentBar G)) K :=
  NatIso.ofComponents (fun q => (coherentMappingEquiv G K (SSet.stdSimplex.obj q.unop)).toIso)
    fun {_ _} θ => ConcreteCategory.hom_ext _ _ fun φ =>
      (congrArg ofMapping (toNatTrans_comap φ.2 (SSet.stdSimplex.map θ.unop))).trans
        (ofMapping_precomp _ _)

/-- **Coherent maps into the Γ-space of maps to a spectrum are the maps out of the spectrum of
the bar resolution.** -/
noncomputable def coherentMappingIso :
    mappingGamma ⋙ coherentFunctor G ≅
      coherentMapsFunctor (deloopingSpectrumSSet (coherentBar G)) :=
  NatIso.ofComponents (coherentMappingIsoAt G) fun {_ _} g =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ =>
      (congrArg ofMapping (toNatTrans_postcomp φ.2 (mappingGamma.map g))).trans
        (ofMapping_postcomp _ g)

/-- The comparison of the maps out of the spectrum of `G` with the coherent maps into the Γ-space
of maps, natural in the target. -/
noncomputable def coherentComparison :
    coherentMapsFunctor (deloopingSpectrumSSet G) ⟶ mappingGamma ⋙ coherentFunctor G :=
  coherentMapsSpace.restrictionNat (deloopingSpectrumSSet.map (coherentBar.counit G)) ≫
    (coherentMappingIso G).inv

/-- The comparison is a weak equivalence at every spectrum with Kan levels. -/
theorem isWeakEquivalence_coherentComparison {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n)) :
    IsWeakEquivalence ((coherentComparison G).app K) :=
  (coherentMapsSpace.isWeakEquivalence_restriction
    (deloopingSpectrumSSet.map (coherentBar.counit G))
    (deloopingSpectrumSSet.isWeakEquivalence_map _ fun r =>
      coherentBar.isWeakEquivalence_counit_app G r) hK).comp
    (@isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv ((coherentMappingIso G).app K)))

variable {G} {G' : SegalGamma ⥤ SSet.{0}}

/-- The comparison is natural in the Γ-space. -/
theorem coherentComparison_natural (α : G ⟶ G') :
    coherentMapsSpace.restrictionNat (deloopingSpectrumSSet.map α) ≫ coherentComparison G =
      coherentComparison G' ≫ Functor.whiskerLeft mappingGamma (coherentFunctorPrecomp α) := by
  refine NatTrans.ext (funext fun K => ?_)
  rw [← cancel_mono ((coherentMappingIso G).hom.app K)]
  change coherentMapsSpace.restriction (deloopingSpectrumSSet.map α) K ≫
      ((coherentMapsSpace.restriction (deloopingSpectrumSSet.map (coherentBar.counit G)) K ≫
        (coherentMappingIsoAt G K).inv) ≫ (coherentMappingIsoAt G K).hom) =
    ((coherentMapsSpace.restriction (deloopingSpectrumSSet.map (coherentBar.counit G')) K ≫
      (coherentMappingIsoAt G' K).inv) ≫ coherentNat.precomp α (mappingGamma.obj K)) ≫
        (coherentMappingIsoAt G K).hom
  have h : coherentNat.precomp α (mappingGamma.obj K) ≫ (coherentMappingIsoAt G K).hom =
      (coherentMappingIsoAt G' K).hom ≫
        coherentMapsSpace.restriction (deloopingSpectrumSSet.map (coherentBarMap α)) K :=
    SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ =>
      (congrArg ofMapping (toNatTrans_precomp φ.2 α)).trans (ofMapping_source _ _)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc,
    ← coherentMapsSpace.restriction_comp]
  refine congrArg (fun g => coherentMapsSpace.restriction g K) ?_
  exact ((deloopingSpectrumSSetFunctor.map_comp _ _).symm.trans
    (congrArg deloopingSpectrumSSetFunctor.map (coherentBarMap_counit α).symm)).trans
      (deloopingSpectrumSSetFunctor.map_comp _ _)

end CobordismProgram
