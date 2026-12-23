import Canon.Bridge.Proofs.InfinityCat.CatColimits.MapCoconeLeg
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Colimits of infinity-categories from localisations of elements

If the cocone of a localisation of the elements at the transport edges is a colimit cocone, then
a diagram of infinity-categories has a colimit, and its colimit is the localisation of the
elements at the coCartesian edges, compatibly with the legs.

## Main results

* `InfinityCat.exists_diagramColimit_of_localization`

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.
-/

universe v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w})

/-- A cocone of a map out of the elements that is a colimit cocone gives a colimit, with the map
as legs. -/
theorem exists_diagramColimit_of_mapCocone {T : CatObj.{w}} (i : catElements p ⟶ T.carrier)
    (hi : InvertsTransport p i)
    (hcol : InfinityCat.IsColimitCocone (mapCocone p i hi)
      (CoherentNerve.vertexOf (C := CatObj.{w}) T)) :
    ∃ (c : DiagramColimit p) (a : T.carrier ⟶ (CatInfty.obj c.apex).obj),
      IsEquivalence a ∧ ∀ k : K _⦋0⦌,
        (catElements.inclusion p k ≫ i) ≫ a = (CatInfty.functor (c.leg ⟨k⟩)).hom := by
  obtain ⟨c, hc, hT⟩ := exists_coconeCylinder_eq (p := p) (mapCocone p i hi)
    (CoherentNerve.vertexOf (C := CatObj.{w}) T) (ι₀_mapCocone p i hi) (ι₁_mapCocone p i hi)
  have : Quasicategory T.carrier := T.toQCat.property
  refine ⟨⟨c, IsColimitCocone.sset (by rw [hc, hT]; exact hcol)⟩,
    eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hT.symm), ?_,
    fun k => (functor_coconeLeg_mapCocone p i hi k c hc hT).symm⟩
  exact (congrArg (fun v => (CatInfty.obj v).obj) hT.symm).rec
    (motive := fun Y h => IsEquivalence (eqToHom h : T.carrier ⟶ Y))
    (isEquivalence_of_isIso (𝟙 T.carrier))

/-- **A diagram of infinity-categories has a colimit that is the localisation of its elements at
the coCartesian edges**, as soon as the cocone of every such localisation is a colimit cocone. -/
theorem exists_diagramColimit_of_localization
    (h : ∀ (T : CatObj.{w}) (i : catElements p ⟶ T.carrier) (hi : InvertsTransport p i),
      LocalizationExistence.LiftsInverting (IsTransportEdge CatObj.forget p) i →
        InfinityCat.IsColimitCocone (mapCocone p i hi)
          (CoherentNerve.vertexOf (C := CatObj.{w}) T)) :
    ∃ (c₀ : DiagramColimit p) (i₀ : catElements p ⟶ (CatInfty.obj c₀.apex).obj),
      IsLocalization (SSet.uliftFunctor.{v, w}.map i₀)
        {f | IsCoCartesianEdge (catElements.proj p) f.down} ∧
      ∀ k : K _⦋0⦌, AreNaturallyEquivalent (catElements.inclusion p k ≫ i₀)
        (CatInfty.functor (c₀.leg ⟨k⟩)).hom := by
  obtain ⟨L, i, hL, hS, hlift, hloc⟩ :=
    CatTransfer.exists_isLocalization_uliftMap.{w, v} (IsTransportEdge CatObj.forget p)
  let T : CatObj.{w} := (⟨L, hL⟩ : SSet.QCat.{w})
  obtain ⟨c, a, ha, hleg⟩ := exists_diagramColimit_of_mapCocone p (T := T) i hS (h T i hS hlift)
  refine ⟨c, i ≫ a, ?_, fun k => ?_⟩
  · refine (congrArg (fun F => IsLocalization F _)
      (CategoryTheory.Functor.map_comp SSet.uliftFunctor.{v, w} i a)).mpr ?_
    refine CatTransfer.isLocalization_comp_isEquivalence ?_ (CatTransfer.isEquivalence_uliftMap ha)
    have hs : {f : (SSet.uliftFunctor.{v, w}.obj (catElements p)) _⦋1⦌ |
        IsCoCartesianEdge (catElements.proj p) f.down} =
          {f | IsTransportEdge CatObj.forget p f.down} :=
      Set.ext fun f => isCoCartesianEdge_iff_isTransportEdge p
    exact hs ▸ hloc
  · exact (congrArg (fun F => AreNaturallyEquivalent F _)
      ((Category.assoc _ i a).symm.trans (hleg k))).mpr (areNaturallyEquivalent_refl _)

end InfinityCat
