import Canon.CobordismProgram.DeloopingSpectrum
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Lemmas.HigherCat.Discrete

/-!
# The Γ-space of maps into a spectrum

A spectrum `K` gives the Γ-space whose value at `⟨r⟩` is the space of maps to `K` from the
spectrum of the discrete Γ-space of pointed maps out of `⟨r⟩`; a pointed map of finite sets acts by
restriction.

## Main definitions

* `CobordismProgram.representableGamma r`: the discrete Γ-space of the maps out of `⟨r⟩`.
* `CobordismProgram.mappingGamma`: the Γ-space of maps into a spectrum, functorially.
-/

open CategoryTheory Opposite HigherCat

namespace CobordismProgram

/-- The discrete Γ-space of the pointed maps out of `⟨r⟩`. -/
abbrev representableGamma (r : SegalGamma) : SegalGamma ⥤ SSet.{0} :=
  coyoneda.obj (op r) ⋙ discrete

/-- Composition with a pointed map, on the discrete Γ-spaces of maps out of finite sets. -/
abbrev representableGammaMap {r s : SegalGamma} (f : r ⟶ s) :
    representableGamma s ⟶ representableGamma r :=
  Functor.whiskerRight (coyoneda.map f.op) discrete

/-- The spectrum of the pointed maps out of `⟨r⟩`. -/
noncomputable abbrev representableSpectrum (r : SegalGamma) : SSet.Spectrum.{0} :=
  deloopingSpectrumSSet (representableGamma r)

/-- The map of spectra of composition with a pointed map. -/
noncomputable abbrev representableSpectrumMap {r s : SegalGamma} (f : r ⟶ s) :
    representableSpectrum s ⟶ representableSpectrum r :=
  deloopingSpectrumSSet.map (representableGammaMap f)

/-- Composition with the identity, on the spectra of maps out of finite sets. -/
theorem representableSpectrumMap_id (r : SegalGamma) :
    representableSpectrumMap (𝟙 r) = 𝟙 (representableSpectrum r) := by
  refine Eq.trans (congrArg deloopingSpectrumSSetFunctor.map ?_)
    (deloopingSpectrumSSetFunctor.map_id (representableGamma r))
  change Functor.whiskerRight (coyoneda.map (𝟙 (op r))) discrete = _
  rw [coyoneda.map_id]
  exact Functor.whiskerRight_id' discrete

/-- Composition with a composite, on the spectra of maps out of finite sets. -/
theorem representableSpectrumMap_comp {r s t : SegalGamma} (f : r ⟶ s) (g : s ⟶ t) :
    representableSpectrumMap (f ≫ g) =
      representableSpectrumMap g ≫ representableSpectrumMap f := by
  refine Eq.trans (congrArg deloopingSpectrumSSetFunctor.map ?_)
    (deloopingSpectrumSSetFunctor.map_comp _ _)
  change Functor.whiskerRight (coyoneda.map (g.op ≫ f.op)) discrete = _
  rw [coyoneda.map_comp]
  exact Functor.whiskerRight_comp _ _ discrete

/-- The Γ-space of maps into a spectrum, as a functor of the spectrum. -/
noncomputable def mappingGamma : SSet.Spectrum.{0} ⥤ SegalGamma ⥤ SSet.{0} where
  obj K :=
    { obj := fun r => coherentMapsSpace (representableSpectrum r) K
      map := fun f => coherentMapsSpace.restriction (representableSpectrumMap f) K
      map_id := fun r => by
        rw [representableSpectrumMap_id, coherentMapsSpace.restriction_id]
      map_comp := fun f g => by
        rw [representableSpectrumMap_comp, coherentMapsSpace.restriction_comp] }
  map h :=
    { app := fun r => coherentMapsSpace.map (representableSpectrum r) h
      naturality := fun r s f =>
        coherentMapsSpace.restriction_map (representableSpectrumMap f) h }
  map_id K := by
    refine NatTrans.ext (funext fun r => ?_)
    exact (coherentMapsFunctor (representableSpectrum r)).map_id K
  map_comp g g' := by
    refine NatTrans.ext (funext fun r => ?_)
    exact (coherentMapsFunctor (representableSpectrum r)).map_comp g g'

end CobordismProgram
