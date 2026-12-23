import Canon.Bridge.Proofs.InfinityCat.SymMonLocalizationUnique
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Existence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso

/-!
# Every derived category of representations is the localisation of all tuples

The derived category of representations exists as a localisation of all tuples of complexes of
comodules at the quasi-isomorphisms.  Symmetric monoidal functors out of the tuples whose
underlying maps are localisations at the quasi-isomorphisms differ by an equivalence, so every
symmetric monoidal derived category of representations is such a localisation.

## Main results

* `DerivedGeometry.ComoduleTuple.isLocalizationAt_fibreMap`;
* `DerivedGeometry.ComoduleTuple.isLocalizationAt_quasiIsos`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The map of underlying infinity-categories of a derived category of representations is its
restriction. -/
theorem isLocalizationAt_fibreMap (hl : l ≫ p = proj k H)
    (hd : IsDerivedRepresentationCategory k H p l) :
    IsLocalizationAt (· ∈ quasiIsoEdges (k := k) (H := H)) (fibreMap l hl (NFin.pt 1)) := by
  obtain ⟨l₀, hl₀, hloc⟩ := hd
  have : Quasicategory (underlying p : SSet.{u + 1}) := hloc.1
  have : Quasicategory (underlying (proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  have e : fibreMap l hl (NFin.pt 1) = l₀ := by
    rw [← cancel_mono (underlying p).ι, hl₀]
    exact Straightening.fibreMap_ι l hl _
  rw [e]
  exact isLocalizationAt_mem_of_isLocalization hloc

/-- **Every derived category of representations is the localisation of all tuples at the
quasi-isomorphisms.** -/
theorem isLocalizationAt_quasiIsos (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l) (hd : IsDerivedRepresentationCategory k H p l) :
    IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k H)) l := by
  obtain ⟨L', p', l', hL', hp', hl', hd', hloc'⟩ := exists_isDerivedRepresentationCategory k H
  exact isLocalizationAt_of_underlying (isCoCartesianFibration_proj k H) hp' hl'
    (isLocalizationAt_comoduleTupleQuasiIsos hloc')
    (isLocalizationAt_fibreMap hl'.1 hd') hp hl
    (invertsEdges_of_isDerivedRepresentationCategory hp hl hd) (isLocalizationAt_fibreMap hl.1 hd)

end DerivedGeometry.ComoduleTuple
