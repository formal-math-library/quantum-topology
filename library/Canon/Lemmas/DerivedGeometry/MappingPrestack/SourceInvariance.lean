import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreExchange
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Mapping stacks and maps that derived stacks do not see

Maps from a prestack into a derived stack do not change when the prestack is replaced by one with
the same maps into all derived stacks.

## Main results

* `DerivedGeometry.isEquivalenceOver_precomp_of_isLocalAlong`
-/

universe u

open CategoryTheory Limits Simplicial SSet SSet.ArrowRetraction InfinityCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {N N' W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Mapping stacks along a map that all derived stacks are local along.** -/
theorem isEquivalenceOver_precomp_of_isLocalAlong (e : N' ⟶ N) (hN' : leftFibrations N'.hom)
    (hN : leftFibrations N.hom)
    (he : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), IsDerivedStack V → IsLocalAlong e V)
    (hW : IsDerivedStack W) :
    IsEquivalenceOver (mappingFibration N W).hom (mappingFibration N' W).hom
      (precomp e W).left := by
  have := animatedAlgebras.quasicategory k
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (leftFibrations_hom hW.1)
    (leftFibrations_hom hW.1) _ fun a => ?_
  let M := mappingFibration (Over.mk (sliceEnd a)) W
  have hM : IsDerivedStack M := isDerivedStack_mappingFibration_of_isEquivalence
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (leftFibrations_sliceEnd a) hW
  have := hM.1.kanComplex_mapOver N'.hom
  have := hM.1.kanComplex_mapOver N.hom
  exact isWeakEquivalence_fibre_precomp_of_slice e hN a
    ((isEquivalence_iff_isWeakEquivalence _).1
      ((isLocalAlong_iff_isEquivalence_precomp e M).1 (he M hM)))
    (isWeakEquivalence_precomp_constTriple N'.hom hN' _ W.hom)

end DerivedGeometry

end
