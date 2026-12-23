import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalLimits
import Canon.Lemmas.DerivedGeometry.DGCatCont.MappingSpace
import Canon.Lemmas.InfinityCat.Limits.PreservesSmallLimitsCalculus
import Canon.Lemmas.FurtherNotions.SheafLimits.StrictIso

/-!
# `QCoh` carries colimits of prestacks to limits

For a DG category `C` the linear functors from `C` to the modules over the dg algebras that
preserve small colimits make up a prestack.  The maps from a prestack `Z` to it are the linear
functors from `C` to the sheaves on `Z` that preserve small colimits.  So `QCoh` has a left
adjoint, and preserves small limits.

## Main results

* `DerivedGeometry.exists_preservesSmallLimits_qcohFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite InfinityCat FurtherNotions.SheafLimits

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **`QCoh` carries colimits of prestacks to limits of DG categories.** -/
theorem exists_preservesSmallLimits_qcohFunctor (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}),
      InfinityCat.PreservesSmallLimits.{w} (qcohFunctor h) := by
  refine ⟨fun Y => (LinearSheaves.isStableCategory_qcoh Y).quasicategory, ?_⟩
  have : ∀ Y Z : (Prestack k)ᵒᵖ, KanComplex (sHom Y Z) := fun Y Z =>
    SSet.kanComplex_overSHom Z.unop.obj Y.unop.obj Y.unop.property
  have : Quasicategory (SimplicialNerve (Prestack k)ᵒᵖ) :=
    CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (prestacks k).op :=
    quasicategory_of_iso (CoherentNerve.opNerveIso (Prestack k))
  obtain ⟨s, hs⟩ := exists_section k
  refine InfinityCat.PreservesSmallLimits.iso_comp (CoherentNerve.opNerveIso (Prestack k)).symm
    (preservesSmallLimits_mapOfEnriched_of_universal (sheafFunctor k) fun C => ?_)
  obtain ⟨E, hE, Φ, hΦ⟩ := exists_strictIso C hs
  obtain ⟨P, e, he⟩ := exists_prestack_of_leftFibrations hT hE
  obtain ⟨ξ, hξ⟩ := hΦ P e
  refine ⟨op P, ξ, fun Z => ?_⟩
  have h := ((he Z.unop).comp ((HigherCat.isWeakEquivalence_of_isIso (Φ Z.unop).hom).comp
    (isWeakEquivalence_strictMaps hs C Z.unop)))
  exact (hξ Z.unop) ▸ h

end DerivedGeometry
