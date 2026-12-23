import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.ConstantSections
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# D-modules on a constant prestack

The constant prestack with a space `K` as value has the points of `K` over every algebra.  A
D-module on it is a map from `K` to the D-modules on the point, and the pullback of a D-module from
the point is the constant map.

## Main definitions and results

* `ComplementaryLemmas.ContractiblePrestack.constantPrestack`
* `ComplementaryLemmas.ContractiblePrestack.exists_iso_dmod_constantPrestack`
* `ComplementaryLemmas.ContractiblePrestack.isFullyFaithful_constFunctor_dmod`: if the pullback from the
  point is fully faithful, so are constant maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

variable (k : Type u) [CommRing k] (K : SSet.{u + 1}) [KanComplex K]

/-- The constant prestack with the space `K` as value. -/
def constantPrestack : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) K), FurtherTheory.IntegralKernel.leftFibrations_fst _ _⟩

/-- The value in `K` of a dg point of the de Rham prestack. -/
def spaceValue : (dgPoints (deRham (constantPrestack k K)) : SSet.{u + 1}) ⟶ K :=
  (dgPoints (deRham (constantPrestack k K))).ι ≫ fst _ _ ≫
    (fibreProduct (constantPrestack k K).proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ ≫
      snd _ _

/-- A dg point of the de Rham prestack of the point with a value in `K`. -/
def withValue : (dgPoints (deRham (point k)) : SSet.{u + 1}) ⊗ K ⟶
    (dgPoints (deRham (constantPrestack k K)) : SSet.{u + 1}) where
  app _ := ↾fun z => ⟨(⟨((z.1.1.1.1.1, z.2), z.1.1.1.1.2), z.1.1.1.2⟩, z.1.1.2), z.1.2⟩
  naturality _ _ _ := rfl

variable [Algebra ℚ k]

/-- **D-modules on a constant prestack are the maps from its value to the D-modules on the point**,
and the pullback from the point gives the constant maps. -/
theorem exists_iso_dmod_constantPrestack :
    ∃ Φ : (ihom K).obj (DMod (point k) : SSet.{u + 1}) ≅
        (DMod (constantPrestack k K) : SSet.{u + 1}), constFunctor K _ ≫ Φ.hom =
      underlyingPullback (deRhamMap (toPoint (constantPrestack k K))) := by
  have : Quasicategory (sectionsAt (moduleFamilyProj k)
      (dgPoints.algebra (deRham (point k)) ▷ NFin.{u + 1}) (NFin.pt 1) : SSet.{u + 1}) :=
    quasicategory_qcoh (deRham (point k))
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  obtain ⟨Φ, hΦ⟩ := exists_iso_spaceSections (q := moduleFamilyProj k)
    (G := dgPoints.algebra (deRham (point k)) ▷ NFin.{u + 1})
    (G' := dgPoints.algebra (deRham (constantPrestack k K)) ▷ NFin.{u + 1}) (t := NFin.pt 1)
    (dgPointsMap (deRhamMap (toPoint (constantPrestack k K)))) (spaceValue k K)
    (by rw [← comp_whiskerRight, dgPointsMap_algebra]) (withValue k K) rfl rfl
  exact ⟨Φ, hΦ _ (RanContractible.whiskerLeft_underlyingPullback_family _)⟩

/-- If the pullback from the point to a constant prestack is fully faithful, so are constant maps
to the D-modules on the point. -/
theorem isFullyFaithful_constFunctor_dmod
    (h : InfinityCat.IsFullyFaithful
      (underlyingPullback (deRhamMap (toPoint (constantPrestack k K))))) :
    InfinityCat.IsFullyFaithful (constFunctor K (DMod (point k) : SSet.{u + 1})) := by
  obtain ⟨Φ, hΦ⟩ := exists_iso_dmod_constantPrestack k K
  have := quasicategory_qcoh (deRham (point k))
  have := quasicategory_qcoh (deRham (constantPrestack k K))
  rw [← Iso.eq_comp_inv] at hΦ
  rw [hΦ]
  exact isFullyFaithful_comp_of_quasicategory h
    (isEquivalence_of_isIso Φ.inv).isFullyFaithful_mapSpace

end ComplementaryLemmas.ContractiblePrestack

end
