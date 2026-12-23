import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Restriction
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothCover

/-!
# The restriction clauses of smooth descent

Given flat descent of modules over semifree algebras, restriction of quasi-coherent sheaves on a
prestack with a smooth atlas to the Čech nerve of the atlas, and to the affines smooth over the
prestack, are equivalences: in the slice over each dg point the atlas is a flat cover, so
sections descend to the dg points it covers, globally and in each such slice.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_cechNerve_of_flatDescent`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffines_of_flatDescent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (toBase)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    CommDGAlgCat.IsFaithfullyFlatMap φ →
    ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
      IsAugmentedCechConerve (algebraEdge φ) X →
      X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
        InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
          (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
  (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)
  (hv : Prestack.IsSmoothAtlas Y v)

include hT hflat hv

/-- **Čech descent for a smooth atlas**, given flat descent over semifree algebras. -/
theorem Prestack.isEquivalence_diagramRestriction_cechNerve_of_flatDescent :
    InfinityCat.IsEquivalence
      (Prestack.diagramRestriction Y (cechNerve.augmentation (atlasPoints.proj v))) := by
  refine Prestack.isEquivalence_diagramRestriction_strictCechNerve Y
    (Prestack.leftFibrations_pathReplacement_proj _) ?_
  rw [fullSubcomplex_imageVertices_toBase, Prestack.imageVertices_pathReplacement_atlasPoints,
    ← fullSubcomplex_imageVertices_toBase]
  exact Prestack.descends_coveredPoints hflat Y _ fun x R hR =>
    ⟨ι, Prestack.exists_smooth_cover hT Y v hv x hR⟩

/-- **Descent to the atlas in the slice over a dg point**, given flat descent over semifree
algebras. -/
theorem Prestack.descends_atlas_slice (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Descends (moduleFamilyProj k)
      (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})) ≫
        baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex _ (imageVertices
        (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))))).ι := by
  obtain ⟨R, hR⟩ : ∃ R, algebraVertex R = (dgPoints.algebra Y).app _ z :=
    ⟨algebraOf _, algebraVertex_algebraOf _⟩
  have hzR : SSet.const z ≫ dgPoints.algebra Y =
      (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k) := by rw [hR, SSet.const_comp]
  have h := Prestack.descends_coveredPoints_slice hflat Y
    (imageVertices (toBase (sliceUnion.proj v) (dgPoints.point Y))) z hzR
    ⟨ι, Prestack.exists_smooth_cover hT Y v hv z hzR⟩
  have hset : InfinityCat.fullSubcomplex (altSlice (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))
      (imageVertices (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
        (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))))) =
      InfinityCat.fullSubcomplex _ {a | (altSlice.forget
        (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _ a ∈
          imageVertices (toBase (sliceUnion.proj v) (dgPoints.point Y))} :=
    (fullSubcomplex_imageVertices_toBase _ _).trans
      (Subfunctor.ext (funext fun n => Set.ext fun a => forall_congr' fun w => by
        rw [← NatTrans.naturality_apply]
        rfl))
  rw [hset]
  exact h

/-- **Descent to the affines smooth over a prestack with a smooth atlas**, given flat descent
over semifree algebras. -/
theorem Prestack.isEquivalence_diagramRestriction_smoothAffines_of_flatDescent :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y (Prestack.smoothAffines Y).ι) :=
  Prestack.isEquivalence_diagramRestriction_smoothAffines hT hv.1
    (Prestack.descends_coveredPoints hflat Y _ fun x _ hR =>
      ⟨ι, Prestack.exists_smooth_cover hT Y v hv x hR⟩) fun z _ =>
    Prestack.descends_atlas_slice hT hflat Y v hv z

end DerivedGeometry

end
