import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechClause
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Proofs.SmoothMaps

/-!
# Restriction to the Čech nerve of a smooth atlas and to the smooth affines

Over a field of characteristic zero dg algebras model animated algebras and modules satisfy flat
descent, so sheaves on a prestack with a smooth atlas restrict isomorphically to the Čech nerve of
the atlas and to the affines smooth over the prestack, also with the smooth maps only when the
diagonal is affine.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_cechNerve_proved`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffines_proved`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_proved`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat Opposite

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Restriction along a Čech conerve of a faithfully flat map is an equivalence. -/
theorem isEquivalence_restrict_levelInclusion {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : R.1 ⟶ S.1} (hφ : CommDGAlgCat.IsFaithfullyFlatMap φ)
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
    (hX : IsAugmentedCechConerve (algebraEdge φ) X)
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)) :=
  (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1

namespace Prestack

variable (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)

/-- **Sheaves descend along the Čech nerve of a smooth atlas.** -/
theorem isEquivalence_diagramRestriction_cechNerve_proved (hv : IsSmoothAtlas Y v) :
    InfinityCat.IsEquivalence
      (diagramRestriction Y (cechNerve.augmentation (atlasPoints.proj v))) :=
  isEquivalence_diagramRestriction_cechNerve_of_flatDescent (isEquivalence_toAnimated k)
    (fun _ _ _ hφ => isEquivalence_restrict_levelInclusion hφ) Y v hv

/-- **Sheaves are determined by the affines smooth over a prestack with a smooth atlas.** -/
theorem isEquivalence_diagramRestriction_smoothAffines_proved (hv : IsSmoothAtlas Y v) :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffines Y).ι) :=
  isEquivalence_diagramRestriction_smoothAffines_of_flatDescent (isEquivalence_toAnimated k)
    (fun _ _ _ hφ => isEquivalence_restrict_levelInclusion hφ) Y v hv

/-- **Sheaves are determined by the smooth maps between the affines smooth over a prestack**
with affine diagonal and a smooth atlas. -/
theorem isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_proved
    (hdiag : HasAffineDiagonal Y.proj) (hv : IsSmoothAtlas Y v) :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι) :=
  isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_flatDescent
    (isEquivalence_toAnimated k) (fun _ _ _ hφ => isEquivalence_restrict_levelInclusion hφ) Y hdiag
    v hv

omit ι v in
/-- **Sheaves on an Artin stack are determined by the smooth maps between smooth affines.** -/
theorem isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack
    (hY : IsArtinStack Y) :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι) := by
  obtain ⟨-, hdiag, κ, hκ, u, hu⟩ := hY
  have := hκ
  exact isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_proved Y u hdiag hu

end Prestack

end DerivedGeometry
