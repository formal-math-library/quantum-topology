import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.DerivedGeometry.MappingPrestack.Statements
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SectionsExistence
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.AffineIntersections
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable

/-!
# Mapping prestacks: the global sections of the structure sheaf exist

Over a field of characteristic zero, on a prestack with a finite cover by affine opens with affine
pairwise intersections quasi-coherent sheaves have small mapping spaces, so pullback from the
point, a functor out of a presentable infinity-category that preserves small colimits, has a
right adjoint value at the unit.

## Main results

* `DerivedGeometry.mappingPrestack_exists_sections`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

/-- **The global sections of the structure sheaf exist**, on a prestack with a finite cover by
affine opens with affine pairwise intersections.

Route: sheaves on such a prestack have small mapping spaces by descent of modules along basic
covers; then the adjoint functor theorem for pullback from the point. -/
theorem mappingPrestack_exists_sections (k : Type u) [Field k] [CharZero k] (Z : Prestack k)
    (f : Z ⟶ Prestack.point k)
    (hcov : HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj) :
    ∃ (O : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
        (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
      IsUnitVertex (Prestack.qcohProj Z) O.1 ∧
        IsRightAdjointValueAt (Prestack.underlyingPullback f) O s := by
  have := quasicategory_dgAlgebra k
  obtain ⟨y, hy⟩ := Prestack.exists_isStronglyInitial_point (k := k)
  exact Prestack.exists_unitVertex_sections.{u} (isCoCartesianFamily_moduleFamilyProj k) f
    (fun _ => (Prestack.isCompactlyGenerated_of_isStronglyInitial hy).isPresentable)
    (Prestack.hasSmallFillers_qcoh_of_affineIntersectionCover (isEquivalence_toAnimated k)
      descends_unitArrows_toAnimated hcov)
    (Prestack.preservesSmallColimits_underlyingPullback_field f)

end DerivedGeometry
