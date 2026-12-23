import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Affine open subprestacks map affinely to stacks with affine diagonal

An upward closed set of points of a prestack spans a prestack whose inclusion is a monomorphism
and a left fibration on dg points; Zariski opens are such sets.  A left fibration with a strongly
initial vertex over a base with affine slices is affine, so when the diagonal of the prestack is
affine the inclusion of an affine open, like the map of a slice under a point, is affine on dg
points.

## Main definitions and results

* `DerivedGeometry.Prestack.subprestack`, `DerivedGeometry.Prestack.subprestackMap`.
* `DerivedGeometry.isAffineMorphism_of_affine_slice`: the criterion.
* `DerivedGeometry.Prestack.isAffineMorphism_dgPointsMap_of_isStronglyInitial`: the case of
  prestacks with affine diagonal.
* `DerivedGeometry.Prestack.isAffineMorphism_dgPointsMap_subprestackMap`: affine opens.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry

/-- A left fibration with a strongly initial vertex over a base with affine slices is affine. -/
theorem isAffineMorphism_of_affine_slice {Z K : SSet.{u}} [SSet.Quasicategory K] {z : Z ⟶ K}
    (hz : SSet.leftFibrations z) {o : Z _⦋0⦌} (ho : IsStronglyInitial o)
    (hslice : IsAffineMorphism (altSlice.forget (SSet.const (z.app _ o) : Δ[0] ⟶ K))) :
    IsAffineMorphism z := by
  intro y
  have hy := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ K)
  have := hy.innerFibration
  have : SSet.Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ K)) :=
    SSet.quasicategory_of_innerFibration (altSlice.forget _)
  obtain ⟨v, hv, hvo⟩ := exists_isStronglyInitial_slice (z.app _ o)
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff _ y).1 (hslice y)
  exact (exists_isStronglyInitial_pointFibreProduct_iff z y).2
    (SSet.leftFibrations.exists_isStronglyInitial_baseChange (altSlice.leftFibrations_forget _)
      hz hv ho hvo.symm _ hw)

namespace Prestack

variable {k : Type u} [CommRing k] (X : Prestack k) {P : Set (X.points _⦋0⦌)}
  (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)

/-- The subprestack spanned by an upward closed set of points. -/
def subprestack : Prestack k :=
  ⟨Over.mk ((InfinityCat.fullSubcomplex X.points P).ι ≫ X.proj),
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι P hP) X.2⟩

/-- The inclusion of a subprestack. -/
def subprestackMap : subprestack X hP ⟶ X :=
  ObjectProperty.homMk (Over.homMk (InfinityCat.fullSubcomplex X.points P).ι rfl)

/-- The inclusion of a subprestack is a left fibration on dg points. -/
theorem leftFibrations_dgPointsMap_subprestackMap :
    SSet.leftFibrations (dgPointsMap (subprestackMap X hP)) :=
  leftFibrations_dgPointsMap _ (leftFibrations_fullSubcomplex_ι P hP)

/-- The inclusion of a subprestack is a monomorphism on dg points. -/
theorem mono_dgPointsMap_subprestackMap : Mono (dgPointsMap (subprestackMap X hP)) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
    (isPullback_dgPointsMap (subprestackMap X hP))
    (MorphismProperty.monomorphisms.infer_property
      (InfinityCat.fullSubcomplex X.points P).ι)

variable {X} [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hdiag : HasAffineDiagonal X.proj)

include hT hdiag in
/-- Over a prestack with affine diagonal, a left fibration of dg points out of a prestack with a
strongly initial point is affine. -/
theorem isAffineMorphism_dgPointsMap_of_isStronglyInitial {U : Prestack k} (j : U ⟶ X)
    (hj : SSet.leftFibrations (dgPointsMap j)) (hU : ∃ x : U.points _⦋0⦌, IsStronglyInitial x) :
    IsAffineMorphism (dgPointsMap j) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hX : SSet.leftFibrations (dgPoints.algebra X) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2
  have := hX.innerFibration
  have : SSet.Quasicategory (dgPoints X : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration (dgPoints.algebra X)
  obtain ⟨o, ho⟩ :=
    (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_dgPoints_fst hT U)).2 hU
  exact isAffineMorphism_of_affine_slice hj ho
    (isAffineMorphism_forget_dgPoints hT hdiag _)

include hT hdiag in
/-- **The inclusion of an affine open is affine** on dg points. -/
theorem isAffineMorphism_dgPointsMap_subprestackMap (hP' : IsAffineSubprestack P) :
    IsAffineMorphism (dgPointsMap (subprestackMap X hP)) :=
  isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag _
    (leftFibrations_dgPointsMap_subprestackMap X hP) hP'

end Prestack

end DerivedGeometry
