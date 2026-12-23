import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice

/-!
# Slices over a prestack with affine diagonal are affine, over any commutative ring

A left fibration on points from a slice to a prestack with affine diagonal is affine, and so is
its base change to the path replacement of any map (Ben-Zvi, Francis and Nadler, proof of
Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.isAffineMorphism_points_slice_and_baseChange`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A left fibration from a slice to a prestack with affine diagonal and its base change to a path
replacement are affine left fibrations on points. -/
theorem isAffineMorphism_points_slice_and_baseChange {X Y Z : Prestack k} (f : X ⟶ Y)
    (hdiag : HasAffineDiagonal Y.proj) (π : Z ⟶ Y) (z : Z.points _⦋0⦌)
    (hπ : leftFibrations (Hom.points π)) :
    let u := pointSlice.toBase Z z ≫ π
    leftFibrations (Hom.points u) ∧ IsAffineMorphism (Hom.points u) ∧
      leftFibrations (Hom.points (fibreProduct.toPathReplacement u f)) ∧
        IsAffineMorphism (Hom.points (fibreProduct.toPathReplacement u f)) := by
  intro u
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pathReplacement f)
  have hu : leftFibrations (Hom.points u) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (pointSlice.leftFibrations_points Z z) hπ
  have ha : IsAffineMorphism (Hom.points u) :=
    isAffineMorphism_of_affine_slice hu (InfinityCat.HomInitial.isStronglyInitial_identity z)
      (isAffineMorphism_forget_of_hasAffineDiagonal Y.property hdiag
        animatedAlgebras.exists_isStronglyInitial_slices _)
  have hsq := isPullback_points_toPathReplacement u f
  exact ⟨hu, ha, MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hu,
    ha.of_isPullback hsq.flip (pathReplacement.leftFibrations_points f)⟩

end DerivedGeometry.Prestack
