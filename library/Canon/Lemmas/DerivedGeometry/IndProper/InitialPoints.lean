import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial

/-!
# Pointwise equivalences between affine prestacks

A map of prestacks that carries a strongly initial point to a strongly initial point is a pointwise
equivalence: both prestacks are corepresented, by the same algebra.

## Main results

* `DerivedGeometry.Prestack.isPointwiseEquivalence_of_isStronglyInitial`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A map that carries a strongly initial point to one is a pointwise equivalence. -/
theorem isPointwiseEquivalence_of_isStronglyInitial {X Y : Prestack k} (a : X ⟶ Y)
    {o : X.points _⦋0⦌} (ho : IsStronglyInitial o)
    (hao : IsStronglyInitial ((Hom.points a).app _ o)) : IsPointwiseEquivalence a := by
  let r : X ⟶ fibreProduct a (𝟙 Y) :=
    fibreProduct.lift (𝟙 X) a ((Category.id_comp a).trans (Category.comp_id a).symm)
  have hσ := (isPointwiseEquivalence_id Y).rlp_monomorphisms_fst a
  have hr : r ≫ fibreProduct.fst a (𝟙 Y) = 𝟙 X := fibreProduct.lift_fst _ _ _
  have hrs : r ≫ fibreProduct.snd a (𝟙 Y) = a := fibreProduct.lift_snd _ _ _
  have hro : IsStronglyInitial ((Hom.points r).app _ o) :=
    (isStronglyInitial_app_iff_of_trivialFibration hσ _).1 (by
      rw [← NatTrans.comp_app_apply, show Hom.points r ≫ Hom.points (fibreProduct.fst a (𝟙 Y)) =
        𝟙 _ from congrArg Hom.points hr]
      exact ho)
  have hsnd : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.snd a (𝟙 Y))) :=
    trivialFibrations_of_isStronglyInitial (fibreProduct.leftFibrations_snd a (𝟙 Y)) hro (by
      rw [← NatTrans.comp_app_apply, show Hom.points r ≫ Hom.points (fibreProduct.snd a (𝟙 Y)) =
        Hom.points a from congrArg Hom.points hrs]
      exact hao)
  exact hrs ▸ (isPointwiseEquivalence_of_section hr hσ).comp (isPointwiseEquivalence_of_rlp hsnd)

end DerivedGeometry.Prestack

end
