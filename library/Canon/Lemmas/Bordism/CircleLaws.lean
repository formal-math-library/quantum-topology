/-
The laws of a commutative Frobenius algebra for the structure maps which a two-dimensional
topological quantum field theory induces on its value on the circle.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Frobenius.Hom
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.CategoryTheory.InducedAlgebra
import Canon.Lemmas.Frobenius.IsStructure
import Canon.Lemmas.Bordism.CircleLaws.Basic

/-!
# The Frobenius algebra laws on the circle

The relations between the disc, the pair of pants and their reverses in the bordism category
give the laws of a commutative Frobenius algebra for the product, the unit, the coproduct and
the counit which a two-dimensional theory `Z` induces on `Z(S¹)`.

## Main results

* `BordismB.TQFT.circleMul_assoc` and the lemmas after it: associativity, the unit laws,
  commutativity, coassociativity, the counit laws and the two Frobenius laws.
* `BordismB.TQFT.isStructure_circle`: the four maps form a Frobenius algebra structure
  (`FrobeniusAlgebra.IsStructure`).
* `BordismB.TQFT.isHom_app_circle`: the component at the circle of a morphism of theories is a
  homomorphism of Frobenius algebras.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

section Laws

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The product on the circle is associative. -/
theorem circleMul_assoc :
    Z.circleMul ∘ₗ Z.circleMul.rTensor (Z.obj circle) =
      Z.circleMul ∘ₗ Z.circleMul.lTensor (Z.obj circle) ∘ₗ
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).toLinearMap :=
  Z.toFunctor.inducedMul_assoc (Hom.mk pants) mk_pants_whiskerRight_comp_mk_pants

/-- The unit on the circle is a left unit of the product. -/
theorem circleMul_comp_rTensor_circleUnit :
    Z.circleMul ∘ₗ Z.circleUnit.rTensor (Z.obj circle) =
      (TensorProduct.lid k (Z.obj circle)).toLinearMap :=
  Z.toFunctor.inducedMul_inducedUnit_left (Hom.mk pants) (Hom.mk disc)
    mk_disc_whiskerRight_comp_mk_pants

/-- The unit on the circle is a right unit of the product. -/
theorem circleMul_comp_lTensor_circleUnit :
    Z.circleMul ∘ₗ Z.circleUnit.lTensor (Z.obj circle) =
      (TensorProduct.rid k (Z.obj circle)).toLinearMap :=
  Z.toFunctor.inducedMul_inducedUnit_right (Hom.mk pants) (Hom.mk disc)
    whiskerLeft_mk_disc_comp_mk_pants

/-- The product on the circle is commutative. -/
theorem circleMul_comp_comm :
    Z.circleMul ∘ₗ (TensorProduct.comm k (Z.obj circle) (Z.obj circle)).toLinearMap =
      Z.circleMul :=
  Z.toFunctor.inducedMul_comm (Hom.mk pants) braiding_hom_comp_mk_pants

/-- The coproduct on the circle is coassociative. -/
theorem circleComul_coassoc :
    (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).toLinearMap ∘ₗ
        Z.circleComul.rTensor (Z.obj circle) ∘ₗ Z.circleComul =
      Z.circleComul.lTensor (Z.obj circle) ∘ₗ Z.circleComul :=
  Z.toFunctor.inducedComul_coassoc (Hom.mk copants) mk_copants_comp_whiskerLeft_mk_copants

/-- The counit on the circle is a left counit of the coproduct. -/
theorem rTensor_circleCounit_comp_circleComul :
    Z.circleCounit.rTensor (Z.obj circle) ∘ₗ Z.circleComul =
      TensorProduct.mk k k (Z.obj circle) 1 :=
  Z.toFunctor.rTensor_inducedCounit_comp_inducedComul (Hom.mk copants) (Hom.mk cap)
    mk_copants_comp_mk_cap_whiskerRight

/-- The counit on the circle is a right counit of the coproduct. -/
theorem lTensor_circleCounit_comp_circleComul :
    Z.circleCounit.lTensor (Z.obj circle) ∘ₗ Z.circleComul =
      (TensorProduct.mk k (Z.obj circle) k).flip 1 :=
  Z.toFunctor.lTensor_inducedCounit_comp_inducedComul (Hom.mk copants) (Hom.mk cap)
    mk_copants_comp_whiskerLeft_mk_cap

/-- The first Frobenius law on the circle. -/
theorem circleComul_comp_circleMul_eq_rTensor :
    Z.circleComul ∘ₗ Z.circleMul =
      Z.circleMul.rTensor (Z.obj circle) ∘ₗ
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm.toLinearMap ∘ₗ
          Z.circleComul.lTensor (Z.obj circle) :=
  Z.toFunctor.inducedComul_comp_inducedMul_eq_rTensor (Hom.mk pants) (Hom.mk copants)
    mk_pants_comp_mk_copants

/-- The second Frobenius law on the circle. -/
theorem circleComul_comp_circleMul_eq_lTensor :
    Z.circleComul ∘ₗ Z.circleMul =
      Z.circleMul.lTensor (Z.obj circle) ∘ₗ
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).toLinearMap ∘ₗ
          Z.circleComul.rTensor (Z.obj circle) :=
  Z.toFunctor.inducedComul_comp_inducedMul_eq_lTensor (Hom.mk pants) (Hom.mk copants)
    mk_pants_comp_mk_copants_eq_whiskerRight

end Laws

section Structure

variable {k : Type u} [CommRing k]

/-- The product, the unit, the coproduct and the counit which a two-dimensional theory induces
on its value on the circle form a Frobenius algebra structure. -/
theorem isStructure_circle (Z : TQFT 1 (ModuleCat.{u} k)) :
    FrobeniusAlgebra.IsStructure Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit :=
  FrobeniusAlgebra.IsStructure.intro Z.circleMul_assoc Z.circleMul_comp_rTensor_circleUnit
    Z.circleMul_comp_lTensor_circleUnit Z.circleComul_coassoc
    Z.rTensor_circleCounit_comp_circleComul Z.lTensor_circleCounit_comp_circleComul
    Z.circleComul_comp_circleMul_eq_rTensor Z.circleComul_comp_circleMul_eq_lTensor

/-- The component at the circle of a morphism of two-dimensional theories is a homomorphism of
the Frobenius algebras induced on the values on the circle. -/
theorem isHom_app_circle (F G : TQFT 1 (ModuleCat.{u} k)) (η : F ⟶ G) :
    FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
      G.circleMul G.circleUnit G.circleComul G.circleCounit (η.hom.hom.app circle).hom := by
  let τ : F.toFunctor ⟶ G.toFunctor := η.hom.hom
  have _ : NatTrans.IsMonoidal τ := η.hom.isMonoidal
  exact ⟨isStructure_circle F, isStructure_circle G,
    NatTrans.IsMonoidal.app_comp_inducedMul τ (Hom.mk pants),
    NatTrans.IsMonoidal.app_comp_inducedUnit τ (Hom.mk disc),
    NatTrans.IsMonoidal.inducedComul_comp_app τ (Hom.mk copants),
    NatTrans.IsMonoidal.inducedCounit_comp_app τ (Hom.mk cap)⟩

end Structure

end TQFT

end BordismB
