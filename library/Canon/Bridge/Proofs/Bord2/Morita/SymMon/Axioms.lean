/-
Opposite algebras give a symmetric monoidal homomorphism of the Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.HomData

/-!
# The axioms of the comparison

Both sides of each equation of `Canon.SymmetricMonoidalHomomorphism` for `Canon.Bridge.opMoritaData`
are maps between composites of marked companions that carry marked elements to marked elements,
so they are equal.

## Main definitions

* `Canon.Bridge.opMoritaHom k`: the homomorphism.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Canon.Bridge

open SymmetricMonoidalBicategoryData
open _root_.Morita.Alg2 (ext_marked)

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

variable {k : Type u} [CommRing k]

theorem opMoritaData_hta1 (a b c d : Alg2 k) :
    @SymmetricMonoidalHomomorphismData.HTA1 (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaData k) a b c d := by
  unfold SymmetricMonoidalHomomorphismData.HTA1
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, tensorObj, tensorHom, tensorHom₂, tensorIso,
    tensorComp, tensorId, compTensorRight, compTensorLeft, comp₃TensorRight, comp₃TensorLeft,
    interchange, associatorNatFirst, associatorNatSecond, associatorNatThird]
  unfold opMoritaData moritaData Alg2.symmetricMonoidalBicategory Alg2.symmetricMonoidalData
  dsimp +instances only [opMorita, Alg2.tensorPseudofunctor, Alg2.ofAlgEquiv]
  exact ext_marked _ _

theorem opMoritaData_hta2 (a b : Alg2 k) :
    @SymmetricMonoidalHomomorphismData.HTA2 (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaData k) a b := by
  unfold SymmetricMonoidalHomomorphismData.HTA2
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, tensorObj, tensorHom, tensorHom₂, tensorIso,
    tensorComp, tensorId, compTensorRight, compTensorLeft, comp₃TensorRight, comp₃TensorLeft,
    interchange, associatorNatFirst, associatorNatSecond, associatorNatThird]
  unfold opMoritaData moritaData Alg2.symmetricMonoidalBicategory Alg2.symmetricMonoidalData
  dsimp +instances only [opMorita, Alg2.tensorPseudofunctor, Alg2.ofAlgEquiv]
  exact ext_marked _ _

theorem opMoritaData_bha1 (a b c : Alg2 k) :
    @SymmetricMonoidalHomomorphismData.BHA1 (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaData k) a b c := by
  unfold SymmetricMonoidalHomomorphismData.BHA1
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, tensorObj, tensorHom, tensorHom₂, tensorIso,
    tensorComp, tensorId, compTensorRight, compTensorLeft, comp₃TensorRight, comp₃TensorLeft,
    interchange, associatorNatFirst, associatorNatSecond, associatorNatThird]
  unfold opMoritaData moritaData Alg2.symmetricMonoidalBicategory Alg2.symmetricMonoidalData
  dsimp +instances only [opMorita, Alg2.tensorPseudofunctor, Alg2.ofAlgEquiv]
  exact ext_marked _ _

theorem opMoritaData_bha2 (a b c : Alg2 k) :
    @SymmetricMonoidalHomomorphismData.BHA2 (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaData k) a b c := by
  unfold SymmetricMonoidalHomomorphismData.BHA2
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃,
    SymmetricMonoidalHomomorphismData.associativityCellInv, associatorInvNat, BicatSquare.mate, tensorObj, tensorHom, tensorHom₂, tensorIso,
    tensorComp, tensorId, compTensorRight, compTensorLeft, comp₃TensorRight, comp₃TensorLeft,
    interchange, associatorNatFirst, associatorNatSecond, associatorNatThird]
  unfold opMoritaData moritaData Alg2.symmetricMonoidalBicategory Alg2.symmetricMonoidalData
  dsimp +instances only [opMorita, Alg2.tensorPseudofunctor, Alg2.ofAlgEquiv]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  exact ext_marked _ _

theorem opMoritaData_sha1 (a b : Alg2 k) :
    @SymmetricMonoidalHomomorphismData.SHA1 (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaData k) a b := by
  unfold SymmetricMonoidalHomomorphismData.SHA1
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, tensorObj, tensorHom, tensorHom₂, tensorIso,
    tensorComp, tensorId, compTensorRight, compTensorLeft, comp₃TensorRight, comp₃TensorLeft,
    interchange, associatorNatFirst, associatorNatSecond, associatorNatThird]
  unfold opMoritaData moritaData Alg2.symmetricMonoidalBicategory Alg2.symmetricMonoidalData
  dsimp +instances only [opMorita, Alg2.tensorPseudofunctor, Alg2.ofAlgEquiv]
  exact ext_marked _ _

end Canon.Bridge
