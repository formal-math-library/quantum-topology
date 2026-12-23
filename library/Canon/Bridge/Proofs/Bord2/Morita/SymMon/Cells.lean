/-
The cells of the comparison of the symmetric monoidal Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Comparison
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Target

/-!
# Structure cells under opposite algebras

The comparisons of tensor products and units commute with the associators, the unitors and the
braidings up to the unique cells between marked companions of the same isomorphism of algebras.

## Main definitions

* `Canon.Bridge.opAssocCell`, `Canon.Bridge.opLeftCell`, `Canon.Bridge.opRightCell`,
  `Canon.Bridge.opBraidCell`: the cells `ω`, `γ`, `δ`, `u`.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (Names NameMap NameIso CompanionRep companion assocData unitData markedCell
  assocEquivalence leftEquivalence rightEquivalence braidingData rightInvApp)

variable {k : Type u} [CommRing k] (A B C : Alg2 k)

theorem opAssocCell_equiv :
    CompanionRep.equiv ((assocData (assocEquivalence k)).assocApp (opAlg A) (opAlg B) (opAlg C) ≫
        (assocData (assocEquivalence k)).tensorHom (𝟙 (opAlg A)) (companion (opTensorEquiv B C)) ≫
          companion (opTensorEquiv A (Alg2.tensorAlg B C))) =
      CompanionRep.equiv ((assocData (assocEquivalence k)).tensorHom (companion (opTensorEquiv A B))
          (𝟙 (opAlg C)) ≫ companion (opTensorEquiv (Alg2.tensorAlg A B) C) ≫
        opBim (Alg2.ofAlgHom (Alg2.assocEquiv A B C).toAlgHom)) :=
  AlgEquiv.coe_toAlgHom_injective (AlgHom.toLinearMap_injective
    (TensorProduct.ext_threefold fun _ _ _ => rfl))

/-- The cell `ω` between the associators. -/
def opAssocCell :
    (assocData (assocEquivalence k)).assocApp (opAlg A) (opAlg B) (opAlg C) ≫
        (assocData (assocEquivalence k)).tensorHom (𝟙 (opAlg A)) (companion (opTensorEquiv B C)) ≫
          companion (opTensorEquiv A (Alg2.tensorAlg B C)) ≅
      (assocData (assocEquivalence k)).tensorHom (companion (opTensorEquiv A B)) (𝟙 (opAlg C)) ≫
        companion (opTensorEquiv (Alg2.tensorAlg A B) C) ≫
          opBim (Alg2.ofAlgHom (Alg2.assocEquiv A B C).toAlgHom) :=
  markedCell (opAssocCell_equiv A B C)

instance nameIsoOpAssocCell : NameIso (opAssocCell A B C) :=
  _root_.Morita.Alg2.nameIsoMarkedCell _

theorem opLeftCell_equiv :
    CompanionRep.equiv ((assocData (assocEquivalence k)).tensorHom (companion (opUnitEquiv k))
        (𝟙 (opAlg A)) ≫ companion (opTensorEquiv (Alg2.unitAlg k) A) ≫
          opBim (Alg2.ofAlgHom (Alg2.leftUnitEquiv A).toAlgHom)) =
      CompanionRep.equiv ((unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lApp (opAlg A)) :=
  AlgEquiv.coe_toAlgHom_injective (AlgHom.toLinearMap_injective
    (TensorProduct.ext' fun _ _ => rfl))

/-- The cell `γ` between the left unitors. -/
def opLeftCell :
    (assocData (assocEquivalence k)).tensorHom (companion (opUnitEquiv k)) (𝟙 (opAlg A)) ≫
        companion (opTensorEquiv (Alg2.unitAlg k) A) ≫
          opBim (Alg2.ofAlgHom (Alg2.leftUnitEquiv A).toAlgHom) ≅
      (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lApp (opAlg A) :=
  markedCell (opLeftCell_equiv A)

instance nameIsoOpLeftCell : NameIso (opLeftCell A) :=
  _root_.Morita.Alg2.nameIsoMarkedCell _

theorem opRightCell_equiv :
    CompanionRep.equiv (opBim (Alg2.ofAlgHom (Alg2.rightUnitEquiv A).toAlgHom)) =
      CompanionRep.equiv (rightInvApp (opAlg A) ≫
        (assocData (assocEquivalence k)).tensorHom (𝟙 (opAlg A)) (companion (opUnitEquiv k)) ≫
          companion (opTensorEquiv A (Alg2.unitAlg k))) :=
  AlgEquiv.ext fun _ => rfl

/-- The cell `δ` between the right unitors. -/
def opRightCell :
    opBim (Alg2.ofAlgHom (Alg2.rightUnitEquiv A).toAlgHom) ≅
      rightInvApp (opAlg A) ≫
        (assocData (assocEquivalence k)).tensorHom (𝟙 (opAlg A)) (companion (opUnitEquiv k)) ≫
          companion (opTensorEquiv A (Alg2.unitAlg k)) :=
  markedCell (opRightCell_equiv A)

instance nameIsoOpRightCell : NameIso (opRightCell A) :=
  _root_.Morita.Alg2.nameIsoMarkedCell _

theorem opBraidCell_equiv :
    CompanionRep.equiv (companion (opTensorEquiv A B) ≫
        opBim (Alg2.ofAlgHom (Alg2.commEquiv A B).toAlgHom)) =
      CompanionRep.equiv ((braidingData k).bApp (opAlg A) (opAlg B) ≫
        companion (opTensorEquiv B A)) :=
  AlgEquiv.coe_toAlgHom_injective (AlgHom.toLinearMap_injective
    (TensorProduct.ext' fun _ _ => rfl))

/-- The cell `u` between the braidings. -/
def opBraidCell :
    companion (opTensorEquiv A B) ≫ opBim (Alg2.ofAlgHom (Alg2.commEquiv A B).toAlgHom) ≅
      (braidingData k).bApp (opAlg A) (opAlg B) ≫ companion (opTensorEquiv B A) :=
  markedCell (opBraidCell_equiv A B)

instance nameIsoOpBraidCell : NameIso (opBraidCell A B) :=
  _root_.Morita.Alg2.nameIsoMarkedCell _

end Canon.Bridge
