/-
The shuffle polytope of two objects past two, read along a homomorphism.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.OverMates

/-!
# The shuffle of two objects past two over itself

Let `H` be the data of a braided monoidal homomorphism that satisfy (HTA1).  If the hexagonators of
the target lie over given hexagonators of the source, then so do the two sides of the shuffle
polytope of two objects past two.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnitHomomorphism

open CategoryTheory.Bicategory.MonoidalHomomorphismData
open CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData
open CategoryTheory.Pseudofunctor (OverCell)

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}
  (H : BraidedMonoidalHomomorphismData Br Br') (h : Hexagonators Br.braiding)

/-- The first hexagonator of the target lies over that of `h`. -/
def HexROver : Prop :=
  ∀ {P Q R : M'} {A B C : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C),
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e₁ e₂ e₃)
        (H.toPseudofunctor.compOver (H.braidSquareAt e₁ (H.tensorEnd e₂ e₃))
          (H.ωSquareAt e₂ e₃ e₁)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.braidSquareAt e₁ e₂) (H.toPseudofunctor.idOver e₃))
        (H.toPseudofunctor.compOver (H.ωSquareAt e₂ e₁ e₃)
          (H.tensorSquare (H.toPseudofunctor.idOver e₂) (H.braidSquareAt e₁ e₃))))
      (Br'.hexagonators.hexR P Q R).hom (h.hexR A B C).hom

/-- The second hexagonator of the target lies over that of `h`. -/
def HexSOver : Prop :=
  ∀ {P Q R : M'} {A B C : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C),
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e₁ e₂ e₃)
        (H.toPseudofunctor.compOver (H.braidSquareAt (H.tensorEnd e₁ e₂) e₃)
          (ωInvSquareAt e₃ e₁ e₂)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.braidSquareAt e₂ e₃))
        (H.toPseudofunctor.compOver (ωInvSquareAt e₁ e₃ e₂)
          (H.tensorSquare (H.braidSquareAt e₁ e₃) (H.toPseudofunctor.idOver e₂))))
      (Br'.hexagonators.hexS P Q R).hom (h.hexS A B C).hom

variable {H h} (hH : H.HTA1 MB MB') (hR : HexROver H h) (hS : HexSOver H h)
  {P Q R T : M'} {A B C D : M} (i : P ⟶ H.obj A) (j : Q ⟶ H.obj B) (k : R ⟶ H.obj C)
  (l : T ⟶ H.obj D)

/-- The square of the 1-cell at which the shuffle polytope starts. -/
abbrev shuffleStart :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (ωInvSquareAt i j k) (H.toPseudofunctor.idOver l))
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.braidSquareAt (H.tensorEnd i j) k) (H.toPseudofunctor.idOver l))
      (H.toPseudofunctor.compOver (H.ωSquareAt k (H.tensorEnd i j) l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver k) (H.braidSquareAt (H.tensorEnd i j) l))
          (H.tensorSquare (H.toPseudofunctor.idOver k) (ωInvSquareAt l i j)))))

/-- The square of the 1-cell at which the shuffle polytope ends. -/
abbrev shuffleEnd :=
  H.toPseudofunctor.compOver (H.ωSquareAt i (H.tensorEnd j k) l)
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt j k l))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver i) (H.braidSquareAt j (H.tensorEnd k l)))
        (H.toPseudofunctor.compOver (ωInvSquareAt i (H.tensorEnd k l) j)
          (H.toPseudofunctor.compOver
            (H.tensorSquare (H.braidSquareAt i (H.tensorEnd k l)) (H.toPseudofunctor.idOver j))
            (H.toPseudofunctor.compOver
              (H.tensorSquare (H.ωSquareAt k l i) (H.toPseudofunctor.idOver j))
              (H.ωSquareAt k (H.tensorEnd l i) j))))))

include hH hR hS

/-- The first side of the shuffle polytope lies over the first side. -/
theorem overCell_shuffleTwoTwoA :
    H.toPseudofunctor.OverCell (shuffleStart i j k l) (shuffleEnd i j k l)
      (Br'.hexagonators.shuffleTwoTwoA MB'.pentagonator P Q R T)
      (h.shuffleTwoTwoA MB.pentagonator A B C D) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
    OverCell.bicategoricalComp
      (((hR (H.tensorEnd i j) k l).inv.whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_leftMate hH i j k l).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_rightMate hH k l i j).whiskerLeft _) <|
    OverCell.bicategoricalComp (((hS i j (H.tensorEnd k l)).whiskerLeft _).whiskerRight _)
      (OverCell.refl _)

/-- The second side of the shuffle polytope lies over the second side. -/
theorem overCell_shuffleTwoTwoB :
    H.toPseudofunctor.OverCell (shuffleStart i j k l) (shuffleEnd i j k l)
      (Br'.hexagonators.shuffleTwoTwoB MB'.pentagonator P Q R T)
      (h.shuffleTwoTwoB MB.pentagonator A B C D) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
    OverCell.bicategoricalComp (((overCell_whiskerTensorRight l
      (OverCell.inv (t := MB'.assocCounitIso R P Q) (s := MB.assocCounitIso C A B)
        overCell_assocCounit)).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_tensorRightIso3 l (hS i j k)).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((overCell_whiskerTensorLeft k overCell_assocUnit).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((overCell_pentagonator hH k i j l).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_tensorLeftIso3 k (hS i j l)).whiskerLeft _) <|
    OverCell.bicategoricalComp (((OverCell.inv
      (((overCell_tensor overCell_tensorIdIso_inv (OverCell.refl _)).whiskerRight _).comp
        (overCell_assocNat (H.toPseudofunctor.idOver k) (H.toPseudofunctor.idOver i)
          (H.braidSquareAt j l)))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((((overCell_assocNat (H.braidSquareAt i k)
      (H.toPseudofunctor.idOver j) (H.toPseudofunctor.idOver l)).comp
        ((overCell_tensor (OverCell.refl _) overCell_tensorIdIso).whiskerLeft
          _)).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (((overCell_tensorInterchange (H.braidSquareAt i k)
      (H.braidSquareAt j l)).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (((overCell_leftMate hH i k j l).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (((OverCell.inv
      ((overCell_assocInvNat (H.toPseudofunctor.idOver i) (H.toPseudofunctor.idOver k)
        (H.braidSquareAt j l)).comp
          ((overCell_tensor overCell_tensorIdIso (OverCell.refl _)).whiskerLeft
            _))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_assocNat (H.toPseudofunctor.idOver i)
      (H.braidSquareAt j k) (H.toPseudofunctor.idOver l)).whiskerRight _) <|
    OverCell.bicategoricalComp (((overCell_rightMate hH k i l j).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp ((OverCell.inv (overCell_assocNat (H.toPseudofunctor.idOver k)
      (H.braidSquareAt i l) (H.toPseudofunctor.idOver j))).whiskerLeft _) <|
    OverCell.bicategoricalComp
      (((((overCell_tensor (OverCell.refl _) overCell_tensorIdIso_inv).whiskerRight _).comp
        (overCell_assocInvNat (H.braidSquareAt i k) (H.toPseudofunctor.idOver l)
          (H.toPseudofunctor.idOver j))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((OverCell.inv (overCell_conjApp hH i k l j)).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((overCell_tensorRightIso3 j (OverCell.inv (hR i k l))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (((OverCell.inv (overCell_whiskerTensorRight j
      (OverCell.inv (t := MB'.assocCounitIso P R T) (s := MB.assocCounitIso A C D)
        overCell_assocCounit))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp
      (((overCell_tensorLeftIso3 i (OverCell.inv (hR j k l))).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (((OverCell.inv
      (overCell_whiskerTensorLeft i overCell_assocUnit)).whiskerLeft _).whiskerRight _)
      (OverCell.refl _)

end ComplementaryLemmas.UnitHomomorphism
