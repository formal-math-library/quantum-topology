/-
The syllepsis lying over a syllepsis along a homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.OverShuffle
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.OverTriangle

/-!
# Syllepses over syllepses

Let `H` be the data of a braided monoidal homomorphism along which the full twist of a syllepsis of
the target lies over that of a syllepsis of the source (`TwistOver`, the axiom (SHA1)).  Then so do
the two syllepses.  If the second hexagonator of the target lies over one of the source, so does the
hexagonator that the syllepsis gives in the axiom (SM6.i).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnitHomomorphism

open CategoryTheory.Bicategory.MonoidalHomomorphismData FarTopology.Fusion
open CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData
open CategoryTheory.Pseudofunctor (OverCell)

/-- The full twist of a syllepsis is natural. -/
theorem legsComm_fullTwistIso {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M}
    {β : Braiding S} (σ : Syllepsis β) {x x' y y' : M} (f : x ⟶ x') (g : y ⟶ y') :
    LegsComm (sqVPaste (β.bNat f g).symm (β.bNat g f).symm) (unitSquare (S.tensorHom f g))
      (σ.fullTwistIso x y).hom (σ.fullTwistIso x' y').hom := by
  refine LegsComm.of_squareComm_symm ?_
  rw [sqVPaste_symm]
  exact (SquareComm.whiskerRight (σ.naturality f g) (β.bNat g f)).comp
      (β.counit.hom.as.naturality (g ×ₘ f))

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}
  (H : BraidedMonoidalHomomorphismData Br Br')

section Inverse

variable {P Q : M'} {A B : M} (i : P ⟶ H.obj A) (j : Q ⟶ H.obj B)

/-- The square of the inverse braidings along two 1-cells, the mate of that of the braidings. -/
def braidInvSquareAt : Br'.braiding.bInvApp P Q ≫ H.tensorEnd i j ≅
    H.tensorEnd j i ≫ H.map (Br.braiding.bInvApp A B) :=
  H.toPseudofunctor.mateOver (Equivalence.unitAppIso Br.braiding (A, B))
    (Br'.braiding.bCounitIso P Q) (H.braidSquareAt i j)

/-- The counit of the braiding lies over the counit of the braiding. -/
theorem overCell_braidCounit :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (braidInvSquareAt H i j) (H.braidSquareAt i j))
      (H.toPseudofunctor.idOver (H.tensorEnd j i)) (Br'.braiding.bCounitIso P Q).hom
      (Br.braiding.bCounitIso A B).hom :=
  Pseudofunctor.overCell_counit (Br.braiding.bAdjunction A B) rfl rfl _

/-- The unit of the braiding lies over the unit of the braiding. -/
theorem overCell_braidUnit :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd i j))
      (H.toPseudofunctor.compOver (H.braidSquareAt i j) (braidInvSquareAt H i j))
      (Br'.braiding.bAdjunction P Q).unit (Br.braiding.bAdjunction A B).unit :=
  Pseudofunctor.overCell_unit (η := Equivalence.unitAppIso Br.braiding (A, B))
    (η₁ := Equivalence.unitAppIso Br'.braiding (P, Q)) (Br'.braiding.bAdjunction P Q) rfl rfl _

end Inverse

/-- The full twist of a syllepsis of the target lies over that of a syllepsis of the source. -/
def TwistOver (σ : Syllepsis Br.braiding) (σ' : Syllepsis Br'.braiding) : Prop :=
  ∀ A B : M, H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver (H.u A B) (H.u B A))
    (H.toPseudofunctor.idOver (H.χApp A B)) (σ'.fullTwistIso (H.obj A) (H.obj B)).hom
    (σ.fullTwistIso A B).hom

variable {H} {σ : Syllepsis Br.braiding} {σ' : Syllepsis Br'.braiding} (hσ : TwistOver H σ σ')
  {P Q R : M'} {A B C : M} (i : P ⟶ H.obj A) (j : Q ⟶ H.obj B) (k : R ⟶ H.obj C)

include hσ in
/-- The full twist at two objects lies over the full twist. -/
theorem overCell_fullTwistIso :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.braidSquareAt i j) (H.braidSquareAt j i))
      (H.toPseudofunctor.idOver (H.tensorEnd i j)) (σ'.fullTwistIso P Q).hom
      (σ.fullTwistIso A B).hom := by
  refine OverCell.of_legsComm_id (t' := (H.mapComp _ _).inv ≫ H.map₂ (σ.fullTwistIso A B).hom ≫
    (H.mapId _).hom) ?_ rfl
  have h : LegsComm (sqVPaste (H.u A B) (H.u B A)) (unitSquare (H.χApp A B))
      (σ'.fullTwistIso (H.obj A) (H.obj B)).hom
      ((H.mapComp _ _).inv ≫ H.map₂ (σ.fullTwistIso A B).hom ≫ (H.mapId _).hom) := by
    have h₀ : LegsComm _ _ _ (H.map₂ (σ.fullTwistIso A B).hom) := hσ A B
    have h₁ := (OverCell.compOver_legsComm (F := H.toPseudofunctor) (H.u A B) (H.u B A)).comp
      (h₀.comp (LegsComm.inv (Iso.refl _) (H.mapId _).symm
        (OverCell.idOver_legsComm (F := H.toPseudofunctor) _)))
    refine LegsComm.of_eq h₁ ?_ rfl
    simp
  have h' := (legsComm_fullTwistIso σ' i j).pasteNat h
  erw [pasteNat_sqVPaste, pasteNat_unitSquare] at h'
  exact h'

include hσ in
/-- The syllepsis at two objects lies over the syllepsis. -/
theorem overCell_syllepsis :
    H.toPseudofunctor.OverCell (H.braidSquareAt i j) (braidInvSquareAt H j i) (σ'.app P Q).hom
      (σ.app A B).hom := by
  refine OverCell.cancel_right (Q := H.braidSquareAt j i)
    (isEquivalence_map H.toPseudofunctor (isEquivalence_app Br.braiding (B, A))) ?_
  have h := (overCell_fullTwistIso hσ i j).comp
    (OverCell.inv (t := Br'.braiding.bCounitIso Q P) (s := Br.braiding.bCounitIso B A)
      (overCell_braidCounit H j i))
  simpa [Syllepsis.fullTwistIso] using h

variable {h : Hexagonators Br.braiding} (hS : HexSOver H h)

include hS

/-- The conjugate of the second hexagonator lies over that of the second hexagonator. -/
theorem overCell_hexSConj :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver
          (H.tensorSquare (braidInvSquareAt H i k) (H.toPseudofunctor.idOver j))
          (H.ωSquareAt i k j))
        (H.tensorSquare (H.toPseudofunctor.idOver i) (braidInvSquareAt H j k)))
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver (H.ωSquareAt k i j)
          (braidInvSquareAt H (H.tensorEnd i j) k))
        (H.ωSquareAt i j k))
      (Br'.hexagonators.hexSConj P Q R).hom (h.hexSConj A B C).hom := by
  have hu {P Q R : M'} {A B C : M} (i : P ⟶ H.obj A) (j : Q ⟶ H.obj B) (k : R ⟶ H.obj C) :=
    OverCell.inv (t := MB'.assocUnitIso P Q R) (s := MB.assocUnitIso A B C)
      (overCell_assocUnit (H := H.toMonoidalHomomorphismData) (i := i) (j := j) (k := k))
  have hc {P Q R : M'} {A B C : M} (i : P ⟶ H.obj A) (j : Q ⟶ H.obj B) (k : R ⟶ H.obj C) :=
    OverCell.inv (t := MB'.assocCounitIso P Q R) (s := MB.assocCounitIso A B C)
      (overCell_assocCounit (H := H.toMonoidalHomomorphismData) (i := i) (j := j) (k := k))
  exact overCell_conjugateEquiv
    (overCell_compCounit
      (overCell_tensorAdjunction_counit (overCell_adjunctionId_counit i)
        (overCell_braidCounit H j k))
      (overCell_compCounit (hu i k j)
        (overCell_tensorAdjunction_counit (overCell_braidCounit H i k)
          (overCell_adjunctionId_counit j))))
    (overCell_compUnit (hc i j k)
      (overCell_compUnit (overCell_braidUnit H (H.tensorEnd i j) k) (hc k i j)))
    (hS i j k)

include hσ

/-- The hexagonator that a syllepsis gives lies over the one that a syllepsis gives. -/
theorem overCell_compatRSide :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt i j k)
        (H.toPseudofunctor.compOver (H.braidSquareAt i (H.tensorEnd j k))
          (H.ωSquareAt j k i)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.braidSquareAt i j) (H.toPseudofunctor.idOver k))
        (H.toPseudofunctor.compOver (H.ωSquareAt j i k)
          (H.tensorSquare (H.toPseudofunctor.idOver j) (H.braidSquareAt i k))))
      (σ'.compatRSide Br'.hexagonators P Q R) (σ.compatRSide h A B C) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
    OverCell.bicategoricalComp
      (((overCell_syllepsis hσ i (H.tensorEnd j k)).whiskerLeft _).whiskerRight _) <|
    OverCell.bicategoricalComp (OverCell.inv (overCell_hexSConj j k i hS)) <|
    OverCell.bicategoricalComp ((overCell_tensorHomIso (OverCell.inv (overCell_syllepsis hσ i j))
      (OverCell.refl _)).whiskerRight _) <|
    OverCell.bicategoricalComp ((overCell_tensorHomIso (OverCell.refl _)
      (OverCell.inv (overCell_syllepsis hσ i k))).whiskerLeft _) (OverCell.refl _)

end ComplementaryLemmas.UnitHomomorphism
