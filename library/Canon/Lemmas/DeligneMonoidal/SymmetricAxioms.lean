/-
The axioms of the symmetric structure of the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.DerivedCells

/-!
# The symmetric monoidal axioms for the Deligne product

Every face of the shuffle polytopes, of the Breen polytope and of the equations for the syllepsis
is an identity on pure tensors, so the equations hold.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k] (A B C D : FinSemisimpleLinCat.{w, v, u} k)

/-- All pure tensors `x ⊠ (y ⊠ (z ⊠ t))`. -/
noncomputable abbrev pure₄' :
    A.carrier × (B.carrier × (C.carrier × D.carrier)) ⥤
      (prodObj A (prodObj B (prodObj C D))).carrier :=
  tens (CategoryTheory.Prod.fst A.carrier (B.carrier × (C.carrier × D.carrier)))
    (tens (CategoryTheory.Prod.snd A.carrier (B.carrier × (C.carrier × D.carrier)) ⋙
        CategoryTheory.Prod.fst B.carrier (C.carrier × D.carrier))
      (tens (CategoryTheory.Prod.snd A.carrier (B.carrier × (C.carrier × D.carrier)) ⋙
          CategoryTheory.Prod.snd B.carrier (C.carrier × D.carrier) ⋙
            CategoryTheory.Prod.fst C.carrier D.carrier)
        (CategoryTheory.Prod.snd A.carrier (B.carrier × (C.carrier × D.carrier)) ⋙
          CategoryTheory.Prod.snd B.carrier (C.carrier × D.carrier) ⋙
            CategoryTheory.Prod.snd C.carrier D.carrier)))

/-- All pure tensors `(x ⊠ (y ⊠ z)) ⊠ t`. -/
noncomputable abbrev pure₄'' :
    (A.carrier × (B.carrier × C.carrier)) × D.carrier ⥤
      (prodObj (prodObj A (prodObj B C)) D).carrier :=
  tens
    (tens (CategoryTheory.Prod.fst (A.carrier × (B.carrier × C.carrier)) D.carrier ⋙
        CategoryTheory.Prod.fst A.carrier (B.carrier × C.carrier))
      (tens (CategoryTheory.Prod.fst (A.carrier × (B.carrier × C.carrier)) D.carrier ⋙
          CategoryTheory.Prod.snd A.carrier (B.carrier × C.carrier) ⋙
            CategoryTheory.Prod.fst B.carrier C.carrier)
        (CategoryTheory.Prod.fst (A.carrier × (B.carrier × C.carrier)) D.carrier ⋙
          CategoryTheory.Prod.snd A.carrier (B.carrier × C.carrier) ⋙
            CategoryTheory.Prod.snd B.carrier C.carrier)))
    (CategoryTheory.Prod.snd (A.carrier × (B.carrier × C.carrier)) D.carrier)

theorem hexagonators_hexR (A B C : FinSemisimpleLinCat.{w, v, u} k) :
    (hexagonators k).hexR A B C = hexagonR A B C := rfl

theorem hexagonators_hexS (A B C : FinSemisimpleLinCat.{w, v, u} k) :
    (hexagonators k).hexS A B C = hexagonS A B C := rfl

theorem pentagonator_app (A B C D : FinSemisimpleLinCat.{w, v, u} k) :
    pentagonator.app A B C D = pentagonCell A B C D := rfl

theorem dense₄' : IsLinearDense k (pure₄' A B C D) :=
  DeligneSum.isLinearDense_prod (C := A.carrier) (D := (prodObj B (prodObj C D)).carrier)
    IsLinearDense.id (dense₃' (C := B) (D := C) (E := D))

theorem dense₄'' : IsLinearDense k (pure₄'' A B C D) :=
  DeligneSum.isLinearDense_prod (C := (prodObj A (prodObj B C)).carrier) (D := D.carrier)
    (dense₃' (C := A) (D := B) (E := C)) IsLinearDense.id

theorem shuffleOneThree : (hexagonators.{w, v, u} k).ShuffleOneThree pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, hexagonators, pentagonator,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄ A B C D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible apply eqAlong_tensorLeftIso3
      | with_reducible apply eqAlong_tensorRightIso3
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem shuffleThreeOne : (hexagonators.{w, v, u} k).ShuffleThreeOne pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, hexagonators,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄' A B C D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_conjApp _ _ _ _
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible apply eqAlong_tensorLeftIso3
      | with_reducible apply eqAlong_tensorRightIso3
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

set_option maxHeartbeats 1000000 in
theorem shuffleTwoTwo : (hexagonators.{w, v, u} k).ShuffleTwoTwo pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, hexagonators,
    pentagonator_app,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄'' A B C D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_conjApp _ _ _ _
      | with_reducible exact eqAlong_leftMate _ _ _ _
      | with_reducible exact eqAlong_rightMate _ _ _ _
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible exact eqAlong_assocUnitIso _ _ _
      | with_reducible exact eqAlong_assocCounitIso _ _ _
      | with_reducible exact eqAlong_tensorInterchange _ _ _ _
      | with_reducible apply eqAlong_tensorLeftIso3
      | with_reducible apply eqAlong_tensorRightIso3
      | with_reducible apply eqAlong_whiskerTensorLeft
      | with_reducible apply eqAlong_whiskerTensorRight
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem breenPolytope : (hexagonators.{w, v, u} k).BreenPolytope := by
  intro A B C
  dsimp only [Hexagonators.breenA, Hexagonators.breenB, Hexagonators.hexR₁, hexagonators, bicategoricalIsoComp,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃' (C := A) (D := B) (E := C)) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible exact eqAlong_assocUnitIso _ _ _
      | with_reducible exact eqAlong_assocCounitIso _ _ _
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem compatR : (syllepsis.{w, v, u} k).CompatR (hexagonators k) := by
  intro A B C
  dsimp only [Syllepsis.compatRSide, syllepsis, hexagonators_hexR,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃ (C := A) (D := B) (E := C)) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible exact eqAlong_hexSConj _ _ _
      | with_reducible exact eqAlong_syllepsisCell _ _
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem compatS : (syllepsis.{w, v, u} k).CompatS (hexagonators k) := by
  intro A B C
  dsimp only [Syllepsis.compatSSide, syllepsis, hexagonators_hexS,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃' (C := A) (D := B) (E := C)) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible exact eqAlong_hexRConj _ _ _
      | with_reducible exact eqAlong_syllepsisCell _ _
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem syllepsis_symmetric : (syllepsis.{w, v, u} k).Symmetric := by
  intro A B
  dsimp only [Syllepsis.fullTwistIso, syllepsis, leftZigzag,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₂ (C := A) (D := B)) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_syllepsisCell _ _
      | with_reducible exact eqAlong_bCounitIso _ _
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

variable (k) in
/-- The symmetric structure of the Deligne product, for 2-unitors with the unit laws. -/
noncomputable def symmetricStructure (U : TensorUnit (assocData.{w, v, u} k)) (ν : TwoUnitors U)
    [Supplements.MonoidalUnitLaws ν ν pentagonator] :
    SymmetricMonoidalBicategory (assocData k) pentagonator pentagonator_associahedron U ν where
  braiding := braiding k
  hexagonators := hexagonators k
  shuffleOneThree := shuffleOneThree
  shuffleThreeOne := shuffleThreeOne
  shuffleTwoTwo := shuffleTwoTwo
  breenPolytope := breenPolytope
  syllepsis := syllepsis k
  compatR := compatR
  compatS := compatS
  symmetric := syllepsis_symmetric

end CategoryTheory.FinSemisimpleLinCat.Deligne
