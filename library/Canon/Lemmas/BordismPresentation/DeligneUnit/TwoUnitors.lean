/-
The 2-unitors of the Deligne product and the unit axioms.
-/
import Canon.Lemmas.BordismPresentation.DeligneUnit.Unitors
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.UnitLaws

/-!
# The 2-unitors of the Deligne product

The three triangles of reassociations and unitors commute on pure tensors, so the 2-unitors have
identities as components there and satisfy the two unit axioms.
-/

universe v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.Deligne

namespace BordismPresentation.DeligneUnit

variable {k : Type} [Field k] [IsAlgClosed k]

section Normal

variable {A A' B B' : FinSemisimpleLinCat.{0, v, u} k}

theorem tensorUnit_unit : (tensorUnit.{v, u} k).unit = unitCat k := rfl

theorem tensorUnit_lApp : (tensorUnit k).lApp A = leftHom A := rfl

theorem tensorUnit_rApp : (tensorUnit k).rApp A = rightHom A := rfl

theorem tensorUnit_lNat (f : A ⟶ A') : (tensorUnit k).lNat f = leftNatIso f := rfl

theorem tensorUnit_rNat (f : A ⟶ A') : (tensorUnit k).rNat f = rightNatIso f := rfl

end Normal

variable (A B : FinSemisimpleLinCat.{0, v, u} k)

/-- All pure tensors `(1 ⊠ x) ⊠ y`. -/
noncomputable abbrev pureLeft₂ :
    A.carrier × B.carrier ⥤ (prodObj (prodObj (unitCat k) A) B).carrier :=
  tens (tens ((Functor.const (A.carrier × B.carrier)).obj (one k))
      (CategoryTheory.Prod.fst A.carrier B.carrier))
    (CategoryTheory.Prod.snd A.carrier B.carrier)

/-- All pure tensors `(x ⊠ 1) ⊠ y`. -/
noncomputable abbrev pureMiddle₂ :
    A.carrier × B.carrier ⥤ (prodObj (prodObj A (unitCat k)) B).carrier :=
  tens (tens (CategoryTheory.Prod.fst A.carrier B.carrier)
      ((Functor.const (A.carrier × B.carrier)).obj (one k)))
    (CategoryTheory.Prod.snd A.carrier B.carrier)

/-- All pure tensors `(x ⊠ y) ⊠ 1`. -/
noncomputable abbrev pureRight₂ :
    A.carrier × B.carrier ⥤ (prodObj (prodObj A B) (unitCat k)).carrier :=
  tens (pure₂ A B) ((Functor.const (A.carrier × B.carrier)).obj (one k))

theorem denseLeft₂ : IsLinearDense k (pureLeft₂ A B) :=
  DeligneSum.isLinearDense_prod (C := (prodObj (unitCat k) A).carrier) (D := B.carrier)
    (denseLeft A) IsLinearDense.id

theorem denseMiddle₂ : IsLinearDense k (pureMiddle₂ A B) :=
  DeligneSum.isLinearDense_prod (C := (prodObj A (unitCat k)).carrier) (D := B.carrier)
    (denseRight A) IsLinearDense.id

theorem denseRight₂ : IsLinearDense k (pureRight₂ A B) :=
  @IsLinearDense.comp k _ (prodObj A B).carrier _ _ _ (prodObj (prodObj A B) (unitCat k)).carrier
    _ _ _ _ _ _ (dense₂ (C := A) (D := B)) (rightInvHom (prodObj A B)).functor
    (Hom.additive _) (Hom.linear _) (denseRight (prodObj A B))

/-- The component of the left 2-unitor. -/
noncomputable def leftTriangle :
    assocHom (unitCat k) A B ≫ leftHom (prodObj A B) ≅ tensorHom (leftHom A) (𝟙 B) :=
  pureIso (denseLeft₂ A B) _ _

/-- The component of the middle 2-unitor. -/
noncomputable def middleTriangle :
    assocHom A (unitCat k) B ≫ tensorHom (𝟙 A) (leftHom B) ≅ tensorHom (rightHom A) (𝟙 B) :=
  pureIso (denseMiddle₂ A B) _ _

/-- The component of the right 2-unitor. -/
noncomputable def rightTriangle :
    assocHom A B (unitCat k) ≫ tensorHom (𝟙 A) (rightHom B) ≅ rightHom (prodObj A B) :=
  pureIso (denseRight₂ A B) _ _

variable {A B} {I : Type u} [Category.{v} I] (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier)

theorem eqAlong_leftTriangle :
    EqAlong (tens (tens ((Functor.const I).obj (one k)) P) Q) (leftTriangle A B).hom := fun i =>
  eqAlong_pureIso (denseLeft₂ A B) _ _ (P.obj i, Q.obj i)

theorem eqAlong_middleTriangle :
    EqAlong (tens (tens P ((Functor.const I).obj (one k))) Q) (middleTriangle A B).hom := fun i =>
  eqAlong_pureIso (denseMiddle₂ A B) _ _ (P.obj i, Q.obj i)

theorem eqAlong_rightTriangle :
    EqAlong (tens (tens P Q) ((Functor.const I).obj (one k))) (rightTriangle A B).hom := fun i =>
  eqAlong_pureIso (denseRight₂ A B) _ _ (P.obj i, Q.obj i)

variable {A' B' : FinSemisimpleLinCat.{0, v, u} k} (f : A ⟶ A') (g : B ⟶ B')

theorem leftTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom (𝟙 (tensorUnit k).unit) f) g ◁
          (leftTriangle A' B').hom ≫
        ((assocData k).tensorNat ((tensorUnit k).lNat f) (idNat g)).hom =
      (pasteNat ((assocData k).assocNat (𝟙 (tensorUnit k).unit) f g)
          ((tensorUnit k).lNat ((assocData k).tensorHom f g))).hom ≫
        (leftTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_lNat]
  refine EqAlong.ext (denseLeft₂ A B) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_leftTriangle _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_leftNatIso _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

theorem middleTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom f (𝟙 (tensorUnit k).unit)) g ◁
          (middleTriangle A' B').hom ≫
        ((assocData k).tensorNat ((tensorUnit k).rNat f) (idNat g)).hom =
      (pasteNat ((assocData k).assocNat f (𝟙 (tensorUnit k).unit) g)
          ((assocData k).tensorNat (idNat f) ((tensorUnit k).lNat g))).hom ≫
        (middleTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp, tensorUnit_lNat, tensorUnit_rNat]
  refine EqAlong.ext (denseMiddle₂ A B) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_middleTriangle _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_leftNatIso _ _
      | with_reducible exact eqAlong_rightNatIso _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

theorem rightTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom f g) (𝟙 (tensorUnit k).unit) ◁
          (rightTriangle A' B').hom ≫
        ((tensorUnit k).rNat ((assocData k).tensorHom f g)).hom =
      (pasteNat ((assocData k).assocNat f g (𝟙 (tensorUnit k).unit))
          ((assocData k).tensorNat (idNat f) ((tensorUnit k).rNat g))).hom ≫
        (rightTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_rApp, tensorUnit_rNat]
  refine EqAlong.ext (denseRight₂ A B) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_rightTriangle _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_rightNatIso _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

variable (k) in
/-- The 2-unitors of the Deligne product. -/
noncomputable def twoUnitors : TwoUnitors (tensorUnit.{v, u} k) :=
  TwoUnitors.ofInverse
    (leftApp := leftTriangle)
    (left_naturality := leftTriangle_naturality)
    (middleApp := middleTriangle)
    (middle_naturality := middleTriangle_naturality)
    (rightApp := rightTriangle)
    (right_naturality := rightTriangle_naturality)

theorem eqAlong_tensorator {a a' a'' b b' b'' : FinSemisimpleLinCat.{0, v, u} k} (h : a ⟶ a')
    (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'') (P : I ⥤ a.carrier) (Q : I ⥤ b.carrier) :
    EqAlong (tens P Q) (tensorator (tensor k) h h' l l').hom :=
  (eqAlong_tensorComp h h' l l' P Q).inv

theorem dense_prod₃ {k : Type} [Field k] [IsAlgClosed k] {J : Type u} [Category.{v} J]
    {A B C D : FinSemisimpleLinCat.{0, v, u} k} {P : J ⥤ A.carrier} {Q : J ⥤ B.carrier}
    {R : J ⥤ C.carrier} (h : IsLinearDense k (tens (tens P Q) R)) :
    IsLinearDense k (tens (tens (tens (CategoryTheory.Prod.fst J D.carrier ⋙ P)
        (CategoryTheory.Prod.fst J D.carrier ⋙ Q)) (CategoryTheory.Prod.fst J D.carrier ⋙ R))
      (CategoryTheory.Prod.snd J D.carrier)) :=
  DeligneSum.isLinearDense_prod (C := (prodObj (prodObj A B) C).carrier) (D := D.carrier) h
    IsLinearDense.id

/-- All pure tensors `((x ⊠ 1) ⊠ z) ⊠ t`. -/
noncomputable abbrev pureMiddle₃ (A C D : FinSemisimpleLinCat.{0, v, u} k) :
    (A.carrier × C.carrier) × D.carrier ⥤
      (prodObj (prodObj (prodObj A (unitCat k)) C) D).carrier :=
  tens (tens (tens
        (CategoryTheory.Prod.fst (A.carrier × C.carrier) D.carrier ⋙
          CategoryTheory.Prod.fst A.carrier C.carrier)
        ((Functor.const ((A.carrier × C.carrier) × D.carrier)).obj (one k)))
      (CategoryTheory.Prod.fst (A.carrier × C.carrier) D.carrier ⋙
        CategoryTheory.Prod.snd A.carrier C.carrier))
    (CategoryTheory.Prod.snd (A.carrier × C.carrier) D.carrier)

/-- All pure tensors `((x ⊠ y) ⊠ 1) ⊠ t`. -/
noncomputable abbrev pureRight₃ (A B D : FinSemisimpleLinCat.{0, v, u} k) :
    (A.carrier × B.carrier) × D.carrier ⥤
      (prodObj (prodObj (prodObj A B) (unitCat k)) D).carrier :=
  tens (tens (tens
        (CategoryTheory.Prod.fst (A.carrier × B.carrier) D.carrier ⋙
          CategoryTheory.Prod.fst A.carrier B.carrier)
        (CategoryTheory.Prod.fst (A.carrier × B.carrier) D.carrier ⋙
          CategoryTheory.Prod.snd A.carrier B.carrier))
      ((Functor.const ((A.carrier × B.carrier) × D.carrier)).obj (one k)))
    (CategoryTheory.Prod.snd (A.carrier × B.carrier) D.carrier)

theorem fst_comp_const {J : Type u} [Category.{v} J] {D E : Type u} [Category.{v} D]
    [Category.{v} E] (c : E) :
    CategoryTheory.Prod.fst J D ⋙ (Functor.const J).obj c = (Functor.const (J × D)).obj c :=
  rfl

theorem denseMiddle₃ (A C D : FinSemisimpleLinCat.{0, v, u} k) :
    IsLinearDense k (pureMiddle₃ A C D) :=
  by
    have h := dense_prod₃ (D := D) (denseMiddle₂ A C)
    rw [fst_comp_const] at h
    exact h

theorem denseRight₃ (A B D : FinSemisimpleLinCat.{0, v, u} k) :
    IsLinearDense k (pureRight₃ A B D) :=
  by
    have h := dense_prod₃ (D := D) (denseRight₂ A B)
    rw [fst_comp_const] at h
    exact h

theorem unitPrism₂ : (twoUnitors.{v, u} k).UnitPrism₂ pentagonator := by
  intro A C D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
    tensor_map,
    tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp,
    tensorUnit_rApp, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (denseMiddle₃ A C D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_leftTriangle _ _
      | with_reducible exact eqAlong_middleTriangle _ _
      | with_reducible exact (eqAlong_middleTriangle _ _).inv
      | with_reducible exact eqAlong_rightTriangle _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact (eqAlong_assocNatIso _ _ _ _ _ _).inv
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact (eqAlong_tensorator _ _ _ _ _ _).inv
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

theorem unitPrism₃ : (twoUnitors.{v, u} k).UnitPrism₃ pentagonator := by
  intro A B D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
    tensor_map,
    tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp,
    tensorUnit_rApp, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (denseRight₃ A B D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_leftTriangle _ _
      | with_reducible exact eqAlong_middleTriangle _ _
      | with_reducible exact (eqAlong_middleTriangle _ _).inv
      | with_reducible exact eqAlong_rightTriangle _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact (eqAlong_assocNatIso _ _ _ _ _ _).inv
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact (eqAlong_tensorator _ _ _ _ _ _).inv
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv

/-- The 2-unitors satisfy the unit laws. -/
instance : Supplements.MonoidalUnitLaws (twoUnitors.{v, u} k) (twoUnitors k) pentagonator :=
  ⟨rfl, unitPrism₂, unitPrism₃⟩

variable (k) in
/-- The monoidal structure given by the Deligne product. -/
noncomputable def monoidalBicategory :
    MonoidalBicategory (FinSemisimpleLinCat.{0, v, u} k) where
  toTensorAssociator := assocData k
  pentagonator := pentagonator
  associahedron := pentagonator_associahedron
  tensorUnit := tensorUnit k
  twoUnitors := twoUnitors k
  unitPrism₂ := unitPrism₂
  unitPrism₃ := unitPrism₃

end BordismPresentation.DeligneUnit
