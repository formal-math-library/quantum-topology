/-
The hexagonators and the syllepsis of the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.Braiding

/-!
# Hexagons and syllepsis of the Deligne product

Both hexagons of reassociations and exchanges commute on pure tensors and the exchange is its own
inverse there, so the hexagonators and the syllepsis have identities as components on pure
tensors.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k]

section Normal

variable {A A' B B' C C' : FinSemisimpleLinCat.{w, v, u} k}

theorem assocData_assocInvApp : (assocData k).assocInvApp A B C = assocInvHom A B C := rfl

theorem assocData_assocInvNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (assocData k).assocInvNat f g h = assocInvNatIso f g h := rfl

theorem braiding_bApp : (braiding.{w, v, u} k).bApp A B = braidHom A B := rfl

theorem braiding_bInvApp : (braiding.{w, v, u} k).bInvApp A B = braidHom B A := rfl

theorem braiding_bNat (f : A ⟶ A') (g : B ⟶ B') : (braiding k).bNat f g = braidNatIso f g := rfl

theorem braiding_bInvNat (f : A ⟶ A') (g : B ⟶ B') :
    (braiding k).bInvNat f g = braidNatIso g f := rfl

end Normal

variable (A B C : FinSemisimpleLinCat.{w, v, u} k)

/-- The component of the hexagonator `R`. -/
noncomputable def hexagonR :
    assocHom A B C ≫ braidHom A (prodObj B C) ≫ assocHom B C A ≅
      tensorHom (braidHom A B) (𝟙 C) ≫ assocHom B A C ≫ tensorHom (𝟙 B) (braidHom A C) :=
  pureIso dense₃ _ _

/-- The component of the hexagonator `S`. -/
noncomputable def hexagonS :
    assocInvHom A B C ≫ braidHom (prodObj A B) C ≫ assocInvHom C A B ≅
      tensorHom (𝟙 A) (braidHom B C) ≫ assocInvHom A C B ≫ tensorHom (braidHom A C) (𝟙 B) :=
  pureIso dense₃' _ _

/-- The component of the syllepsis. -/
noncomputable def syllepsisCell : (braiding k).bApp A B ≅ (braiding k).bInvApp B A :=
  Iso.refl (braidHom A B)

variable {A B C} {I : Type u} [Category.{v} I] (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier)
  (R : I ⥤ C.carrier)

theorem eqAlong_hexagonR : EqAlong (tens (tens P Q) R) (hexagonR A B C).hom := fun i =>
  eqAlong_pureIso dense₃ _ _ ((P.obj i, Q.obj i), R.obj i)

theorem eqAlong_hexagonS : EqAlong (tens P (tens Q R)) (hexagonS A B C).hom := fun i =>
  eqAlong_pureIso dense₃' _ _ (P.obj i, Q.obj i, R.obj i)

theorem eqAlong_syllepsisCell : EqAlong (tens P Q) (syllepsisCell A B).hom :=
  fun _ => ⟨rfl, rfl⟩

variable {A' B' C' : FinSemisimpleLinCat.{w, v, u} k} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')

theorem hexagonR_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom f g) h ◁ (hexagonR A' B' C').hom ≫
        (pasteNat ((assocData k).tensorNat ((braiding k).bNat f g) (idNat h))
          (pasteNat ((assocData k).assocNat g f h)
            ((assocData k).tensorNat (idNat g) ((braiding k).bNat f h)))).hom =
      (pasteNat ((assocData k).assocNat f g h)
          (pasteNat ((braiding k).bNat f ((assocData k).tensorHom g h))
            ((assocData k).assocNat g h f))).hom ≫
        (hexagonR A B C).hom ▷ (assocData k).tensorHom g ((assocData k).tensorHom h f) := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    braiding_bApp, braiding_bNat]
  refine EqAlong.ext dense₃ ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

theorem hexagonS_naturality :
    (assocData k).tensorHom f ((assocData k).tensorHom g h) ◁ (hexagonS A' B' C').hom ≫
        (pasteNat ((assocData k).tensorNat (idNat f) ((braiding k).bNat g h))
          (pasteNat ((assocData k).assocInvNat f h g)
            ((assocData k).tensorNat ((braiding k).bNat f h) (idNat g)))).hom =
      (pasteNat ((assocData k).assocInvNat f g h)
          (pasteNat ((braiding k).bNat ((assocData k).tensorHom f g) h)
            ((assocData k).assocInvNat h f g))).hom ≫
        (hexagonS A B C).hom ▷ (assocData k).tensorHom ((assocData k).tensorHom h f) g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocInvApp,
    assocData_assocInvNat, braiding_bApp, braiding_bNat]
  refine EqAlong.ext dense₃' ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

theorem syllepsisCell_naturality :
    (assocData k).tensorHom f g ◁ (syllepsisCell A' B').hom ≫ ((braiding k).bInvNat g f).hom =
      ((braiding k).bNat f g).hom ≫
        (syllepsisCell A B).hom ▷ (assocData k).tensorHom g f := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, braiding_bApp, braiding_bInvApp,
    braiding_bNat, braiding_bInvNat]
  refine EqAlong.ext dense₂ ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_syllepsisCell _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

variable (k) in
/-- The hexagonators of the Deligne product. -/
noncomputable def hexagonators : Hexagonators (braiding.{w, v, u} k) where
  hexR := hexagonR
  hexR_naturality := hexagonR_naturality
  hexS := hexagonS
  hexS_naturality := hexagonS_naturality

variable (k) in
/-- The syllepsis of the Deligne product. -/
noncomputable def syllepsis : Syllepsis (braiding.{w, v, u} k) where
  app := syllepsisCell
  naturality := syllepsisCell_naturality

end CategoryTheory.FinSemisimpleLinCat.Deligne
