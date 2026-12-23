/-
The derived cells of the symmetric structure of the Deligne product on pure tensors.
-/
import Canon.Lemmas.DeligneMonoidal.Symmetric

/-!
# Derived cells on pure tensors

The units and counits of the adjunctions built from reassociations and exchanges, and the
conjugates of the pentagonator and of the hexagonators along them, are identities on pure
tensors.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] {I : Type u} [Category.{v} I]
  {a b c : FinSemisimpleLinCat.{w, v, u} k}

theorem eqAlong_compUnit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂} {P : I ⥤ a.carrier} {P₁ : I ⥤ b.carrier}
    [MapsTo f₁ P P₁] (h₁ : EqAlong P adj₁.unit) (h₂ : EqAlong P₁ adj₂.unit) :
    EqAlong P (adj₁.comp adj₂).unit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact h₁
    | with_reducible exact h₂
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

theorem eqAlong_compCounit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂} {P : I ⥤ c.carrier} {P₁ : I ⥤ b.carrier}
    [MapsTo g₂ P P₁] (h₁ : EqAlong P₁ adj₁.counit) (h₂ : EqAlong P adj₂.counit) :
    EqAlong P (adj₁.comp adj₂).counit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  repeat' first
    | with_reducible exact h₁
    | with_reducible exact h₂
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

theorem eqAlong_idAdjUnit (P : I ⥤ a.carrier) : EqAlong P (Bicategory.Adjunction.id a).unit :=
  eqAlong_rightUnitor_inv P _

theorem eqAlong_idAdjCounit (P : I ⥤ a.carrier) : EqAlong P (Bicategory.Adjunction.id a).counit :=
  eqAlong_rightUnitor P _

theorem eqAlong_conjugateIso {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} {adj₁ : l₁ ⊣ r₁}
    {adj₂ : l₂ ⊣ r₂} {α : l₂ ≅ l₁} {Q : I ⥤ b.carrier} {P : I ⥤ a.carrier} [MapsTo r₁ Q P]
    (hu : EqAlong P adj₂.unit) (hα : EqAlong P α.hom) (hc : EqAlong Q adj₁.counit) :
    EqAlong Q (Bicategory.conjugateIsoEquiv adj₁ adj₂ α).hom := by
  change EqAlong Q (Bicategory.conjugateEquiv adj₁ adj₂ α.hom)
  rw [Bicategory.conjugateEquiv_apply']
  exact (eqAlong_rightUnitor_inv _ _).comp ((EqAlong.whiskerLeft hu).comp
    ((EqAlong.whiskerLeft (hα.whiskerRight _)).comp ((eqAlong_associator_inv _ _ _ _).comp
      ((hc.whiskerRight _).comp (eqAlong_leftUnitor _ _)))))

variable [IsAlgClosed k] {a' b' A B C D : FinSemisimpleLinCat.{w, v, u} k}

theorem eqAlong_tensorAdjUnit {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    {adj : f ⊣ g} {adj' : f' ⊣ g'} {P : I ⥤ a.carrier} {Q : I ⥤ a'.carrier}
    (h : EqAlong P adj.unit) (h' : EqAlong Q adj'.unit) :
    EqAlong (tens P Q) ((assocData k).tensorAdjunction adj adj').unit :=
  (eqAlong_tensorId P Q).inv.comp ((h.tensorHom₂ h').comp (eqAlong_tensorComp f g f' g' P Q))

theorem eqAlong_tensorAdjCounit {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    {adj : f ⊣ g} {adj' : f' ⊣ g'} {P : I ⥤ b.carrier} {Q : I ⥤ b'.carrier}
    (h : EqAlong P adj.counit) (h' : EqAlong Q adj'.counit) :
    EqAlong (tens P Q) ((assocData k).tensorAdjunction adj adj').counit :=
  (eqAlong_tensorComp g f g' f' P Q).inv.comp ((h.tensorHom₂ h').comp (eqAlong_tensorId P Q))

theorem eqAlong_assocUnitIso (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocUnitIso A B C).hom :=
  eqAlong_assocUnit P Q R

theorem eqAlong_assocCounitIso (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocCounitIso A B C).hom :=
  eqAlong_assocCounit P Q R

theorem eqAlong_assocAdjUnit (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocAdjunction A B C).unit :=
  eqAlong_assocUnit P Q R

theorem eqAlong_assocAdjCounit (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocAdjunction A B C).counit :=
  eqAlong_assocCounit P Q R

theorem eqAlong_assocInvAdjUnit (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocInvAdjunction A B C).unit :=
  (eqAlong_assocCounitIso P Q R).inv

theorem eqAlong_assocInvAdjCounit (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocInvAdjunction A B C).counit :=
  (eqAlong_assocUnitIso P Q R).inv

theorem eqAlong_bCounitIso (P : I ⥤ B.carrier) (Q : I ⥤ A.carrier) :
    EqAlong (tens P Q) ((braiding k).bCounitIso A B).hom :=
  eqAlong_braidCounit P Q

theorem eqAlong_bAdjUnit (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) :
    EqAlong (tens P Q) ((braiding k).bAdjunction A B).unit :=
  eqAlong_braidUnit P Q

theorem eqAlong_bAdjCounit (P : I ⥤ B.carrier) (Q : I ⥤ A.carrier) :
    EqAlong (tens P Q) ((braiding k).bAdjunction A B).counit :=
  eqAlong_braidCounit P Q

theorem eqAlong_tensorCompIso {a'' b'' : FinSemisimpleLinCat.{w, v, u} k} (h : a ⟶ a')
    (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'') (P : I ⥤ a.carrier) (Q : I ⥤ b.carrier) :
    EqAlong (tens P Q) (tensorator (assocData k).tensor h h' l l').hom :=
  (eqAlong_tensorComp h h' l l' P Q).inv

theorem eqAlong_whiskerTensorLeft (X : FinSemisimpleLinCat.{w, v, u} k) {f : a ⟶ b} {g : b ⟶ a}
    {e : 𝟙 a ≅ f ≫ g} {P : I ⥤ X.carrier} {Q : I ⥤ a.carrier} (h : EqAlong Q e.hom) :
    EqAlong (tens P Q) ((assocData k).whiskerTensorLeft X e).hom :=
  (eqAlong_tensorId P Q).inv.comp (((eqAlong_leftUnitor_inv P _).tensorHom₂ h).comp
    (eqAlong_tensorComp (𝟙 X) (𝟙 X) f g P Q))

theorem eqAlong_whiskerTensorRight (Z : FinSemisimpleLinCat.{w, v, u} k) {f : a ⟶ b} {g : b ⟶ a}
    {e : 𝟙 a ≅ f ≫ g} {P : I ⥤ a.carrier} {Q : I ⥤ Z.carrier} (h : EqAlong P e.hom) :
    EqAlong (tens P Q) ((assocData k).whiskerTensorRight e Z).hom :=
  (eqAlong_tensorId P Q).inv.comp ((h.tensorHom₂ (eqAlong_leftUnitor_inv Q _)).comp
    (eqAlong_tensorComp f g (𝟙 Z) (𝟙 Z) P Q))

theorem eqAlong_tensorRightIso3 {d c' d' : FinSemisimpleLinCat.{w, v, u} k} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ c'} {y₂ : c' ⟶ d'} {y₃ : d' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {Z : FinSemisimpleLinCat.{w, v, u} k}
    {P : I ⥤ a.carrier} {Q : I ⥤ Z.carrier} {P₁ : I ⥤ b.carrier} {P₂ : I ⥤ c'.carrier}
    [MapsTo x₁ P P₁] [MapsTo y₁ P P₂] (h : EqAlong P e.hom) :
    EqAlong (tens P Q) ((assocData k).tensorRightIso3 e Z).hom :=
  (EqAlong.whiskerLeft (K := tensorHom x₁ (𝟙 Z))
      (eqAlong_tensorComp x₂ x₃ (𝟙 Z) (𝟙 Z) P₁ Q).inv).comp
    ((eqAlong_tensorComp x₁ (x₂ ≫ x₃) (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) P Q).inv.comp
      ((h.tensorHom₂ (eqAlong_refl Q _)).comp
        ((eqAlong_tensorComp y₁ (y₂ ≫ y₃) (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) P Q).comp
          (EqAlong.whiskerLeft (K := tensorHom y₁ (𝟙 Z))
            (eqAlong_tensorComp y₂ y₃ (𝟙 Z) (𝟙 Z) P₂ Q)))))

theorem eqAlong_tensorLeftIso3 {d c' d' : FinSemisimpleLinCat.{w, v, u} k} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ c'} {y₂ : c' ⟶ d'} {y₃ : d' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {X : FinSemisimpleLinCat.{w, v, u} k}
    {P : I ⥤ X.carrier} {Q : I ⥤ a.carrier} {Q₁ : I ⥤ b.carrier} {Q₂ : I ⥤ c'.carrier}
    [MapsTo x₁ Q Q₁] [MapsTo y₁ Q Q₂] (h : EqAlong Q e.hom) :
    EqAlong (tens P Q) ((assocData k).tensorLeftIso3 X e).hom :=
  (EqAlong.whiskerLeft (K := tensorHom (𝟙 X) x₁)
      (eqAlong_tensorComp (𝟙 X) (𝟙 X) x₂ x₃ P Q₁).inv).comp
    ((eqAlong_tensorComp (𝟙 X) (𝟙 X ≫ 𝟙 X) x₁ (x₂ ≫ x₃) P Q).inv.comp
      (((eqAlong_refl P _).tensorHom₂ h).comp
        ((eqAlong_tensorComp (𝟙 X) (𝟙 X ≫ 𝟙 X) y₁ (y₂ ≫ y₃) P Q).comp
          (EqAlong.whiskerLeft (K := tensorHom (𝟙 X) y₁)
            (eqAlong_tensorComp (𝟙 X) (𝟙 X) y₂ y₃ P Q₂)))))

theorem eqAlong_tensorInterchange (f : a ⟶ a') (g : b ⟶ b') (P : I ⥤ a.carrier)
    (Q : I ⥤ b.carrier) :
    EqAlong (tens P Q) ((assocData k).tensorInterchange f g).hom :=
  (eqAlong_tensorComp f (𝟙 a') (𝟙 b) g P Q).inv.comp
    ((((eqAlong_rightUnitor P f).comp (eqAlong_leftUnitor_inv P f)).tensorHom₂
        ((eqAlong_leftUnitor Q g).comp (eqAlong_rightUnitor_inv Q g))).comp
      (eqAlong_tensorComp (𝟙 a) f g (𝟙 b') P Q))

theorem eqAlong_leftMate (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier)
    (T : I ⥤ D.carrier) :
    EqAlong (tens (tens P (tens Q R)) T) (pentagonator.leftMate A B C D) := by
  dsimp only [Bicategory.Pentagonator.leftMate, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact (eqAlong_pentagonCell _ _ _ _).inv
    | with_reducible exact eqAlong_assocUnitIso _ _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight
    | with_reducible apply eqAlong_whiskerTensorRight
    | with_reducible apply EqAlong.symm
    | with_reducible exact eqAlong_assocCounitIso _ _ _
    | with_reducible apply EqAlong.inv

theorem eqAlong_rightMate (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) (R : I ⥤ A.carrier)
    (T : I ⥤ B.carrier) :
    EqAlong (tens (tens P Q) (tens R T)) (pentagonator.rightMate C D A B) := by
  dsimp only [Bicategory.Pentagonator.rightMate, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact (eqAlong_pentagonCell _ _ _ _).inv
    | with_reducible exact eqAlong_assocUnitIso _ _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight
    | with_reducible apply eqAlong_whiskerTensorLeft
    | with_reducible exact eqAlong_assocCounitIso _ _ _
    | with_reducible apply EqAlong.inv

theorem eqAlong_conjApp (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier)
    (T : I ⥤ D.carrier) :
    EqAlong (tens P (tens Q (tens R T))) (pentagonator.conjApp A B C D).hom := by
  dsimp only [Bicategory.Pentagonator.conjApp, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp]
  apply EqAlong.symm
  with_reducible apply eqAlong_conjugateIso
  all_goals
    repeat' first
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_assocAdjUnit _ _ _
      | with_reducible exact eqAlong_assocAdjCounit _ _ _
      | with_reducible exact eqAlong_idAdjUnit _
      | with_reducible exact eqAlong_idAdjCounit _
      | with_reducible apply eqAlong_compUnit
      | with_reducible apply eqAlong_compCounit
      | with_reducible apply eqAlong_tensorAdjUnit

theorem eqAlong_hexRConj (P : I ⥤ B.carrier) (Q : I ⥤ C.carrier) (R : I ⥤ A.carrier) :
    EqAlong (tens P (tens Q R)) ((hexagonators k).hexRConj A B C).hom := by
  dsimp only [Hexagonators.hexRConj, hexagonators, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, braiding_bApp,
    braiding_bInvApp]
  with_reducible apply eqAlong_conjugateIso
  all_goals
    repeat' first
      | with_reducible exact eqAlong_hexagonR _ _ _
      | with_reducible exact eqAlong_assocAdjUnit _ _ _
      | with_reducible exact eqAlong_assocAdjCounit _ _ _
      | with_reducible exact eqAlong_bAdjUnit _ _
      | with_reducible exact eqAlong_bAdjCounit _ _
      | with_reducible exact eqAlong_idAdjUnit _
      | with_reducible exact eqAlong_idAdjCounit _
      | with_reducible apply eqAlong_compUnit
      | with_reducible apply eqAlong_compCounit
      | with_reducible apply eqAlong_tensorAdjUnit
      | with_reducible apply eqAlong_tensorAdjCounit

theorem eqAlong_hexSConj (P : I ⥤ C.carrier) (Q : I ⥤ A.carrier) (R : I ⥤ B.carrier) :
    EqAlong (tens (tens P Q) R) ((hexagonators k).hexSConj A B C).hom := by
  dsimp only [Hexagonators.hexSConj, hexagonators, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, braiding_bApp,
    braiding_bInvApp]
  with_reducible apply eqAlong_conjugateIso
  all_goals
    repeat' first
      | with_reducible exact eqAlong_hexagonS _ _ _
      | with_reducible exact eqAlong_assocInvAdjUnit _ _ _
      | with_reducible exact eqAlong_assocInvAdjCounit _ _ _
      | with_reducible exact eqAlong_bAdjUnit _ _
      | with_reducible exact eqAlong_bAdjCounit _ _
      | with_reducible exact eqAlong_idAdjUnit _
      | with_reducible exact eqAlong_idAdjCounit _
      | with_reducible apply eqAlong_compUnit
      | with_reducible apply eqAlong_compCounit
      | with_reducible apply eqAlong_tensorAdjUnit
      | with_reducible apply eqAlong_tensorAdjCounit

end CategoryTheory.FinSemisimpleLinCat.Deligne
