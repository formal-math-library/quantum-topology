/-
The pentagonator of the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.Associator

/-!
# The pentagonator of the Deligne product

The two paths of reassociations from `((x ⊠ y) ⊠ z) ⊠ t` agree on pure tensors, so the
pentagonator has identities as components there and satisfies the associahedron axiom.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- The Deligne product with its reassociation. -/
noncomputable abbrev assocData : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k) :=
  ⟨tensor k, associator⟩

variable {k}

section Normal

variable {A A' B B' C C' : FinSemisimpleLinCat.{w, v, u} k}

theorem tensor_obj : (tensor.{w, v, u} k).obj (A, B) = prodObj A B := rfl

theorem tensor_map (f : A ⟶ A') (g : B ⟶ B') : (tensor k).map (f ×ₘ g) = tensorHom f g := rfl

theorem assocData_tensorObj : (assocData.{w, v, u} k).tensorObj A B = prodObj A B := rfl

theorem assocData_tensorHom (f : A ⟶ A') (g : B ⟶ B') :
    (assocData k).tensorHom f g = tensorHom f g := rfl

theorem assocData_assocApp : (assocData k).assocApp A B C = assocHom A B C := rfl

theorem assocData_assocNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (assocData k).assocNat f g h = assocNatIso f g h := rfl

variable {I : Type u} [Category.{v} I]

omit [IsAlgClosed k] in
theorem eqAlong_pasteNat {a b c a' b' c' : FinSemisimpleLinCat.{w, v, u} k} {f : a ⟶ a'}
    {g : b ⟶ b'} {h : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {P : I ⥤ a.carrier} {Q : I ⥤ b.carrier} [MapsTo x₁ P Q] {n₁ : f ≫ x₁' ≅ x₁ ≫ g}
    {n₂ : g ≫ x₂' ≅ x₂ ≫ h} (h₁ : EqAlong P n₁.hom) (h₂ : EqAlong Q n₂.hom) :
    EqAlong P (pasteNat n₁ n₂).hom :=
  (eqAlong_associator_inv _ _ _ _).comp ((h₁.whiskerRight _).comp
    ((eqAlong_associator _ _ _ _).comp
      ((EqAlong.whiskerLeft h₂).comp (eqAlong_associator_inv _ _ _ _))))

omit [IsAlgClosed k] in
theorem eqAlong_idNat (P : I ⥤ A.carrier) (f : A ⟶ B) : EqAlong P (idNat f).hom :=
  (eqAlong_rightUnitor P f).comp (eqAlong_leftUnitor_inv P f)

theorem eqAlong_tensorNat {a b a' b' c d c' d' : FinSemisimpleLinCat.{w, v, u} k} {f : a ⟶ a'}
    {f' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {g : c ⟶ c'} {g' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} {P : I ⥤ a.carrier} {Q : I ⥤ c.carrier} {σ : f ≫ x' ≅ x ≫ f'}
    {τ : g ≫ y' ≅ y ≫ g'} (hσ : EqAlong P σ.hom) (hτ : EqAlong Q τ.hom) :
    EqAlong (tens P Q) ((assocData k).tensorNat σ τ).hom :=
  (eqAlong_tensorComp f x' g y' P Q).inv.comp
    ((hσ.tensorHom₂ hτ).comp (eqAlong_tensorComp x f' y g' P Q))

theorem eqAlong_tensorHomIso {f f' : A ⟶ A'} {g g' : B ⟶ B'} {e₁ : f ≅ f'} {e₂ : g ≅ g'}
    {P : I ⥤ A.carrier} {Q : I ⥤ B.carrier} (h₁ : EqAlong P e₁.hom) (h₂ : EqAlong Q e₂.hom) :
    EqAlong (tens P Q) ((assocData k).tensorHomIso e₁ e₂).hom :=
  h₁.tensorHom₂ h₂

theorem eqAlong_tensorIdIso (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) :
    EqAlong (tens P Q) ((assocData k).tensorIdIso A B).hom :=
  eqAlong_tensorId P Q

theorem eqAlong_tensorIso3 {a b c d b' a' e f g e' : FinSemisimpleLinCat.{w, v, u} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e}
    {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g}
    {π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂}
    {P : I ⥤ a.carrier} {Q : I ⥤ a'.carrier} {P₁ : I ⥤ b.carrier} {Q₁ : I ⥤ e.carrier}
    [MapsTo x₁ P P₁] [MapsTo z₁ Q Q₁] (h₁ : EqAlong P π₁.hom) (h₂ : EqAlong Q π₂.hom) :
    EqAlong (tens P Q) ((assocData k).tensorIso3 π₁ π₂).hom :=
  (EqAlong.whiskerLeft (K := tensorHom x₁ z₁) (eqAlong_tensorComp x₂ x₃ z₂ z₃ P₁ Q₁).inv).comp
    ((eqAlong_tensorComp x₁ (x₂ ≫ x₃) z₁ (z₂ ≫ z₃) P Q).inv.comp
      ((h₁.tensorHom₂ h₂).comp (eqAlong_tensorComp y₁ y₂ w₁ w₂ P Q)))

end Normal

variable (A B C D : FinSemisimpleLinCat.{w, v, u} k)

/-- All pure tensors `((x ⊠ y) ⊠ z) ⊠ t`. -/
noncomputable abbrev pure₄ :
    ((A.carrier × B.carrier) × C.carrier) × D.carrier ⥤
      (prodObj (prodObj (prodObj A B) C) D).carrier :=
  tens
    (tens
      (tens
        (CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
          CategoryTheory.Prod.fst (A.carrier × B.carrier) C.carrier ⋙
            CategoryTheory.Prod.fst A.carrier B.carrier)
        (CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
          CategoryTheory.Prod.fst (A.carrier × B.carrier) C.carrier ⋙
            CategoryTheory.Prod.snd A.carrier B.carrier))
      (CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
        CategoryTheory.Prod.snd (A.carrier × B.carrier) C.carrier))
    (CategoryTheory.Prod.snd ((A.carrier × B.carrier) × C.carrier) D.carrier)

/-- The fourfold pure tensors are dense. -/
theorem dense₄ : IsLinearDense k (pure₄ A B C D) :=
  DeligneSum.isLinearDense_prod (C := (prodObj (prodObj A B) C).carrier) (D := D.carrier)
    (dense₃ (C := A) (D := B) (E := C)) IsLinearDense.id

/-- The component of the pentagonator. -/
noncomputable def pentagonCell :
    tensorHom (assocHom A B C) (𝟙 D) ≫ assocHom A (prodObj B C) D ≫
        tensorHom (𝟙 A) (assocHom B C D) ≅
      assocHom (prodObj A B) C D ≫ assocHom A B (prodObj C D) :=
  pureIso (dense₄ A B C D) _ _

variable {A B C D} {I : Type u} [Category.{v} I]

theorem eqAlong_pentagonCell (P : I ⥤ A.carrier) (Q : I ⥤ B.carrier) (R : I ⥤ C.carrier)
    (T : I ⥤ D.carrier) :
    EqAlong (tens (tens (tens P Q) R) T) (pentagonCell A B C D).hom := fun i =>
  eqAlong_pureIso (dense₄ A B C D) _ _ (((P.obj i, Q.obj i), R.obj i), T.obj i)

theorem pentagonCell_naturality {A B C D A' B' C' D' : FinSemisimpleLinCat.{w, v, u} k}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : D ⟶ D') :
    (assocData k).tensorHom ((assocData k).tensorHom ((assocData k).tensorHom f g) h) l ◁
          (pentagonCell A' B' C' D').hom ≫ ((assocData k).pentagonTargetNat f g h l).hom =
      ((assocData k).pentagonSourceNat f g h l).hom ≫ (pentagonCell A B C D).hom ▷
          (assocData k).tensorHom f ((assocData k).tensorHom g ((assocData k).tensorHom h l)) := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat]
  refine EqAlong.ext (dense₄ A B C D) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat

/-- The pentagonator of the Deligne product. -/
noncomputable def pentagonator : Bicategory.Pentagonator (assocData.{w, v, u} k) where
  app := pentagonCell
  naturality := pentagonCell_naturality

/-- All pure tensors `(((x ⊠ y) ⊠ z) ⊠ t) ⊠ s`. -/
noncomputable abbrev pure₅ (A B C D E : FinSemisimpleLinCat.{w, v, u} k) :
    (((A.carrier × B.carrier) × C.carrier) × D.carrier) × E.carrier ⥤
      (prodObj (prodObj (prodObj (prodObj A B) C) D) E).carrier :=
  tens
    (tens
      (tens
        (tens
          (CategoryTheory.Prod.fst (((A.carrier × B.carrier) × C.carrier) × D.carrier) E.carrier ⋙
            CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
              CategoryTheory.Prod.fst (A.carrier × B.carrier) C.carrier ⋙
                CategoryTheory.Prod.fst A.carrier B.carrier)
          (CategoryTheory.Prod.fst (((A.carrier × B.carrier) × C.carrier) × D.carrier) E.carrier ⋙
            CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
              CategoryTheory.Prod.fst (A.carrier × B.carrier) C.carrier ⋙
                CategoryTheory.Prod.snd A.carrier B.carrier))
        (CategoryTheory.Prod.fst (((A.carrier × B.carrier) × C.carrier) × D.carrier) E.carrier ⋙
          CategoryTheory.Prod.fst ((A.carrier × B.carrier) × C.carrier) D.carrier ⋙
            CategoryTheory.Prod.snd (A.carrier × B.carrier) C.carrier))
      (CategoryTheory.Prod.fst (((A.carrier × B.carrier) × C.carrier) × D.carrier) E.carrier ⋙
        CategoryTheory.Prod.snd ((A.carrier × B.carrier) × C.carrier) D.carrier))
    (CategoryTheory.Prod.snd (((A.carrier × B.carrier) × C.carrier) × D.carrier) E.carrier)

/-- The fivefold pure tensors are dense. -/
theorem dense₅ (A B C D E : FinSemisimpleLinCat.{w, v, u} k) :
    IsLinearDense k (pure₅ A B C D E) :=
  DeligneSum.isLinearDense_prod (C := (prodObj (prodObj (prodObj A B) C) D).carrier)
    (D := E.carrier) (dense₄ A B C D) IsLinearDense.id

theorem pentagonator_associahedron : (pentagonator.{w, v, u} (k := k)).Associahedron := by
  intro A B C D E
  dsimp only [pentagonator, assocData_tensorHom, assocData_tensorObj, assocData_assocApp,
    assocData_assocNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₅ A B C D E) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact (eqAlong_assocNatIso _ _ _ _ _ _).inv
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply eqAlong_tensorIso3
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

end CategoryTheory.FinSemisimpleLinCat.Deligne
