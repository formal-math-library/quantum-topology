/-
Components of the structure 2-cells of a Deligne symmetric monoidal structure at pure tensors.
-/
import Canon.Lemmas.DelignePseudomonoid.OfBraided
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Components of 2-cells at pure tensors

For 2-cells of `LinCat^ss_k`: the components of composites, whiskerings and structural cells,
and, for a Deligne symmetric monoidal structure, the components at pure tensors of the
comparison cells of the tensor product and of the counit of the braiding.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k]

section Components

variable {C D E F' : FinSemisimpleLinCat.{w, v, u} k}

/-- The component of a composite of 2-cells is the composite of the components. -/
theorem app_comp {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H) (x : C) :
    NatTrans.app (η ≫ θ) x = NatTrans.app η x ≫ NatTrans.app θ x :=
  rfl

/-- The component of an identity 2-cell is an identity. -/
theorem app_id (F : C ⟶ D) (x : C) : NatTrans.app (𝟙 F) x = 𝟙 (F.functor.obj x) :=
  rfl

/-- The component of a left whiskering. -/
theorem app_whiskerLeft (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) (x : C) :
    NatTrans.app (F ◁ η) x = NatTrans.app η (F.functor.obj x) :=
  rfl

/-- The component of a right whiskering. -/
theorem app_whiskerRight {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E) (x : C) :
    NatTrans.app (η ▷ H) x = H.functor.map (NatTrans.app η x) :=
  rfl

/-- The components of the associator are identities. -/
theorem app_associator_hom (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : C) :
    NatTrans.app (α_ F G H).hom x = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj x))) :=
  rfl

/-- The components of the inverse associator are identities. -/
theorem app_associator_inv (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : C) :
    NatTrans.app (α_ F G H).inv x = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj x))) :=
  rfl

/-- The components of the left unitor are identities. -/
theorem app_leftUnitor_hom (F : C ⟶ D) (x : C) :
    NatTrans.app (λ_ F).hom x = 𝟙 (F.functor.obj x) :=
  rfl

/-- The components of the inverse left unitor are identities. -/
theorem app_leftUnitor_inv (F : C ⟶ D) (x : C) :
    NatTrans.app (λ_ F).inv x = 𝟙 (F.functor.obj x) :=
  rfl

/-- The components of the right unitor are identities. -/
theorem app_rightUnitor_hom (F : C ⟶ D) (x : C) :
    NatTrans.app (ρ_ F).hom x = 𝟙 (F.functor.obj x) :=
  rfl

/-- The components of the inverse right unitor are identities. -/
theorem app_rightUnitor_inv (F : C ⟶ D) (x : C) :
    NatTrans.app (ρ_ F).inv x = 𝟙 (F.functor.obj x) :=
  rfl

/-- A component may be computed at an isomorphic object. -/
theorem app_of_iso {F G : C ⟶ D} (η : F ⟶ G) {x y : C} (e : x ≅ y) :
    NatTrans.app η x =
      F.functor.map e.hom ≫ NatTrans.app η y ≫ G.functor.map e.inv := by
  have h := NatTrans.naturality η e.hom
  calc NatTrans.app η x
      = NatTrans.app η x ≫ G.functor.map e.hom ≫ G.functor.map e.inv := by
        rw [← G.functor.map_comp, e.hom_inv_id, G.functor.map_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, ← h, Category.assoc]

/-- The component of a composite of invertible 2-cells. -/
theorem appIso_trans {F G H : C ⟶ D} (e : F ≅ G) (e' : G ≅ H) (x : C) :
    appIso (e ≪≫ e') x = appIso e x ≪≫ appIso e' x :=
  rfl

/-- The component of an inverse invertible 2-cell. -/
theorem appIso_symm {F G : C ⟶ D} (e : F ≅ G) (x : C) : appIso e.symm x = (appIso e x).symm :=
  rfl

/-- The component of an identity invertible 2-cell. -/
theorem appIso_refl (F : C ⟶ D) (x : C) : appIso (Iso.refl F) x = Iso.refl (F.functor.obj x) :=
  rfl

/-- The component of an associator is an identity. -/
theorem appIso_associator (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : C) :
    appIso (α_ F G H) x = Iso.refl (H.functor.obj (G.functor.obj (F.functor.obj x))) :=
  rfl

/-- A composite of functors maps an isomorphism step by step. -/
theorem mapIso_comp {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D) (G : D ⥤ E)
    {X Y : C} (e : X ≅ Y) : (F ⋙ G).mapIso e = G.mapIso (F.mapIso e) :=
  Iso.ext rfl

/-- An identity functor maps an isomorphism to itself. -/
theorem mapIso_id {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) : (𝟭 C).mapIso e = e :=
  Iso.ext rfl

/-- A component of an invertible 2-cell may be computed at an isomorphic object. -/
theorem appIso_of_iso {F G : C ⟶ D} (η : F ≅ G) {x y : C} (e : x ≅ y) :
    appIso η x = F.functor.mapIso e ≪≫ appIso η y ≪≫ (G.functor.mapIso e).symm :=
  Iso.ext (app_of_iso η.hom e)

/-- The component of the 2-cell of an invertible 2-cell, as that of an isomorphism. -/
theorem app_hom_eq {F G : C ⟶ D} (e : F ≅ G) (x : C) : NatTrans.app e.hom x = (appIso e x).hom :=
  rfl

/-- The component of the inverse of an invertible 2-cell, as that of an isomorphism. -/
theorem app_inv_eq {F G : C ⟶ D} (e : F ≅ G) (x : C) :
    NatTrans.app e.inv x = (appIso e x).symm.hom :=
  rfl

/-- The inverse of the component of an invertible 2-cell. -/
theorem appIso_inv {F G : C ⟶ D} (e : F ≅ G) (x : C) : (appIso e x).inv = NatTrans.app e.inv x :=
  rfl

end Components

/-- An isomorphism is determined by its composite with another one. -/
theorem eq_trans_symm {C : Type*} [Category C] {X Y Z : C} {a : X ≅ Y} {b : Z ≅ Y} {c : X ≅ Z}
    (h : c ≪≫ b = a) : c = a ≪≫ b.symm := by
  rw [← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

namespace DeligneSymMonBicat

variable (V : DeligneSymMonBicat.{w, v, u} k) {C C' C'' D D' D'' : FinSemisimpleLinCat.{w, v, u} k}

/-- The component at a pure tensor of a tensor product of 2-cells. -/
theorem app_map₂_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G') (x : C) (y : D) :
    NatTrans.app (V.monoidal.tensor.map₂ (η ×ₘ θ)) (V.box.pure x y) =
      (V.box.mapPure F G x y).hom ≫ V.box.pureHom (NatTrans.app η x) (NatTrans.app θ y) ≫
        (V.box.mapPure F' G' x y).inv :=
  (Iso.eq_comp_inv (V.box.mapPure F' G' x y)).2 (V.box.boxMap_map₂ η θ x y) |>.trans
    (Category.assoc _ _ _)

/-- The component at a pure tensor of a tensor product of invertible 2-cells. -/
theorem app_tensorHomIso_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (e₁ : F ≅ F') (e₂ : G ≅ G')
    (x : C) (y : D) :
    NatTrans.app (V.monoidal.tensorHomIso e₁ e₂).hom (V.box.pure x y) =
      (V.box.mapPure F G x y).hom ≫
        V.box.pureHom (NatTrans.app e₁.hom x) (NatTrans.app e₂.hom y) ≫
          (V.box.mapPure F' G' x y).inv :=
  V.app_map₂_pure e₁.hom e₂.hom x y

/-- The component at a pure tensor of the comparison `1 ⊗ 1 ≅ 1`. -/
theorem app_tensorIdIso_pure (x : C) (y : D) :
    NatTrans.app (V.monoidal.tensorIdIso C D).hom (V.box.pure x y) =
      (V.box.mapPure (𝟙 C) (𝟙 D) x y).hom :=
  V.box.boxMap_id C D x y

/-- The component at a pure tensor of the inverse of the comparison `1 ⊗ 1 ≅ 1`. -/
theorem app_tensorIdIso_inv_pure (x : C) (y : D) :
    NatTrans.app (V.monoidal.tensorIdIso C D).inv (V.box.pure x y) =
      (V.box.mapPure (𝟙 C) (𝟙 D) x y).inv := by
  have h := appIso_inv (V.monoidal.tensorIdIso C D) (V.box.pure x y)
  rw [← h]
  exact congrArg Iso.inv (Iso.ext (V.app_tensorIdIso_pure x y) :
    appIso (V.monoidal.tensorIdIso C D) (V.box.pure x y) = V.box.mapPure (𝟙 C) (𝟙 D) x y)

/-- The component at a pure tensor of the tensorator. -/
theorem app_tensorator_pure (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : C) (y : D) :
    NatTrans.app (tensorator V.monoidal.tensor F F' G G').hom (V.box.pure x y) =
      (V.monoidal.tensorHom F' G').functor.map (V.box.mapPure F G x y).hom ≫
        (V.box.mapPure F' G' (F.functor.obj x) (G.functor.obj y)).hom ≫
          (V.box.mapPure (F ≫ F') (G ≫ G') x y).inv :=
  (Iso.eq_comp_inv (V.box.mapPure (F ≫ F') (G ≫ G') x y)).2
    (V.box.boxMap_comp F F' G G' x y) |>.trans (Category.assoc _ _ _)

/-- The composite of two pure tensors of isomorphisms. -/
theorem pureIso_trans {x x' x'' : C} {y y' y'' : D} (f : x ≅ x') (f' : x' ≅ x'') (g : y ≅ y')
    (g' : y' ≅ y'') : V.pureIso f g ≪≫ V.pureIso f' g' = V.pureIso (f ≪≫ f') (g ≪≫ g') :=
  Iso.ext (V.box.pureHom_comp f.hom f'.hom g.hom g'.hom).symm

/-- The pure tensor of identities, as isomorphisms. -/
theorem pureIso_refl (x : C) (y : D) :
    V.pureIso (Iso.refl x) (Iso.refl y) = Iso.refl (V.box.pure x y) :=
  Iso.ext (V.box.pureHom_id x y)

/-- Two successive images of pure tensors of isomorphisms merge. -/
theorem mapIso_pureIso_trans {E : FinSemisimpleLinCat.{w, v, u} k}
    (F : V.monoidal.tensorObj C D ⥤ E) {x x' x'' : C} {y y' y'' : D} (f : x ≅ x')
    (f' : x' ≅ x'') (g : y ≅ y') (g' : y' ≅ y'') :
    F.mapIso (V.pureIso f g) ≪≫ F.mapIso (V.pureIso f' g') =
      F.mapIso (V.pureIso (f ≪≫ f') (g ≪≫ g')) := by
  rw [← Functor.mapIso_trans, pureIso_trans]

/-- Two successive images of pure tensors of isomorphisms merge, before a further isomorphism. -/
theorem mapIso_pureIso_trans_assoc {E : FinSemisimpleLinCat.{w, v, u} k}
    (F : V.monoidal.tensorObj C D ⥤ E) {x x' x'' : C} {y y' y'' : D} (f : x ≅ x')
    (f' : x' ≅ x'') (g : y ≅ y') (g' : y' ≅ y'') {z : E} (h : F.obj (V.box.pure x'' y'') ≅ z) :
    F.mapIso (V.pureIso f g) ≪≫ F.mapIso (V.pureIso f' g') ≪≫ h =
      F.mapIso (V.pureIso (f ≪≫ f') (g ≪≫ g')) ≪≫ h := by
  rw [← Iso.trans_assoc, mapIso_pureIso_trans]

/-- The inverse of a pure tensor of isomorphisms. -/
theorem pureIso_symm {x x' : C} {y y' : D} (f : x ≅ x') (g : y ≅ y') :
    (V.pureIso f g).symm = V.pureIso f.symm g.symm :=
  rfl

/-- The identification `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` is natural in isomorphisms. -/
theorem mapIso_pureIso (F : C ⟶ C') (G : D ⟶ D') {x x' : C} {y y' : D} (f : x ≅ x') (g : y ≅ y') :
    (V.monoidal.tensorHom F G).functor.mapIso (V.pureIso f g) =
      V.box.mapPure F G x y ≪≫ V.pureIso (F.functor.mapIso f) (G.functor.mapIso g) ≪≫
        (V.box.mapPure F G x' y').symm := by
  ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact V.mapPure_natural F G f.hom g.hom

/-- The component at a pure tensor of a tensor product of invertible 2-cells, as an
isomorphism. -/
theorem appIso_tensorHomIso_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (e₁ : F ≅ F') (e₂ : G ≅ G')
    (x : C) (y : D) :
    appIso (V.monoidal.tensorHomIso e₁ e₂) (V.box.pure x y) =
      V.box.mapPure F G x y ≪≫ V.pureIso (appIso e₁ x) (appIso e₂ y) ≪≫
        (V.box.mapPure F' G' x y).symm :=
  Iso.ext (V.app_tensorHomIso_pure e₁ e₂ x y)

/-- The component at a pure tensor of the tensorator, as an isomorphism. -/
theorem appIso_tensorator_pure (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : C) (y : D) :
    appIso (tensorator V.monoidal.tensor F F' G G') (V.box.pure x y) =
      (V.monoidal.tensorHom F' G').functor.mapIso (V.box.mapPure F G x y) ≪≫
        V.box.mapPure F' G' (F.functor.obj x) (G.functor.obj y) ≪≫
          (V.box.mapPure (F ≫ F') (G ≫ G') x y).symm :=
  Iso.ext (V.app_tensorator_pure F F' G G' x y)

/-- The component at a pure tensor of the comparison `1 ⊗ 1 ≅ 1`, as an isomorphism. -/
theorem appIso_tensorIdIso_pure (x : C) (y : D) :
    appIso (V.monoidal.tensorIdIso C D) (V.box.pure x y) = V.box.mapPure (𝟙 C) (𝟙 D) x y :=
  Iso.ext (V.app_tensorIdIso_pure x y)

/-- The component at a pure tensor of the naturality square of the associator. -/
theorem appIso_assocNat_pure {E E' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D')
    (H : E ⟶ E') (x : C) (y : D) (z : E) :
    appIso (V.monoidal.assocNat F G H) (V.box.pure (V.box.pure x y) z) =
      (V.monoidal.assocApp C' D' E').functor.mapIso
          (V.box.mapPure (V.monoidal.tensorHom F G) H (V.box.pure x y) z ≪≫
            V.pureIso (V.box.mapPure F G x y) (Iso.refl (H.functor.obj z))) ≪≫
        V.assocPure (F.functor.obj x) (G.functor.obj y) (H.functor.obj z) ≪≫
        ((V.monoidal.tensorHom F (V.monoidal.tensorHom G H)).functor.mapIso
            (V.assocPure x y z) ≪≫
          V.box.mapPure F (V.monoidal.tensorHom G H) x (V.box.pure y z) ≪≫
          V.pureIso (Iso.refl (F.functor.obj x)) (V.box.mapPure G H y z)).symm := by
  rw [← Iso.trans_assoc]
  exact eq_trans_symm (Iso.ext (V.assocPure_map F G H x y z))

/-- The component at a pure tensor of the middle 2-unitor. -/
theorem appIso_middleApp_pure (x : C) (y : D) :
    appIso (V.monoidal.twoUnitors.middleApp C D) (V.box.pure (V.box.pure x V.unitObj) y) =
      ((V.monoidal.tensorHom (𝟙 C) (V.monoidal.tensorUnit.lApp D)).functor.mapIso
          (V.assocPure x V.unitObj y) ≪≫
        V.box.mapPure (𝟙 C) (V.monoidal.tensorUnit.lApp D) x (V.box.pure V.unitObj y) ≪≫
        V.pureIso (Iso.refl x) (V.leftPure y)) ≪≫
      (V.box.mapPure (V.monoidal.tensorUnit.rApp C) (𝟙 D) (V.box.pure x V.unitObj) y ≪≫
        V.pureIso (V.rightPure x) (Iso.refl y)).symm := by
  exact eq_trans_symm (Iso.ext (V.middleUnitor_pure x y))

/-- The component at a pure tensor of the comparison `(f ≫ g) ⊗ 1 ≅ (f ⊗ 1) ≫ (g ⊗ 1)`. -/
theorem appIso_tensorCompRight_pure (F : C ⟶ C') (F' : C' ⟶ C'') (x : C) (y : D) :
    appIso (V.monoidal.tensorCompRight F F' D) (V.box.pure x y) =
      V.box.mapPure (F ≫ F') (𝟙 D) x y ≪≫
        (V.box.mapPure F' (𝟙 D) (F.functor.obj x) y).symm ≪≫
          ((V.monoidal.tensorHom F' (𝟙 D)).functor.mapIso (V.box.mapPure F (𝟙 D) x y)).symm := by
  rw [TensorAssociator.tensorCompRight, appIso_trans, appIso_symm, appIso_tensorHomIso_pure,
    appIso_tensorator_pure, appIso_refl, show appIso (λ_ (𝟙 D)).symm y = Iso.refl y from rfl]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of the comparison `1 ⊗ (f ≫ g) ≅ (1 ⊗ f) ≫ (1 ⊗ g)`. -/
theorem appIso_tensorCompLeft_pure (G : D ⟶ D') (G' : D' ⟶ D'') (x : C) (y : D) :
    appIso (V.monoidal.tensorCompLeft C G G') (V.box.pure x y) =
      V.box.mapPure (𝟙 C) (G ≫ G') x y ≪≫
        (V.box.mapPure (𝟙 C) G' x (G.functor.obj y)).symm ≪≫
          ((V.monoidal.tensorHom (𝟙 C) G').functor.mapIso (V.box.mapPure (𝟙 C) G x y)).symm := by
  rw [TensorAssociator.tensorCompLeft, appIso_trans, appIso_symm, appIso_tensorHomIso_pure,
    appIso_tensorator_pure, appIso_refl, show appIso (λ_ (𝟙 C)).symm x = Iso.refl x from rfl]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of `e ⊗ 1` for a 2-cell `e` from a composite of two 1-cells to
a composite of three. -/
theorem appIso_tensorRightIso₂₃_pure {a b c b' c' E : FinSemisimpleLinCat.{w, v, u} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (x : a) (z : E) :
    appIso (V.monoidal.tensorRightIso₂₃ e E) (V.box.pure x z) =
      (V.monoidal.tensorHom x₂ (𝟙 E)).functor.mapIso (V.box.mapPure x₁ (𝟙 E) x z) ≪≫
        V.box.mapPure x₂ (𝟙 E) (x₁.functor.obj x) z ≪≫
        V.pureIso (appIso e x) (Iso.refl z) ≪≫
        ((V.monoidal.tensorHom y₃ (𝟙 E)).functor.mapIso
            ((V.monoidal.tensorHom y₂ (𝟙 E)).functor.mapIso (V.box.mapPure y₁ (𝟙 E) x z) ≪≫
              V.box.mapPure y₂ (𝟙 E) (y₁.functor.obj x) z) ≪≫
          V.box.mapPure y₃ (𝟙 E) (y₂.functor.obj (y₁.functor.obj x)) z).symm := by
  rw [TensorAssociator.tensorRightIso₂₃, appIso_trans, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorCompRight_pure, appIso_tensorHomIso_pure, appIso_tensorCompRight_pure,
    show appIso (whiskerLeftIso (V.monoidal.tensorHom y₁ (𝟙 E))
      (V.monoidal.tensorCompRight y₂ y₃ E)) (V.box.pure x z) =
      appIso (V.monoidal.tensorCompRight y₂ y₃ E)
        ((V.monoidal.tensorHom y₁ (𝟙 E)).functor.obj (V.box.pure x z)) from rfl,
    appIso_of_iso (V.monoidal.tensorCompRight y₂ y₃ E) (V.box.mapPure y₁ (𝟙 E) x z),
    appIso_tensorCompRight_pure, appIso_refl]
  simp only [Functor.mapIso_trans, mapIso_comp, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
    Iso.symm_self_id_assoc, categoryStruct_comp_functor, categoryStruct_id_functor,
    Functor.id_obj]

/-- The component at a pure tensor of `1 ⊗ e` for a 2-cell `e` from a composite of two 1-cells to
a composite of three. -/
theorem appIso_tensorLeftIso₂₃_pure {a b c b' c' E : FinSemisimpleLinCat.{w, v, u} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (z : E) (x : a) :
    appIso (V.monoidal.tensorLeftIso₂₃ E e) (V.box.pure z x) =
      (V.monoidal.tensorHom (𝟙 E) x₂).functor.mapIso (V.box.mapPure (𝟙 E) x₁ z x) ≪≫
        V.box.mapPure (𝟙 E) x₂ z (x₁.functor.obj x) ≪≫
        V.pureIso (Iso.refl z) (appIso e x) ≪≫
        ((V.monoidal.tensorHom (𝟙 E) y₃).functor.mapIso
            ((V.monoidal.tensorHom (𝟙 E) y₂).functor.mapIso (V.box.mapPure (𝟙 E) y₁ z x) ≪≫
              V.box.mapPure (𝟙 E) y₂ z (y₁.functor.obj x)) ≪≫
          V.box.mapPure (𝟙 E) y₃ z (y₂.functor.obj (y₁.functor.obj x))).symm := by
  rw [TensorAssociator.tensorLeftIso₂₃, appIso_trans, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorCompLeft_pure, appIso_tensorHomIso_pure, appIso_tensorCompLeft_pure,
    show appIso (whiskerLeftIso (V.monoidal.tensorHom (𝟙 E) y₁)
      (V.monoidal.tensorCompLeft E y₂ y₃)) (V.box.pure z x) =
      appIso (V.monoidal.tensorCompLeft E y₂ y₃)
        ((V.monoidal.tensorHom (𝟙 E) y₁).functor.obj (V.box.pure z x)) from rfl,
    appIso_of_iso (V.monoidal.tensorCompLeft E y₂ y₃) (V.box.mapPure (𝟙 E) y₁ z x),
    appIso_tensorCompLeft_pure, appIso_refl]
  simp only [Functor.mapIso_trans, mapIso_comp, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
    Iso.symm_self_id_assoc, categoryStruct_comp_functor, categoryStruct_id_functor,
    Functor.id_obj]

/-- The component at a pure tensor of the interchanger. -/
theorem appIso_tensorInterchange_pure (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D) :
    appIso (V.monoidal.tensorInterchange F G) (V.box.pure x y) =
      (V.monoidal.tensorHom (𝟙 C') G).functor.mapIso (V.box.mapPure F (𝟙 D) x y) ≪≫
        V.box.mapPure (𝟙 C') G (F.functor.obj x) y ≪≫
        ((V.monoidal.tensorHom F (𝟙 D')).functor.mapIso (V.box.mapPure (𝟙 C) G x y) ≪≫
          V.box.mapPure F (𝟙 D') x (G.functor.obj y)).symm := by
  rw [TensorAssociator.tensorInterchange, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorHomIso_pure, appIso_tensorator_pure, appIso_tensorator_pure,
    show appIso (ρ_ F ≪≫ (λ_ F).symm) x = Iso.refl (F.functor.obj x) from
      Iso.ext (Category.comp_id _),
    show appIso (λ_ G ≪≫ (ρ_ G).symm) y = Iso.refl (G.functor.obj y) from
      Iso.ext (Category.comp_id _)]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of pure tensors of the interchanger of two 1-cells out of
tensor products. -/
theorem appIso_tensorInterchange₂_pure {E E' : FinSemisimpleLinCat.{w, v, u} k}
    (F : V.monoidal.tensorObj C C' ⟶ E) (G : V.monoidal.tensorObj D D' ⟶ E') (x : C) (x' : C')
    (y : D) (y' : D') :
    appIso (V.monoidal.tensorInterchange₂ F G)
        (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
      (V.monoidal.tensorHom (𝟙 E) G).functor.mapIso
          (V.box.mapPure F (V.monoidal.tensorHom (𝟙 D) (𝟙 D')) (V.box.pure x x')
              (V.box.pure y y') ≪≫
            V.pureIso (Iso.refl _) (V.box.mapPure (𝟙 D) (𝟙 D') y y')) ≪≫
        V.box.mapPure (𝟙 E) G (F.functor.obj (V.box.pure x x')) (V.box.pure y y') ≪≫
        ((V.monoidal.tensorHom F (𝟙 E')).functor.mapIso
            (V.box.mapPure (V.monoidal.tensorHom (𝟙 C) (𝟙 C')) G (V.box.pure x x')
                (V.box.pure y y') ≪≫
              V.pureIso (V.box.mapPure (𝟙 C) (𝟙 C') x x') (Iso.refl _)) ≪≫
          V.box.mapPure F (𝟙 E') (V.box.pure x x') (G.functor.obj (V.box.pure y y'))).symm := by
  rw [TensorAssociator.tensorInterchange₂, appIso_trans, appIso_trans,
    appIso_tensorInterchange_pure,
    show ∀ {H H' : V.monoidal.tensorObj (V.monoidal.tensorObj C C')
          (V.monoidal.tensorObj D D') ⟶ _} (e : H ≅ H') (K : _ ⟶ V.monoidal.tensorObj E E'),
      appIso (whiskerRightIso e K) (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
        K.functor.mapIso (appIso e (V.box.pure (V.box.pure x x') (V.box.pure y y'))) from
      fun e K => Iso.ext rfl,
    show ∀ {H H' : V.monoidal.tensorObj (V.monoidal.tensorObj C C')
          (V.monoidal.tensorObj D D') ⟶ _} (e : H ≅ H') (K : _ ⟶ V.monoidal.tensorObj E E'),
      appIso (whiskerRightIso e K) (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
        K.functor.mapIso (appIso e (V.box.pure (V.box.pure x x') (V.box.pure y y'))) from
      fun e K => Iso.ext rfl,
    appIso_tensorHomIso_pure, appIso_tensorHomIso_pure, appIso_symm, appIso_tensorIdIso_pure,
    appIso_tensorIdIso_pure, appIso_refl, appIso_refl]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of the naturality square of the braiding. -/
theorem appIso_bNat_pure (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D) :
    appIso (V.symmetric.braiding.bNat F G) (V.box.pure x y) =
      (V.symmetric.braiding.bApp C' D').functor.mapIso (V.box.mapPure F G x y) ≪≫
        V.braidPure (F.functor.obj x) (G.functor.obj y) ≪≫
        ((V.monoidal.tensorHom G F).functor.mapIso (V.braidPure x y) ≪≫
          V.box.mapPure G F y x).symm := by
  rw [← Iso.trans_assoc]
  exact eq_trans_symm (Iso.ext (V.braidPure_map F G x y))

/-- The component at a pure tensor of the pentagonator. -/
theorem appIso_pentagonator_pure {A A' : FinSemisimpleLinCat.{w, v, u} k} (x : A) (y : A')
    (z : C) (t : D) :
    appIso (V.monoidal.pentagonator.app A A' C D)
        (V.box.pure (V.box.pure (V.box.pure x y) z) t) =
      ((V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp A' C D)).functor.mapIso
          ((V.monoidal.assocApp A (V.monoidal.tensorObj A' C) D).functor.mapIso
              (V.box.mapPure (V.monoidal.assocApp A A' C) (𝟙 D)
                  (V.box.pure (V.box.pure x y) z) t ≪≫
                V.pureIso (V.assocPure x y z) (Iso.refl t)) ≪≫
            V.assocPure x (V.box.pure y z) t) ≪≫
        V.box.mapPure (𝟙 A) (V.monoidal.assocApp A' C D) x (V.box.pure (V.box.pure y z) t) ≪≫
        V.pureIso (Iso.refl x) (V.assocPure y z t)) ≪≫
      ((V.monoidal.assocApp A A' (V.monoidal.tensorObj C D)).functor.mapIso
          (V.assocPure (V.box.pure x y) z t) ≪≫
        V.assocPure x y (V.box.pure z t)).symm :=
  eq_trans_symm (Iso.ext (V.pentagonator_pure x y z t))

/-- The component at a pure tensor of the first hexagonator. -/
theorem appIso_hexR_pure {A A' : FinSemisimpleLinCat.{w, v, u} k} (x : A) (y : A') (z : C) :
    appIso (V.symmetric.hexagonators.hexR A A' C) (V.box.pure (V.box.pure x y) z) =
      ((V.monoidal.assocApp A' C A).functor.mapIso
          ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj A' C)).functor.mapIso
              (V.assocPure x y z) ≪≫
            V.braidPure x (V.box.pure y z)) ≪≫
        V.assocPure y z x) ≪≫
      ((V.monoidal.tensorHom (𝟙 A') (V.symmetric.braiding.bApp A C)).functor.mapIso
          ((V.monoidal.assocApp A' A C).functor.mapIso
              (V.box.mapPure (V.symmetric.braiding.bApp A A') (𝟙 C) (V.box.pure x y) z ≪≫
                V.pureIso (V.braidPure x y) (Iso.refl z)) ≪≫
            V.assocPure y x z) ≪≫
        V.box.mapPure (𝟙 A') (V.symmetric.braiding.bApp A C) y (V.box.pure x z) ≪≫
        V.pureIso (Iso.refl y) (V.braidPure x z)).symm :=
  eq_trans_symm (Iso.ext (V.hexR_pure x y z))

/-- The component at a pure tensor of the second hexagonator. -/
theorem appIso_hexS_pure {A A' : FinSemisimpleLinCat.{w, v, u} k} (x : A) (y : A') (z : C) :
    appIso (V.symmetric.hexagonators.hexS A A' C) (V.box.pure x (V.box.pure y z)) =
      ((V.monoidal.assocInvApp C A A').functor.mapIso
          ((V.symmetric.braiding.bApp (V.monoidal.tensorObj A A') C).functor.mapIso
              (V.box.assocInvPure (V.assocPure x y z)) ≪≫
            V.braidPure (V.box.pure x y) z) ≪≫
        V.box.assocInvPure (V.assocPure z x y)) ≪≫
      ((V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 A')).functor.mapIso
          ((V.monoidal.assocInvApp A C A').functor.mapIso
              (V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A' C) x (V.box.pure y z) ≪≫
                V.pureIso (Iso.refl x) (V.braidPure y z)) ≪≫
            V.box.assocInvPure (V.assocPure x z y)) ≪≫
        V.box.mapPure (V.symmetric.braiding.bApp A C) (𝟙 A') (V.box.pure x z) y ≪≫
        V.pureIso (V.braidPure x z) (Iso.refl y)).symm :=
  eq_trans_symm (Iso.ext (V.hexS_pure x y z))

/-- The counit of the associator at the value of the associator cancels the unit. -/
theorem app_assocCounitIso_assocApp {E : FinSemisimpleLinCat.{w, v, u} k}
    (p : V.monoidal.tensorObj (V.monoidal.tensorObj C D) E) :
    (V.monoidal.assocApp C D E).functor.map
        (NatTrans.app (V.monoidal.assocUnitIso C D E).hom p) ≫
      NatTrans.app (V.monoidal.assocCounitIso C D E).hom
        ((V.monoidal.assocApp C D E).functor.obj p) = 𝟙 _ := by
  have h := congrArg (fun t => NatTrans.app t p)
    (V.monoidal.assocAdjunction C D E).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, app_comp, app_whiskerLeft, app_whiskerRight,
    app_associator_hom, app_id, app_leftUnitor_hom, app_rightUnitor_inv,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
    Category.comp_id, Category.id_comp, Functor.map_id] at h
  exact h

/-- The component at a pure tensor of the counit of the associator. -/
theorem appIso_assocCounitIso_pure {E : FinSemisimpleLinCat.{w, v, u} k} (x : C) (y : D) (z : E) :
    appIso (V.monoidal.assocCounitIso C D E) (V.box.pure x (V.box.pure y z)) =
      (V.monoidal.assocApp C D E).functor.mapIso (V.box.assocInvPure (V.assocPure x y z)) ≪≫
        V.assocPure x y z := by
  have h : appIso (V.monoidal.assocCounitIso C D E)
        ((V.monoidal.assocApp C D E).functor.obj (V.box.pure (V.box.pure x y) z)) =
      ((V.monoidal.assocApp C D E).functor.mapIso
        (appIso (V.monoidal.assocUnitIso C D E) (V.box.pure (V.box.pure x y) z))).symm := by
    ext
    rw [Iso.symm_hom, ← Iso.hom_comp_eq_id]
    exact V.app_assocCounitIso_assocApp (V.box.pure (V.box.pure x y) z)
  rw [appIso_of_iso (V.monoidal.assocCounitIso C D E) (V.assocPure x y z).symm, h,
    DeligneBox.assocInvPure]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, mapIso_comp, mapIso_id,
    Functor.mapIso_trans, Functor.mapIso_symm, Iso.symm_symm_eq, Iso.trans_assoc]

section Cells

variable {A : FinSemisimpleLinCat.{w, v, u} k} {m : V.monoidal.tensorObj A A ⟶ A}

/-- The component at a pure tensor of the associator cell read through the inverse of the
associativity equivalence, given that of the associator cell. -/
theorem appIso_assocInv_pure
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m) {x y z : A}
    {X : m.functor.obj (V.box.pure (m.functor.obj (V.box.pure x y)) z) ≅
      m.functor.obj (V.box.pure x (m.functor.obj (V.box.pure y z)))}
    (hX : appIso α (V.box.pure (V.box.pure x y) z) =
      m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫ X ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm) :
    appIso (Pseudomonoid.assocInv m α) (V.box.pure x (V.box.pure y z)) =
      m.functor.mapIso (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) ≪≫
        X.symm ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom m (𝟙 A)).functor.mapIso
            (V.box.assocInvPure (V.assocPure x y z)) ≪≫
          V.box.mapPure m (𝟙 A) (V.box.pure x y) z)).symm := by
  let G := V.monoidal.tensorHom (𝟙 A) m ≫ m
  rw [Pseudomonoid.assocInv, appIso_trans, appIso_trans, appIso_trans,
    show appIso (λ_ G).symm (V.box.pure x (V.box.pure y z)) = Iso.refl _ from rfl,
    show appIso (whiskerRightIso (V.monoidal.assocCounitIso A A A).symm G)
        (V.box.pure x (V.box.pure y z)) =
      G.functor.mapIso (appIso (V.monoidal.assocCounitIso A A A)
        (V.box.pure x (V.box.pure y z))).symm from Iso.ext rfl,
    show appIso (whiskerLeftIso (V.monoidal.assocInvApp A A A) α.symm)
        (V.box.pure x (V.box.pure y z)) =
      (appIso α ((V.monoidal.assocInvApp A A A).functor.obj
        (V.box.pure x (V.box.pure y z)))).symm from Iso.ext rfl,
    appIso_of_iso α (V.box.assocInvPure (V.assocPure x y z)), appIso_assocCounitIso_pure,
    appIso_associator, hX]
  simp only [G, categoryStruct_comp_functor, mapIso_comp, Functor.mapIso_trans,
    Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [Iso.refl_trans, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc]

/-- The component at a pure tensor of the associator cell read through the inverse of the
associativity equivalence, for cells of a braided category. -/
theorem BraidedCells.appIso_assocInv {V : DeligneSymMonBicat.{w, v, u} k}
    {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
    (K : V.BraidedCells A) (x y z : A) :
    appIso (Pseudomonoid.assocInv K.m K.α) (V.box.pure x (V.box.pure y z)) =
      K.m.functor.mapIso (V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)) ≪≫
        (K.assocIso x y z).symm ≪≫
        (K.m.functor.mapIso ((V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
            (V.box.assocInvPure (V.assocPure x y z)) ≪≫
          V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z)).symm :=
  V.appIso_assocInv_pure K.α (K.appIso_assoc x y z)

end Cells

/-- The counit of the braiding at the value of the braiding cancels the unit. -/
theorem app_bCounitIso_bApp (p : V.monoidal.tensorObj C D) :
    (V.symmetric.braiding.bApp C D).functor.map
        (NatTrans.app (braidUnitIso V.symmetric.braiding C D).hom p) ≫
      NatTrans.app (V.symmetric.braiding.bCounitIso C D).hom
        ((V.symmetric.braiding.bApp C D).functor.obj p) = 𝟙 _ := by
  have h := congrArg (fun t => NatTrans.app t p)
    (V.symmetric.braiding.bAdjunction C D).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, app_comp, app_whiskerLeft, app_whiskerRight,
    app_associator_hom, app_id, app_leftUnitor_hom, app_rightUnitor_inv,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
    Category.comp_id, Category.id_comp, Functor.map_id] at h
  exact h

end DeligneSymMonBicat

end CategoryTheory.FinSemisimpleLinCat
