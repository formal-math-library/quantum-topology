import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.HigherFusion.FusionTwo.EndPentagonator
import Canon.HigherFusion.FusionTwo.EndTwoUnitors
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Cell
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.UnitNatural

/-!
# The pentagonator and 2-unitors of `End_C(M)`

The isomorphisms of module transformations of the pentagon and the triangles of composition are
modifications in the module 2-functors.

## Main definitions

* `HigherFusion.LinearModuleEnd.pentagonator`: the pentagonator of composition.
* `HigherFusion.LinearModuleEnd.twoUnitors`: the 2-unitors of composition.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component of the pentagonator: at each object the comparison of the unit constraints. -/
noncomputable def pentagonApp (E F G H : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj
          ((tensorAssociator k A).tensorObj E F) G) H) ⟶
        (tensorAssociator k A).tensorObj E ((tensorAssociator k A).tensorObj F
          ((tensorAssociator k A).tensorObj G H))) _
      ((tensorAssociator k A).tensorHom ((tensorAssociator k A).assocApp E F G) (𝟙 H) ≫
        (tensorAssociator k A).assocApp E ((tensorAssociator k A).tensorObj F G) H ≫
          (tensorAssociator k A).tensorHom (𝟙 E) ((tensorAssociator k A).assocApp F G H))
      ((tensorAssociator k A).assocApp ((tensorAssociator k A).tensorObj E F) G H ≫
        (tensorAssociator k A).assocApp E F ((tensorAssociator k A).tensorObj G H)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk
      (fun m => whiskerRightIso (whiskerRightIso (H.1.mapId _) _ ≪≫ λ_ _) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫
        whiskerRightIso (((F.1.toPseudofunctor.comp G.1.toPseudofunctor).comp
          H.1.toPseudofunctor).mapId (E.1.obj m)) _)
      (pentagonTrans_natural E.1.toPseudofunctor F.1.toPseudofunctor G.1.toPseudofunctor
        H.1.toPseudofunctor))
    (pentagon_mem E.1 F.1 G.1 H.1))

/-- The isomorphism of the pentagon is natural in the four 2-functors. -/
theorem pentagonIso_natural {E F G H E' F' G' H' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F')
    (h : G ⟶ G') (q : H ⟶ H') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom
      ((tensorAssociator k A).tensorHom f g) h) q ◁
        (pentagonApp k A E' F' G' H').hom ≫
        ((tensorAssociator k A).pentagonTargetNat f g h q).hom =
      ((tensorAssociator k A).pentagonSourceNat f g h q).hom ≫
        (pentagonApp k A E F G H).hom ▷
          (tensorAssociator k A).tensorHom f ((tensorAssociator k A).tensorHom g
            ((tensorAssociator k A).tensorHom h q)) := by
  let S := tensorAssociator k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  have hA := fun {a b c a' b' c' : LinearModuleEnd k A} (u : a ⟶ a') (v : b ⟶ b')
      (x : c ⟶ c') (n : M) => cellApp_assocNat k A u v x n
  have h₁ := cellApp_tensorNat k A (S.assocNat f g h) (idNat q) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hR := isUnitSquare_tensor_right q.hom.trans (hA f g h m)
    (n := cellApp k A (S.tensorNat (S.assocNat f g h) (idNat q)).hom m) h₁
  have h₃ := cellApp_tensorNat k A (idNat f) (S.assocNat g h q) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hN := IsUnitSquare.refl (H.1.map (G.1.map (F.1.map (f.hom.trans.app m))))
  have hL := isUnitSquare_tensor_left (S.tensorHom (S.tensorHom g h) q).hom.trans hN
    (hA g h q (E'.1.obj m))
    (n := cellApp k A (S.tensorNat (idNat f) (S.assocNat g h q)).hom m) h₃
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  let X := E.1.obj m
  let X' := E'.1.obj m
  let P := (F.1.comp G.1).comp H.1
  let P' := (F'.1.comp G'.1).comp H'.1
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (P.map₂Iso (Iso.refl (𝟙 X)) ≪≫ P.mapId X) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (P'.map₂Iso (Iso.refl (𝟙 X')) ≪≫ P'.mapId X') _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  let o := G.1.obj (F.1.obj X)
  let o' := G'.1.obj (F'.1.obj X')
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (H.1.map₂Iso (Iso.refl (𝟙 o)) ≪≫ H.1.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (H'.1.map₂Iso (Iso.refl (𝟙 o')) ≪≫ H'.1.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hS := IsUnitSquare.paste (n := cellIso k A (S.tensorNat (S.assocNat f g h) (idNat q)) m) hR'
    (n₂ := cellIso k A (pasteNat (S.assocNat f (S.tensorHom g h) q)
      (S.tensorNat (idNat f) (S.assocNat g h q))) m)
    (IsUnitSquare.paste (n := cellIso k A (S.assocNat f (S.tensorHom g h) q) m)
      (hA f (S.tensorHom g h) q m)
      (n₂ := cellIso k A (S.tensorNat (idNat f) (S.assocNat g h q)) m) hL')
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat (S.tensorHom f g) h q) m)
    (hA (S.tensorHom f g) h q m)
    (n₂ := cellIso k A (S.assocNat f g (S.tensorHom h q)) m) (hA f g (S.tensorHom h q) m)
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _)
    (pentagonTransIso_app E'.1.toPseudofunctor F'.1.toPseudofunctor G'.1.toPseudofunctor
      H'.1.toPseudofunctor m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _)
      (pentagonTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor G.1.toPseudofunctor
        H.1.toPseudofunctor m)).symm)
  refine IsUnitSquare.natural (hS.congr (κ₁ := _) ?_ rfl rfl) hT
  exact (pentagon_rebracket G.1.toPseudofunctor H.1.toPseudofunctor (F.1.map (f.hom.trans.app m))
    (g.hom.trans.app (E'.1.obj m)) (h.hom.trans.app (F'.1.obj (E'.1.obj m)))
    (q.hom.trans.app (G'.1.obj (F'.1.obj (E'.1.obj m)))))

/-- The pentagonator of composition. -/
noncomputable def pentagonator : Pentagonator (tensorAssociator k A) where
  app := pentagonApp k A
  naturality := pentagonIso_natural k A

/-- The component of `λ`: at each object the comparison of the unit constraints. -/
noncomputable def lambdaApp (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj
      (tensorUnit k A).unit E) F) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorAssociator k A).tensorHom ((tensorUnit k A).lApp E) (𝟙 F))
      ((tensorAssociator k A).assocApp (tensorUnit k A).unit E F ≫
        (tensorUnit k A).lApp ((tensorAssociator k A).tensorObj E F)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk
      (fun m => whiskerRightIso (F.1.mapId (E.1.obj m)) (𝟙 (F.1.obj (E.1.obj m))))
      (leftTwoUnitTrans_natural E.1.toPseudofunctor F.1.toPseudofunctor))
    (leftTwoUnit_mem E.1 F.1))

/-- The isomorphism of the left triangle is natural in the two 2-functors. -/
theorem leftTwoUnitIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom (𝟙
      (tensorUnit k A).unit) f) g ◁
        (lambdaApp k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat (𝟙 (tensorUnit k A).unit) f g)
          ((tensorUnit k A).lNat ((tensorAssociator k A).tensorHom f g))).hom =
      ((tensorAssociator k A).tensorNat ((tensorUnit k A).lNat f) (idNat g)).hom ≫
        (lambdaApp k A E F).hom ▷ (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  have hl := fun {a a' : LinearModuleEnd k A} (u : a ⟶ a') (n : M) =>
    (IsUnitSquare.mk_whiskerRight ((a.1.mapId n).hom ▷ u.hom.trans.app n ≫ (λ_ _).hom)).of_eq
      (m := cellApp k A (U.lNat u).hom n) rfl rfl
  have h₁ := cellApp_tensorNat k A (U.lNat f) (idNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hR := isUnitSquare_tensor_right g.hom.trans (hl f m)
    (n := cellApp k A (S.tensorNat (U.lNat f) (idNat g)).hom m) h₁
  let o := E.1.obj m
  let o' := E'.1.obj m
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (F.1.map₂Iso (Iso.refl (𝟙 o)) ≪≫ F.1.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (F'.1.map₂Iso (Iso.refl (𝟙 o')) ≪≫ F'.1.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat (𝟙 U.unit) f g) m)
    (cellApp_assocNat k A (𝟙 U.unit) f g m)
    (n₂ := cellIso k A (U.lNat (S.tensorHom f g)) m) (hl (S.tensorHom f g) m)
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _)
    (leftTwoUnitTransIso_app E'.1.toPseudofunctor F'.1.toPseudofunctor m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _)
      (leftTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m)).symm)
  refine IsUnitSquare.natural (hR'.congr (κ₁ := _) ?_ rfl rfl) hT
  exact left_rebracket F.1.toPseudofunctor (E.1.mapId m).hom (f.hom.trans.app m)
    (g.hom.trans.app (E'.1.obj m))

/-- The component of `μ`: at each object the comparison of the unit constraints. -/
noncomputable def muApp (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj E
      (tensorUnit k A).unit) F) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorAssociator k A).tensorHom ((tensorUnit k A).rApp E) (𝟙 F))
      ((tensorAssociator k A).assocApp E (tensorUnit k A).unit F ≫
        (tensorAssociator k A).tensorHom (𝟙 E) ((tensorUnit k A).lApp F)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk
      (fun m => (λ_ (F.1.map (𝟙 (E.1.obj m)) ≫ 𝟙 (F.1.obj (E.1.obj m)))).symm)
      (middleTwoUnitTrans_natural E.1.toPseudofunctor F.1.toPseudofunctor))
    (middleTwoUnit_mem E.1 F.1))

/-- The isomorphism of the middle triangle is natural in the two 2-functors. -/
theorem middleTwoUnitIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom f (𝟙
      (tensorUnit k A).unit)) g ◁
        (muApp k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat f (𝟙 (tensorUnit k A).unit) g)
          ((tensorAssociator k A).tensorNat (idNat f) ((tensorUnit k A).lNat g))).hom =
      ((tensorAssociator k A).tensorNat ((tensorUnit k A).rNat f) (idNat g)).hom ≫
        (muApp k A E F).hom ▷
                (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  have hr := fun {a a' : LinearModuleEnd k A} (u : a ⟶ a') (n : M) =>
    (IsUnitSquare.mk_whiskerRight
      (u.hom.trans.app n ◁ 𝟙 (𝟙 _) ≫ (ρ_ (u.hom.trans.app n)).hom)).of_eq
      (m := cellApp k A (U.rNat u).hom n) (κ' := (ρ_ (u.hom.trans.app n)).hom) rfl
      (by rw [whiskerLeft_id, Category.id_comp])
  have h₁ := cellApp_tensorNat k A (U.rNat f) (idNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hR := isUnitSquare_tensor_right g.hom.trans (hr f m)
    (n := cellApp k A (S.tensorNat (U.rNat f) (idNat g)).hom m) h₁
  let o := E.1.obj m
  let o' := E'.1.obj m
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (F.1.map₂Iso (Iso.refl (𝟙 o)) ≪≫ F.1.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (F'.1.map₂Iso (Iso.refl (𝟙 o')) ≪≫ F'.1.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hl := (IsUnitSquare.mk_whiskerRight
    ((F.1.mapId o').hom ▷ g.hom.trans.app o' ≫ (λ_ _).hom)).of_eq
      (m := cellApp k A (U.lNat g).hom o') rfl rfl
  let P := ((ModuleTwoFunctor.id A).comp F.1)
  let P' := ((ModuleTwoFunctor.id A).comp F'.1)
  have h₃ := cellApp_tensorNat k A (idNat f) (U.lNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hL := isUnitSquare_tensor_left (S.tensorHom (𝟙 U.unit) g).hom.trans
    (IsUnitSquare.refl (F.1.map (f.hom.trans.app m))) hl
    (n := cellApp k A (S.tensorNat (idNat f) (U.lNat g)).hom m) h₃
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (P.map₂Iso (Iso.refl (𝟙 o)) ≪≫ P.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (P'.map₂Iso (Iso.refl (𝟙 o')) ≪≫ P'.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat f (𝟙 U.unit) g) m)
    (cellApp_assocNat k A f (𝟙 U.unit) g m)
    (n₂ := cellIso k A (S.tensorNat (idNat f) (U.lNat g)) m) hL'
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _)
    (middleTwoUnitTransIso_app E'.1.toPseudofunctor F'.1.toPseudofunctor m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _)
      (middleTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m)).symm)
  refine IsUnitSquare.natural (hR'.congr (κ₁ := _) ?_ rfl rfl) hT
  exact middle_rebracket F.1.toPseudofunctor (f.hom.trans.app m) (g.hom.trans.app o')

/-- The component of `ρ`: at each object the comparison of the unit constraints. -/
noncomputable def rhoApp (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj E F)
      (tensorUnit k A).unit) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorUnit k A).rApp ((tensorAssociator k A).tensorObj E F))
      ((tensorAssociator k A).assocApp E F (tensorUnit k A).unit ≫
        (tensorAssociator k A).tensorHom (𝟙 E) ((tensorUnit k A).rApp F)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk
      (fun m => (λ_ (𝟙 (F.1.obj (E.1.obj m)))).symm ≪≫ whiskerLeftIso _
        ((λ_ (𝟙 (F.1.obj (E.1.obj m)))).symm ≪≫
          whiskerRightIso (F.1.mapId (E.1.obj m)).symm _))
      (rightTwoUnitTrans_natural E.1.toPseudofunctor F.1.toPseudofunctor))
    (rightTwoUnit_mem E.1 F.1))

/-- The isomorphism of the right triangle is natural in the two 2-functors. -/
theorem rightTwoUnitIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom f g) (𝟙
      (tensorUnit k A).unit) ◁
        (rhoApp k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat f g (𝟙 (tensorUnit k A).unit))
          ((tensorAssociator k A).tensorNat (idNat f) ((tensorUnit k A).rNat g))).hom =
      ((tensorUnit k A).rNat ((tensorAssociator k A).tensorHom f g)).hom ≫
        (rhoApp k A E F).hom ▷
                (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  have hr := fun {a a' : LinearModuleEnd k A} (u : a ⟶ a') (n : M) =>
    (IsUnitSquare.mk_whiskerRight
      (u.hom.trans.app n ◁ 𝟙 (𝟙 _) ≫ (ρ_ (u.hom.trans.app n)).hom)).of_eq
      (m := cellApp k A (U.rNat u).hom n) (κ' := (ρ_ (u.hom.trans.app n)).hom) rfl
      (by rw [whiskerLeft_id, Category.id_comp])
  let o := E.1.obj m
  let o' := E'.1.obj m
  let P := F.1.comp (ModuleTwoFunctor.id A)
  let P' := F'.1.comp (ModuleTwoFunctor.id A)
  have h₃ := cellApp_tensorNat k A (idNat f) (U.rNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hL := isUnitSquare_tensor_left (S.tensorHom g (𝟙 U.unit)).hom.trans
    (IsUnitSquare.refl (F.1.map (f.hom.trans.app m))) (hr g o')
    (n := cellApp k A (S.tensorNat (idNat f) (U.rNat g)).hom m) h₃
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (P.map₂Iso (Iso.refl (𝟙 o)) ≪≫ P.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (P'.map₂Iso (Iso.refl (𝟙 o')) ≪≫ P'.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat f g (𝟙 U.unit)) m)
    (cellApp_assocNat k A f g (𝟙 U.unit) m)
    (n₂ := cellIso k A (S.tensorNat (idNat f) (U.rNat g)) m) hL'
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _)
    (rightTwoUnitTransIso_app E'.1.toPseudofunctor F'.1.toPseudofunctor m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _)
      (rightTwoUnitTransIso_app E.1.toPseudofunctor F.1.toPseudofunctor m)).symm)
  refine IsUnitSquare.natural ((hr (S.tensorHom f g) m).congr (κ₁ := _) ?_ rfl rfl) hT
  exact right_rebracket (F.1.map (f.hom.trans.app m)) (g.hom.trans.app o')

/-- The 2-unitors of composition. -/
noncomputable def twoUnitors : TwoUnitors (tensorUnit k A) where
  lambda := lambdaApp k A
  lambda_naturality := leftTwoUnitIso_natural k A
  mu := muApp k A
  mu_naturality := middleTwoUnitIso_natural k A
  rho := rhoApp k A
  rho_naturality := rightTwoUnitIso_natural k A

end HigherFusion.LinearModuleEnd
