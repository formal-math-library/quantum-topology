import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TwoUnitorChange

/-!
# The 2-unitors of `End_C(M)`

The triangles of associativity and unit transformations of composites of module 2-functors commute
up to the unit constraints of the pseudofunctors.

## Main results

* `HigherFusion.ModuleTwoFunctor.leftTwoUnit_mem`,
  `HigherFusion.ModuleTwoFunctor.middleTwoUnit_mem`,
  `HigherFusion.ModuleTwoFunctor.rightTwoUnit_mem`: the comparisons of the sides of the triangles
  by unit constraints are module modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Plain

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] (E F : X ⥤ᵖ X)

/-- The unit constraint is the trivialisation of the image of an identity. -/
theorem mapId_eq_trivMap (p : X) (K : X ⥤ᵖ X) : K.mapId p = trivMap K (Iso.refl (𝟙 p)) :=
  Iso.ext (by simp [trivMap]; exact (Category.id_comp _).symm)

/-- A coherence isomorphism between trivialised composites. -/
theorem trivComp_left {o : X} {p : o ⟶ o} (v : p ≅ 𝟙 o) :
    whiskerRightIso v (𝟙 o) =
      trivComp v (Iso.refl (𝟙 o)) ≪≫ (trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).symm := by
  ext
  simp [trivComp]

/-- A coherence isomorphism between trivialised composites. -/
theorem trivComp_middle {o : X} {p : o ⟶ o} (v : p ≅ 𝟙 o) :
    (λ_ (p ≫ 𝟙 o)).symm = trivComp v (Iso.refl (𝟙 o)) ≪≫
      (trivComp (Iso.refl (𝟙 o)) (trivComp v (Iso.refl (𝟙 o)))).symm := by
  ext
  simp [trivComp]

/-- A coherence isomorphism between trivialised composites. -/
theorem trivComp_right {o : X} {p : o ⟶ o} (v : p ≅ 𝟙 o) :
    (λ_ (𝟙 o)).symm ≪≫ whiskerLeftIso (𝟙 o) ((λ_ (𝟙 o)).symm ≪≫ whiskerRightIso v.symm (𝟙 o)) =
      Iso.refl (𝟙 o) ≪≫ (trivComp (Iso.refl (𝟙 o)) (trivComp v (Iso.refl (𝟙 o)))).symm := by
  ext
  simp [trivComp]
  bicategory

/-- The component of the left triangle compares trivialisations. -/
theorem leftTwoUnit_component (p : X) :
    whiskerRightIso (F.mapId p) (𝟙 (F.obj p)) =
      trivComp (trivMap F (Iso.refl (𝟙 p))) (Iso.refl (𝟙 (F.obj p))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.obj p))) (Iso.refl (𝟙 (F.obj p)))).symm := by
  rw [← mapId_eq_trivMap]
  exact trivComp_left _

/-- The component of the middle triangle compares trivialisations. -/
theorem middleTwoUnit_component (p : X) :
    (λ_ (F.map (𝟙 p) ≫ 𝟙 (F.obj p))).symm =
      trivComp (trivMap F (Iso.refl (𝟙 p))) (Iso.refl (𝟙 (F.obj p))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.obj p)))
          (trivComp (trivMap ((Pseudofunctor.id X).comp F) (Iso.refl (𝟙 p)))
            (Iso.refl (𝟙 (F.obj p))))).symm := by
  have h : (trivMap ((Pseudofunctor.id X).comp F) (Iso.refl (𝟙 p)) : F.map (𝟙 p) ≅ 𝟙 (F.obj p)) =
      trivMap F (Iso.refl (𝟙 p)) := Iso.ext (by
        change F.map₂ (𝟙 (𝟙 p)) ≫ F.map₂ (𝟙 (𝟙 p)) ≫ (F.mapId p).hom =
          F.map₂ (𝟙 (𝟙 p)) ≫ (F.mapId p).hom
        rw [F.map₂_id, Category.id_comp, Category.id_comp])
  exact (trivComp_middle _).trans (by rw [← h]; rfl)

/-- The component of the right triangle compares trivialisations. -/
theorem rightTwoUnit_component (p : X) :
    (λ_ (𝟙 (F.obj p))).symm ≪≫ whiskerLeftIso (𝟙 (F.obj p))
        ((λ_ (𝟙 (F.obj p))).symm ≪≫ whiskerRightIso (F.mapId p).symm (𝟙 (F.obj p))) =
      Iso.refl (𝟙 (F.obj p)) ≪≫ (trivComp (Iso.refl (𝟙 (F.obj p)))
        (trivComp (trivMap (F.comp (Pseudofunctor.id X)) (Iso.refl (𝟙 p)))
          (Iso.refl (𝟙 (F.obj p))))).symm := by
  have h : (trivMap (F.comp (Pseudofunctor.id X)) (Iso.refl (𝟙 p)) : F.map (𝟙 p) ≅ 𝟙 (F.obj p)) =
      F.mapId p := Iso.ext (by
        change F.map₂ (𝟙 (𝟙 p)) ≫ (F.mapId p).hom ≫ 𝟙 _ = (F.mapId p).hom
        rw [F.map₂_id, Category.id_comp]; exact Category.comp_id _)
  exact (trivComp_right _).trans (by rw [← h]; rfl)

/-- The comparison of the two sides of the left triangle is natural. -/
theorem leftTwoUnitTrans_natural {a b : X} (f : a ⟶ b) :
    (((Pseudofunctor.id X).comp E).comp F).map f ◁
        (whiskerRightIso (F.mapId (E.obj b)) (𝟙 (F.obj (E.obj b)))).hom ≫
        ((assocTrans (Pseudofunctor.id X) E F ≫ leftUnitTrans (E.comp F)).naturality f).hom =
      ((hcompHom (leftUnitTrans E) (𝟙 F)).naturality f).hom ≫
        (whiskerRightIso (F.mapId (E.obj a)) (𝟙 (F.obj (E.obj a)))).hom ▷
          (E.comp F).map f := by
  erw [leftTwoUnit_component F (E.obj a), leftTwoUnit_component F (E.obj b)]
  rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
  have hr := fun {o o' : X} (g : o ⟶ o') => IsIdSquare.refl g
  exact IsIdSquare.natural
    (IsIdSquare.paste (IsIdSquare.map F (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
      (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
    (IsIdSquare.paste (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)
      (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))

/-- The comparison of the two sides of the middle triangle is natural. -/
theorem middleTwoUnitTrans_natural {a b : X} (f : a ⟶ b) :
    ((E.comp (Pseudofunctor.id X)).comp F).map f ◁
        ((λ_ (F.map (𝟙 (E.obj b)) ≫ 𝟙 (F.obj (E.obj b)))).symm).hom ≫
        ((assocTrans E (Pseudofunctor.id X) F ≫
          hcompHom (𝟙 E) (leftUnitTrans F)).naturality f).hom =
      ((hcompHom (rightUnitTrans E) (𝟙 F)).naturality f).hom ≫
        ((λ_ (F.map (𝟙 (E.obj a)) ≫ 𝟙 (F.obj (E.obj a)))).symm).hom ▷
          (E.comp F).map f := by
  erw [middleTwoUnit_component F (E.obj a), middleTwoUnit_component F (E.obj b)]
  rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
  have hr := fun {o o' : X} (g : o ⟶ o') => IsIdSquare.refl g
  exact IsIdSquare.natural
    (IsIdSquare.paste (IsIdSquare.map F (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
      (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
    (IsIdSquare.paste (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)
      (IsIdSquare.paste
        (IsIdSquare.map ((Pseudofunctor.id X).comp F) (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
        (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)))

/-- The comparison of the two sides of the right triangle is natural. -/
theorem rightTwoUnitTrans_natural {a b : X} (f : a ⟶ b) :
    ((E.comp F).comp (Pseudofunctor.id X)).map f ◁
        ((λ_ (𝟙 (F.obj (E.obj b)))).symm ≪≫ whiskerLeftIso _
            ((λ_ (𝟙 (F.obj (E.obj b)))).symm ≪≫ whiskerRightIso (F.mapId (E.obj b)).symm _)).hom ≫
        ((assocTrans E F (Pseudofunctor.id X) ≫
          hcompHom (𝟙 E) (rightUnitTrans F)).naturality f).hom =
      ((rightUnitTrans (E.comp F)).naturality f).hom ≫
        ((λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerLeftIso _
            ((λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerRightIso (F.mapId (E.obj a)).symm _)).hom ▷
          (E.comp F).map f := by
  erw [rightTwoUnit_component F (E.obj a), rightTwoUnit_component F (E.obj b)]
  rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
  have hr := fun {o o' : X} (g : o ⟶ o') => IsIdSquare.refl g
  exact IsIdSquare.natural (hr _)
    (IsIdSquare.paste (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)
      (IsIdSquare.paste
        (IsIdSquare.map (F.comp (Pseudofunctor.id X)) (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
        (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)))

/-- The component of the isomorphism of the left triangle. -/
theorem leftTwoUnitTransIso_app (a : X) :
    ((Pseudofunctor.StrongTrans.isoMk (fun a => whiskerRightIso (F.mapId (E.obj a)) (𝟙 (F.obj
      (E.obj a))))
        (leftTwoUnitTrans_natural E F) :
      hcompHom (leftUnitTrans E) (𝟙 F) ≅
        assocTrans (Pseudofunctor.id X) E F ≫ leftUnitTrans (E.comp F)).hom.as.app a) =
      (trivComp (trivMap F (Iso.refl (𝟙 (E.obj a)))) (Iso.refl (𝟙 (F.obj (E.obj a)))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.obj (E.obj a)))) (Iso.refl (𝟙 (F.obj (E.obj a))))).symm).hom :=
  congrArg Iso.hom (leftTwoUnit_component F (E.obj a))

/-- The component of the isomorphism of the middle triangle. -/
theorem middleTwoUnitTransIso_app (a : X) :
    ((Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (F.map (𝟙 (E.obj a)) ≫
      𝟙 (F.obj (E.obj a)))).symm)
        (middleTwoUnitTrans_natural E F) :
      hcompHom (rightUnitTrans E) (𝟙 F) ≅
        assocTrans E (Pseudofunctor.id X) F ≫ hcompHom (𝟙 E) (leftUnitTrans F)).hom.as.app a) =
      (trivComp (trivMap F (Iso.refl (𝟙 (E.obj a)))) (Iso.refl (𝟙 (F.obj (E.obj a)))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.obj (E.obj a)))) (trivComp (trivMap
          ((Pseudofunctor.id X).comp F) (Iso.refl (𝟙 (E.obj a)))) (Iso.refl (𝟙 (F.obj
          (E.obj a)))))).symm).hom :=
  congrArg Iso.hom (middleTwoUnit_component F (E.obj a))

/-- The component of the isomorphism of the right triangle. -/
theorem rightTwoUnitTransIso_app (a : X) :
    ((Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerLeftIso _
            ((λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerRightIso (F.mapId (E.obj a)).symm _))
        (rightTwoUnitTrans_natural E F) :
      rightUnitTrans (E.comp F) ≅
        assocTrans E F (Pseudofunctor.id X) ≫ hcompHom (𝟙 E) (rightUnitTrans F)).hom.as.app a) =
      ((Iso.refl (𝟙 (F.obj (E.obj a)))) ≪≫
        (trivComp (Iso.refl (𝟙 (F.obj (E.obj a)))) (trivComp (trivMap (F.comp
          (Pseudofunctor.id X)) (Iso.refl (𝟙 (E.obj a)))) (Iso.refl (𝟙 (F.obj
          (E.obj a)))))).symm).hom :=
  congrArg Iso.hom (rightTwoUnit_component F (E.obj a))

end Plain

namespace ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  (E F : ModuleTwoFunctor A A)

/-- The comparison of an identity transformation is a change along an identity. -/
theorem id_isChange (X : ModuleTwoFunctor A A) (c : C) (n : M) :
    IsChange (A.toActionData.actLeft c) ((𝟙 X : X ⟶ X).comparison c n).hom (𝟙 (X.χApp c n))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) := by
  have h := A.toActionData.changed_isChange c (Iso.refl (X.χApp c n))
  simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.refl_hom, id_whiskerRight,
    Category.id_comp] at h
  exact h

/-- The isomorphism of the left triangle commutes with the comparisons. -/
theorem leftTwoUnit_mem :
    Transformation.IsModuleModification
      (θ := (hcompTransformation (leftUnitTransformation E : (ModuleTwoFunctor.id A).comp E ⟶
        E) (𝟙 F) :
        ((ModuleTwoFunctor.id A).comp E).comp F ⟶ E.comp F))
      (θ' := ((assocTransformation (ModuleTwoFunctor.id A) E F :
          ((ModuleTwoFunctor.id A).comp E).comp F ⟶ (ModuleTwoFunctor.id A).comp (E.comp F)) ≫
        (leftUnitTransformation (E.comp F) :
          (ModuleTwoFunctor.id A).comp (E.comp F) ⟶ E.comp F) :
        ((ModuleTwoFunctor.id A).comp E).comp F ⟶ E.comp F))
      (Pseudofunctor.StrongTrans.isoMk (fun a => whiskerRightIso (F.mapId (E.obj a)) (𝟙 (F.obj
        (E.obj a))))
        (leftTwoUnitTrans_natural E.toPseudofunctor F.toPseudofunctor)).hom := fun c m => by
  let T := A.toActionData.actLeft c
  let θ : (ModuleTwoFunctor.id A).comp E ⟶ E := leftUnitTransformation E
  have hp : IsChange T (postComparison θ F c m).hom
      (F.χApp c (E.obj m) ◁ F.map₂ (leftUnitχIso E c m).hom)
      (F.map₂Iso (Iso.refl (𝟙 _)) ≪≫ F.mapId _) (F.map₂Iso (Iso.refl (𝟙 _)) ≪≫ F.mapId _) :=
    IsChange.post (T := T) F.toPseudofunctor (A.toActionData.actLeft c)
      (F.χApp c (E.obj m)) (F.χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange F c (Iso.refl (𝟙 _)))
      (A.toActionData.changed_isChange c (leftUnitχIso E c m))
  have hq : IsChange T (preComparison E (𝟙 F : F ⟶ F) c m).hom
      (𝟙 (F.χApp c (E.obj m)) ▷ F.map (E.χApp c m))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := F.map (E.χApp c m)) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (id_isChange F c (E.obj m))
  rw [comp_comparison_hom']
  erw [leftTwoUnitTransIso_app, leftTwoUnitTransIso_app]
  refine IsChange.mem ?_ ((A.toActionData.changed_isChange c
    (assocχIso (ModuleTwoFunctor.id A) E F c m)).comp
    (A.toActionData.changed_isChange c (leftUnitχIso (E.comp F) c m)))
  erw [← leftTwoUnit_change_eq]
  exact (hp.comp hq).of_eq (comp_comparison_hom' (postTransformation θ F)
    (preTransformation E (𝟙 F)) c m)

/-- The isomorphism of the middle triangle commutes with the comparisons. -/
theorem middleTwoUnit_mem :
    Transformation.IsModuleModification
      (θ := (hcompTransformation (rightUnitTransformation E : E.comp (ModuleTwoFunctor.id A) ⟶
        E) (𝟙 F) :
        (E.comp (ModuleTwoFunctor.id A)).comp F ⟶ E.comp F))
      (θ' := ((assocTransformation E (ModuleTwoFunctor.id A) F :
          (E.comp (ModuleTwoFunctor.id A)).comp F ⟶ E.comp ((ModuleTwoFunctor.id A).comp F)) ≫
        hcompTransformation (𝟙 E)
          (leftUnitTransformation F : (ModuleTwoFunctor.id A).comp F ⟶ F) :
        (E.comp (ModuleTwoFunctor.id A)).comp F ⟶ E.comp F))
      (Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (F.map (𝟙 (E.obj a)) ≫
        𝟙 (F.obj (E.obj a)))).symm)
        (middleTwoUnitTrans_natural E.toPseudofunctor F.toPseudofunctor)).hom := fun c m => by
  let T := A.toActionData.actLeft c
  let θ : E.comp (ModuleTwoFunctor.id A) ⟶ E := rightUnitTransformation E
  let φ : (ModuleTwoFunctor.id A).comp F ⟶ F := leftUnitTransformation F
  let K := (ModuleTwoFunctor.id A).comp F
  have hp : IsChange T (postComparison θ F c m).hom
      (F.χApp c (E.obj m) ◁ F.map₂ (rightUnitχIso E c m).hom)
      (F.map₂Iso (Iso.refl (𝟙 _)) ≪≫ F.mapId _) (F.map₂Iso (Iso.refl (𝟙 _)) ≪≫ F.mapId _) :=
    IsChange.post (T := T) F.toPseudofunctor (A.toActionData.actLeft c)
      (F.χApp c (E.obj m)) (F.χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange F c (Iso.refl (𝟙 _)))
      (A.toActionData.changed_isChange c (rightUnitχIso E c m))
  have hq : IsChange T (preComparison E (𝟙 F : F ⟶ F) c m).hom
      (𝟙 (F.χApp c (E.obj m)) ▷ F.map (E.χApp c m))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := F.map (E.χApp c m)) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (id_isChange F c (E.obj m))
  have hp₂ : IsChange T (postComparison (𝟙 E : E ⟶ E) K c m).hom
      (K.χApp c (E.obj m) ◁ K.map₂ (𝟙 (E.χApp c m)))
      (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) :=
    IsChange.post (T := T) K.toPseudofunctor (A.toActionData.actLeft c)
      (K.χApp c (E.obj m)) (K.χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange K c (Iso.refl (𝟙 _))) (id_isChange E c m)
  have hq₂ : IsChange T (preComparison E φ c m).hom
      ((leftUnitχIso F c (E.obj m)).hom ▷ F.map (E.χApp c m))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := F.map (E.χApp c m)) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (A.toActionData.changed_isChange c (leftUnitχIso F c (E.obj m)))
  rw [comp_comparison_hom']
  have hs : IsChange T ((hcompTransformation (𝟙 E) φ).comparison c m).hom _ _ _ :=
    (hp₂.comp hq₂).of_eq (comp_comparison_hom' (postTransformation (𝟙 E) K)
      (preTransformation E φ) c m)
  erw [middleTwoUnitTransIso_app, middleTwoUnitTransIso_app]
  refine IsChange.mem ?_ ((A.toActionData.changed_isChange c
    (assocχIso E (ModuleTwoFunctor.id A) F c m)).comp hs)
  erw [← middleTwoUnit_change_eq]
  exact (hp.comp hq).of_eq (comp_comparison_hom' (postTransformation θ F)
    (preTransformation E (𝟙 F)) c m)

/-- The isomorphism of the right triangle commutes with the comparisons. -/
theorem rightTwoUnit_mem :
    Transformation.IsModuleModification
      (θ := ((rightUnitTransformation (E.comp F)) :
        (E.comp F).comp (ModuleTwoFunctor.id A) ⟶ E.comp F))
      (θ' := (((assocTransformation E F (ModuleTwoFunctor.id A) :
          (E.comp F).comp (ModuleTwoFunctor.id A) ⟶ E.comp (F.comp (ModuleTwoFunctor.id A))) ≫
        hcompTransformation (𝟙 E)
          (rightUnitTransformation F : F.comp (ModuleTwoFunctor.id A) ⟶ F)) :
        (E.comp F).comp (ModuleTwoFunctor.id A) ⟶ E.comp F))
      (Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerLeftIso _
            ((λ_ (𝟙 (F.obj (E.obj a)))).symm ≪≫ whiskerRightIso (F.mapId (E.obj a)).symm _))
        (rightTwoUnitTrans_natural E.toPseudofunctor F.toPseudofunctor)).hom := fun c m => by
  let T := A.toActionData.actLeft c
  let φ : F.comp (ModuleTwoFunctor.id A) ⟶ F := rightUnitTransformation F
  let K := F.comp (ModuleTwoFunctor.id A)
  have hp₂ : IsChange T (postComparison (𝟙 E : E ⟶ E) K c m).hom
      (K.χApp c (E.obj m) ◁ K.map₂ (𝟙 (E.χApp c m)))
      (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) :=
    IsChange.post (T := T) K.toPseudofunctor (A.toActionData.actLeft c)
      (K.χApp c (E.obj m)) (K.χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange K c (Iso.refl (𝟙 _))) (id_isChange E c m)
  have hq₂ : IsChange T (preComparison E φ c m).hom
      ((rightUnitχIso F c (E.obj m)).hom ▷ F.map (E.χApp c m))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := F.map (E.χApp c m)) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (A.toActionData.changed_isChange c (rightUnitχIso F c (E.obj m)))
  rw [comp_comparison_hom']
  have hs : IsChange T ((hcompTransformation (𝟙 E) φ).comparison c m).hom _ _ _ :=
    (hp₂.comp hq₂).of_eq (comp_comparison_hom' (postTransformation (𝟙 E) K)
      (preTransformation E φ) c m)
  erw [rightTwoUnitTransIso_app, rightTwoUnitTransIso_app]
  refine IsChange.mem ?_ ((A.toActionData.changed_isChange c
    (assocχIso E F (ModuleTwoFunctor.id A) c m)).comp hs)
  erw [← rightTwoUnit_change_eq]
  exact A.toActionData.changed_isChange c (rightUnitχIso (E.comp F) c m)

end ModuleTwoFunctor

end HigherFusion
