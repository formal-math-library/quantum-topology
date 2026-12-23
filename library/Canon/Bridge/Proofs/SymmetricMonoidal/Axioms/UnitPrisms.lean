/-
The axioms (SM2) in both encodings.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.UnitCells

/-!
# (SM2.i) and (SM2.ii)

The two unit prisms of a bundled symmetric monoidal bicategory give the two unit equations of its
unbundled data.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

/-- The equation (SM2.i). -/
theorem symMonData_sm2i (a c d : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM2i M.carrier _ (symMonData M) a c d := by
  let := symMonData M
  let o := M.monoidal.tensorObj
  let T := fun {w x y z : M.carrier} (f : w ⟶ x) (g : y ⟶ z) => M.monoidal.tensorHom f g
  let A := M.monoidal.assocApp
  let I := M.monoidal.tensorUnit.unit
  let l := M.monoidal.tensorUnit.lApp
  let r := M.monoidal.tensorUnit.rApp
  let ri := M.rightUnitorInvApp
  have h := M.monoidal.unitPrism₂ a c d
  let E : T (𝟙 a) (A I c d) ≫ T (𝟙 a) (l (o c d)) ⟶ T (𝟙 a) (T (l c) (𝟙 d)) :=
    (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (A I c d) (l (o c d)) ≪≫
      M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.twoUnitors.leftApp c d)).hom
  have hm : ∀ (x y : M.carrier), (SymmetricMonoidalBicategoryData.middleUnit x y).hom =
      T (ri x) (𝟙 y) ◁ (M.monoidal.twoUnitors.middleApp x y).hom ≫
        (tensorator M.monoidal.tensor (ri x) (r x) (𝟙 y) (𝟙 y) ≪≫
          M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso x) (λ_ (𝟙 y)) ≪≫
          M.monoidal.tensorIdIso x y).hom := fun _ _ => rfl
  have hN : ∀ {x y : M.carrier} (f : x ⟶ y),
      SymmetricMonoidalBicategoryData.associatorNatFirst f c d =
        M.monoidal.assocNat f (𝟙 c) (𝟙 d) ≪≫ whiskerLeftIso (A x c d)
          (M.monoidal.tensorHomIso (Iso.refl f) (M.monoidal.tensorIdIso c d)) := fun _ => rfl
  have key := assocNatFirst_cancel M (M.monoidal.tensorUnit.rightUnitor.counitAppIso a)
    (f := ri a) (g := r a) c d
  have hc := comp₃TensorRight_cancel M (x₁ := T (ri a) (𝟙 c)) (x₂ := A a I c)
    (x₃ := T (𝟙 a) (l c)) (M.monoidal.twoUnitors.middleApp a c).hom
    (tensorator M.monoidal.tensor (ri a) (r a) (𝟙 c) (𝟙 c) ≪≫
      M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso a) (λ_ (𝟙 c)) ≪≫
      M.monoidal.tensorIdIso a c).hom d
  have hE : (SymmetricMonoidalBicategoryData.compTensorLeft a
        (SymmetricMonoidalBicategoryData.associator SymmetricMonoidalBicategoryData.unit c d).hom
        (SymmetricMonoidalBicategoryData.leftUnitor (o c d)).hom).hom ≫
      SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 a))
        (SymmetricMonoidalBicategoryData.leftUnit c d).inv = E := by
    simp [E, SymmetricMonoidalBicategoryData.compTensorLeft,
      SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorIso,
      symMonData_tensor, TensorAssociator.tensorHomIso, tensorator]
    erw [← M.monoidal.tensor.map₂_comp]
    congr 2
    apply Prod.ext
    · simp
    · exact Category.id_comp _
  have hr : ∀ x, (SymmetricMonoidalBicategoryData.rightUnitor x).hom = ri x := fun _ => rfl
  have hl : ∀ x, (SymmetricMonoidalBicategoryData.leftUnitor x).hom = l x := fun _ => rfl
  have hu : (SymmetricMonoidalBicategoryData.unit : M.carrier) = I := rfl
  have hn : (SymmetricMonoidalBicategoryData.associatorNatSecond a (l c) d).inv =
      (M.monoidal.assocNat (𝟙 a) (l c) (𝟙 d)).inv := rfl
  unfold SymmetricMonoidalBicategoryData.SM2i
  simp only [hm, hN]
  show 𝟙 (T (T (ri a) (𝟙 c)) (𝟙 d) ≫ T (A a I c) (𝟙 d) ≫ A a (o I c) d ≫
        T (𝟙 a) (A I c d) ≫ T (𝟙 a) (l (o c d))) ⊗≫
      T (T (ri a) (𝟙 c)) (𝟙 d) ◁ (M.monoidal.pentagonator.app a I c d).hom ▷
        T (𝟙 a) (l (o c d)) ⊗≫
      (M.monoidal.assocNat (ri a) (𝟙 c) (𝟙 d) ≪≫ whiskerLeftIso (A a c d)
          (M.monoidal.tensorHomIso (Iso.refl (ri a)) (M.monoidal.tensorIdIso c d))).hom ▷
        (A a I (o c d) ≫ T (𝟙 a) (l (o c d))) ⊗≫
      A a c d ◁ (T (ri a) (𝟙 (o c d)) ◁ (M.monoidal.twoUnitors.middleApp a (o c d)).hom ≫
        (show T (ri a) (𝟙 (o c d)) ≫ T (r a) (𝟙 (o c d)) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (ri a) (r a) (𝟙 (o c d)) (𝟙 (o c d)) ≪≫
            M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso a) (λ_ _) ≪≫
            M.monoidal.tensorIdIso a (o c d)).hom) ⊗≫ 𝟙 (A a c d) =
    𝟙 _ ⊗≫ T (T (ri a) (𝟙 c)) (𝟙 d) ◁ T (A a I c) (𝟙 d) ◁ A a (o I c) d ◁
        ((SymmetricMonoidalBicategoryData.compTensorLeft a

              (SymmetricMonoidalBicategoryData.associator SymmetricMonoidalBicategoryData.unit c d).hom
            (SymmetricMonoidalBicategoryData.leftUnitor (o c d)).hom).hom ≫
          SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 a))
            (SymmetricMonoidalBicategoryData.leftUnit c d).inv :
          T (𝟙 a) (A I c d) ≫ T (𝟙 a) (l (o c d)) ⟶ T (𝟙 a) (T (l c) (𝟙 d))) ⊗≫
      T (T (ri a) (𝟙 c)) (𝟙 d) ◁ T (A a I c) (𝟙 d) ◁
        (M.monoidal.assocNat (𝟙 a) (l c) (𝟙 d)).inv ⊗≫
      ((SymmetricMonoidalBicategoryData.comp₃TensorRight (T (ri a) (𝟙 c)) (A a I c)
            (T (𝟙 a) (l c)) d).hom ≫
          M.monoidal.tensor.map₂ ((T (ri a) (𝟙 c) ◁ (M.monoidal.twoUnitors.middleApp a c).hom ≫
              (tensorator M.monoidal.tensor (ri a) (r a) (𝟙 c) (𝟙 c) ≪≫
                M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso a)
                  (λ_ (𝟙 c)) ≪≫ M.monoidal.tensorIdIso a c).hom) ×ₘ 𝟙 (𝟙 d)) ≫
          (M.monoidal.tensorIdIso (o a c) d).hom :
        T (T (ri a) (𝟙 c)) (𝟙 d) ≫ T (A a I c) (𝟙 d) ≫ T (T (𝟙 a) (l c)) (𝟙 d) ⟶
          𝟙 (o (o a c) d)) ▷ A a c d ⊗≫ 𝟙 (A a c d)
  erw [hE, hc]
  simp only [o, T, A, I, l, r, ri, E] at key h ⊢
  have main := prism_cancel
    (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a)
        (M.monoidal.assocApp M.monoidal.tensorUnit.unit c d)
        (M.monoidal.tensorUnit.lApp (M.monoidal.tensorObj c d)) ≪≫
      M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.twoUnitors.leftApp c d) :
      M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp M.monoidal.tensorUnit.unit c d) ≫
        M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.lApp (M.monoidal.tensorObj c d)) ≅
      M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom (M.monoidal.tensorUnit.lApp c) (𝟙 d)))
    (M.monoidal.pentagonator.app a M.monoidal.tensorUnit.unit c d).hom
    (M.monoidal.twoUnitors.middleApp a (M.monoidal.tensorObj c d)).hom
    (M.monoidal.assocNat (𝟙 a) (M.monoidal.tensorUnit.lApp c) (𝟙 d)).inv
    (show M.monoidal.tensorHom (M.monoidal.assocApp a M.monoidal.tensorUnit.unit c) (𝟙 d) ≫
        M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.lApp c)) (𝟙 d) ⟶
        M.monoidal.tensorHom (M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp a) (𝟙 c)) (𝟙 d) from
      (tensorator M.monoidal.tensor (M.monoidal.assocApp a M.monoidal.tensorUnit.unit c)
          (M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.lApp c)) (𝟙 d) (𝟙 d) ≪≫
        M.monoidal.tensorHomIso (M.monoidal.twoUnitors.middleApp a c) (λ_ (𝟙 d))).hom)
    _ _ _ _ (by
      refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_)
      · simp only [Iso.trans_inv]
        bicategory
      · simp only [Iso.trans_hom, whiskerLeftIso_hom]
        bicategory) key
  exact main


/-- The equation (SM2.ii). -/
theorem symMonData_sm2ii (a b d : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM2ii M.carrier _ (symMonData M) a b d := by
  let := symMonData M
  let o := M.monoidal.tensorObj
  let T := fun {w x y z : M.carrier} (f : w ⟶ x) (g : y ⟶ z) => M.monoidal.tensorHom f g
  let A := M.monoidal.assocApp
  let I := M.monoidal.tensorUnit.unit
  let l := M.monoidal.tensorUnit.lApp
  let r := M.monoidal.tensorUnit.rApp
  let ri := M.rightUnitorInvApp
  have h := M.monoidal.unitPrism₃ a b d
  have hm : ∀ (x y : M.carrier), (SymmetricMonoidalBicategoryData.middleUnit x y).hom =
      T (ri x) (𝟙 y) ◁ (M.monoidal.twoUnitors.middleApp x y).hom ≫
        (tensorator M.monoidal.tensor (ri x) (r x) (𝟙 y) (𝟙 y) ≪≫
          M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso x) (λ_ (𝟙 y)) ≪≫
          M.monoidal.tensorIdIso x y).hom := fun _ _ => rfl
  have key₂ := assocNatSecond_cancel M a (M.monoidal.tensorUnit.rightUnitor.counitAppIso b)
    (f := ri b) (g := r b) d
  have key₃ := (tensorRight_paste M (M.monoidal.twoUnitors.rightApp a b).inv
      (M.rightUnitorIso₂ a b).inv
      (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (ri b) (r b) ≪≫
        M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.tensorUnit.rightUnitor.counitAppIso b) ≪≫
        M.monoidal.tensorIdIso a b).hom d).trans
    (congrArg (fun z => (tensorator M.monoidal.tensor (ri (o a b)) (r (o a b)) (𝟙 d) (𝟙 d)).hom ≫
      M.monoidal.tensor.map₂ (z ×ₘ (λ_ (𝟙 d)).hom) ≫ (M.monoidal.tensorIdIso (o a b) d).hom)
      (rightUnitorIso₂_cancel M a b))
  have hc := comp₃TensorLeft_cancel M (x₁ := T (ri b) (𝟙 d)) (x₂ := A b I d)
    (x₃ := T (𝟙 b) (l d)) (M.monoidal.twoUnitors.middleApp b d).hom
    (tensorator M.monoidal.tensor (ri b) (r b) (𝟙 d) (𝟙 d) ≪≫
      M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso b) (λ_ (𝟙 d)) ≪≫
      M.monoidal.tensorIdIso b d).hom a
  unfold SymmetricMonoidalBicategoryData.SM2ii
  simp only [hm]
  show 𝟙 (T (ri (o a b)) (𝟙 d) ≫ A (o a b) I d ≫ A a b (o I d) ≫ T (𝟙 a) (T (𝟙 b) (l d))) ⊗≫
      T (ri (o a b)) (𝟙 d) ◁ A (o a b) I d ◁
        (whiskerRightIso (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso a b).symm
            (Iso.refl (l d))) _ ≪≫ M.monoidal.assocNat (𝟙 a) (𝟙 b) (l d)).inv ⊗≫
      (T (ri (o a b)) (𝟙 d) ◁ (M.monoidal.twoUnitors.middleApp (o a b) d).hom ≫
        (show T (ri (o a b)) (𝟙 d) ≫ T (r (o a b)) (𝟙 d) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (ri (o a b)) (r (o a b)) (𝟙 d) (𝟙 d) ≪≫
            M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso (o a b))
              (λ_ _) ≪≫
            M.monoidal.tensorIdIso (o a b) d).hom) ▷ A a b d ⊗≫ 𝟙 (A a b d) =
    𝟙 _ ⊗≫ T (ri (o a b)) (𝟙 d) ◁ (M.monoidal.pentagonator.app a b I d).inv ▷
        T (𝟙 a) (T (𝟙 b) (l d)) ⊗≫
      ((SymmetricMonoidalBicategoryData.compTensorRight (ri (o a b)) (A a b I) d).hom ≫
          M.monoidal.tensor.map₂ ((M.rightUnitorIso₂ a b).inv ×ₘ 𝟙 (𝟙 d)) :
        T (ri (o a b)) (𝟙 d) ≫ T (A a b I) (𝟙 d) ⟶ T (T (𝟙 a) (ri b)) (𝟙 d)) ▷
        (A a (o b I) d ≫ T (𝟙 a) (A b I d) ≫ T (𝟙 a) (T (𝟙 b) (l d))) ⊗≫
      (M.monoidal.assocNat (𝟙 a) (ri b) (𝟙 d)).hom ▷
        (T (𝟙 a) (A b I d) ≫ T (𝟙 a) (T (𝟙 b) (l d))) ⊗≫
      A a b d ◁
        ((SymmetricMonoidalBicategoryData.comp₃TensorLeft a (T (ri b) (𝟙 d)) (A b I d)
            (T (𝟙 b) (l d))).hom ≫
          M.monoidal.tensor.map₂ (𝟙 (𝟙 a) ×ₘ (T (ri b) (𝟙 d) ◁
              (M.monoidal.twoUnitors.middleApp b d).hom ≫
              (tensorator M.monoidal.tensor (ri b) (r b) (𝟙 d) (𝟙 d) ≪≫
                M.monoidal.tensorHomIso (M.monoidal.tensorUnit.rightUnitor.counitAppIso b)
                  (λ_ (𝟙 d)) ≪≫ M.monoidal.tensorIdIso b d).hom)) ≫
          (M.monoidal.tensorIdIso a (o b d)).hom :
        T (𝟙 a) (T (ri b) (𝟙 d)) ≫ T (𝟙 a) (A b I d) ≫ T (𝟙 a) (T (𝟙 b) (l d)) ⟶
          𝟙 (o a (o b d))) ⊗≫ 𝟙 (A a b d)
  erw [hc]
  simp only [o, T, A, I, l, r, ri] at key₂ key₃ h ⊢
  have main := prism_cancel_inv
    (whiskerRightIso (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso a b).symm
        (Iso.refl (M.monoidal.tensorUnit.lApp d))) _ ≪≫
      M.monoidal.assocNat (𝟙 a) (𝟙 b) (M.monoidal.tensorUnit.lApp d))
    (M.monoidal.twoUnitors.middleApp (M.monoidal.tensorObj a b) d)
    (M.monoidal.pentagonator.app a b M.monoidal.tensorUnit.unit d)
    (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a)
        (M.monoidal.assocApp b M.monoidal.tensorUnit.unit d)
        (M.monoidal.tensorHom (𝟙 b) (M.monoidal.tensorUnit.lApp d)) ≪≫
      M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.twoUnitors.middleApp b d) :
      M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b M.monoidal.tensorUnit.unit d) ≫
        M.monoidal.tensorHom (𝟙 a)
          (M.monoidal.tensorHom (𝟙 b) (M.monoidal.tensorUnit.lApp d)) ≅
      M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp b) (𝟙 d)))
    (M.monoidal.assocNat (𝟙 a) (M.monoidal.tensorUnit.rApp b) (𝟙 d))
    (tensorator M.monoidal.tensor (M.monoidal.assocApp a b M.monoidal.tensorUnit.unit)
        (M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.rApp b)) (𝟙 d) (𝟙 d) ≪≫
      M.monoidal.tensorHomIso (M.monoidal.twoUnitors.rightApp a b) (λ_ (𝟙 d)) :
      M.monoidal.tensorHom (M.monoidal.assocApp a b M.monoidal.tensorUnit.unit) (𝟙 d) ≫
        M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.rApp b)) (𝟙 d) ≅
      M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp (M.monoidal.tensorObj a b)) (𝟙 d))
    _ _ _ _ _ (by
      refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_)
      · simp only [Iso.trans_inv]
        bicategory
      · simp only [Iso.trans_hom, whiskerRightIso_hom]
        bicategory) key₂ key₃
  exact main

end Canon.Bridge
