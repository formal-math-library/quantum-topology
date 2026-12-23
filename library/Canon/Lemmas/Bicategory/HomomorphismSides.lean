/-
The sides of the cells of a monoidal homomorphism as strong transformations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.CategoryTheory.Bicategory.TransformationReassociate

/-!
# The sides of the cells of a monoidal homomorphism

For a comparison `χ` of tensor products and a 1-cell `ι` between units, the two sides of each of
the cells `ω`, `γ`, `δ` are strong transformations, with the pasted squares of the modification
laws `AssocCellNatural`, `LeftUnitCellNatural` and `RightUnitCellNatural`.

## Main definitions

* `CategoryTheory.Bicategory.TensorComparison.leftUnitSide`,
  `CategoryTheory.Bicategory.TensorComparison.rightUnitSide`.
* `CategoryTheory.Bicategory.TensorComparison.assocSideLeft`,
  `CategoryTheory.Bicategory.TensorComparison.assocSideRight`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}

open Pseudofunctor StrongTrans

variable {U : TensorUnit S} {U' : TensorUnit S'} (F : M ⥤ᵖ M')
  (ι : U'.unit ⟶ F.obj U.unit)

private theorem unitSquare_naturality :
    𝟙 (𝟙 U'.unit) ▷ ι ≫ (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom =
      (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ ι ◁ F.map₂ (𝟙 (𝟙 U.unit)) := by
  simp

private theorem unitSquare_mapId :
    (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ ι ◁ (F.map₂ (𝟙 (𝟙 U.unit)) ≫ (F.mapId U.unit).hom) =
      (𝟙 (𝟙 U'.unit) ≫ 𝟙 (𝟙 U'.unit)) ▷ ι ≫ (λ_ ι).hom ≫ (ρ_ ι).inv := by
  simp

private theorem unitSquare_mapComp :
    (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ ι ◁ (F.map₂ (ρ_ (𝟙 U.unit)).inv ≫ (F.mapComp (𝟙 U.unit) (𝟙 U.unit)).hom) =
      (𝟙 (𝟙 U'.unit) ≫ (ρ_ (𝟙 U'.unit)).inv) ▷ ι ≫ (α_ _ _ _).hom ≫
        𝟙 U'.unit ◁ (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ (α_ _ _ _).inv ≫
          (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ▷ F.map (𝟙 U.unit) ≫ (α_ _ _ _).hom := by
  have h : F.map₂ (ρ_ (𝟙 U.unit)).inv ≫ (F.mapComp (𝟙 U.unit) (𝟙 U.unit)).hom =
      (λ_ (F.map (𝟙 U.unit))).inv ≫ (F.mapId U.unit).inv ▷ F.map (𝟙 U.unit) := by
    rw [← unitors_inv_equal, ← cancel_epi (F.map₂ (λ_ (𝟙 U.unit)).hom),
      ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_left_unitor]
    simp
  rw [h]
  simp
  bicategory

private theorem unitSquare_mapComp' :
    (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ ι ◁ (F.map₂ (λ_ (𝟙 U.unit)).inv ≫ (F.mapComp (𝟙 U.unit) (𝟙 U.unit)).hom) =
      (𝟙 (𝟙 U'.unit) ≫ (λ_ (𝟙 U'.unit)).inv) ▷ ι ≫ (α_ _ _ _).hom ≫
        𝟙 U'.unit ◁ (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ≫ (α_ _ _ _).inv ≫
          (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm).hom ▷ F.map (𝟙 U.unit) ≫ (α_ _ _ _).hom := by
  rw [unitors_inv_equal, unitors_inv_equal]
  exact unitSquare_mapComp F ι

private theorem idNat_map₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ 𝟙 (F.obj b) ≫ (idNat (F.map g)).hom =
      (idNat (F.map f)).hom ≫ 𝟙 (F.obj a) ◁ F.map₂ η := by
  simp [idNat]

private theorem idNat_mapId (A : M) :
    (idNat (F.map (𝟙 A))).hom ≫ 𝟙 (F.obj A) ◁ (F.map₂ (𝟙 (𝟙 A)) ≫ (F.mapId A).hom) =
      ((F.mapId A).hom ≫ 𝟙 _) ▷ 𝟙 (F.obj A) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  simp [idNat]

private theorem idNat_mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    (idNat (F.map (f ≫ g))).hom ≫ 𝟙 (F.obj a) ◁ (F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom) =
      ((F.mapComp f g).hom ≫ 𝟙 _) ▷ 𝟙 (F.obj c) ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (idNat (F.map g)).hom ≫ (α_ _ _ _).inv ≫
          (idNat (F.map f)).hom ▷ F.map g ≫ (α_ _ _ _).hom := by
  simp [idNat]

/-- The unit comparison beside identities, on the left. -/
def unitPairLeft :
    F.comp (Bicategory.Prod.sectR U'.unit M').toPseudofunctor ⟶
      (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp (F.prod F) where
  app A := (ι ×ₘ 𝟙 (F.obj A) : (U'.unit, F.obj A) ⟶ (F.obj U.unit, F.obj A))
  naturality f := Iso.prod (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
    (idNat (F.map f))
  naturality_naturality η := Prod.ext (unitSquare_naturality F ι) (idNat_map₂ F η)
  naturality_id A := Prod.ext (unitSquare_mapId F ι) (idNat_mapId F A)
  naturality_comp f g := Prod.ext (unitSquare_mapComp F ι) (idNat_mapComp F f g)

/-- The unit comparison beside identities, on the right. -/
def unitPairRight :
    F.comp (Bicategory.Prod.sectL M' U'.unit).toPseudofunctor ⟶
      (Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp (F.prod F) where
  app A := (𝟙 (F.obj A) ×ₘ ι : (F.obj A, U'.unit) ⟶ (F.obj A, F.obj U.unit))
  naturality f := Iso.prod (idNat (F.map f))
    (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
  naturality_naturality η := Prod.ext (idNat_map₂ F η) (unitSquare_naturality F ι)
  naturality_id A := Prod.ext (idNat_mapId F A) (unitSquare_mapId F ι)
  naturality_comp f g := Prod.ext (idNat_mapComp F f g) (unitSquare_mapComp' F ι)

variable {F} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- The transformation with components `ι ⊗ 1, χ, F l`. -/
def leftUnitSide :
    F.comp ((Bicategory.Prod.sectR U'.unit M').toPseudofunctor.comp S'.tensor) ⟶ F :=
  targetIdComp
    (assocSource (assocTarget (postWhisker (unitPairLeft F ι) S'.tensor)) ≫
      assocTarget' (preWhisker (Bicategory.Prod.sectR U.unit M).toPseudofunctor χ) ≫
        postWhisker U.leftUnitor.hom F)

/-- The transformation with components `1 ⊗ ι, χ, F r`. -/
def rightUnitSide :
    F.comp ((Bicategory.Prod.sectL M' U'.unit).toPseudofunctor.comp S'.tensor) ⟶ F :=
  targetIdComp
    (assocSource (assocTarget (postWhisker (unitPairRight F ι) S'.tensor)) ≫
      assocTarget' (preWhisker (Bicategory.Prod.sectL M U.unit).toPseudofunctor χ) ≫
        postWhisker U.rightUnitor.hom F)

theorem leftUnitSide_app (A : M) : (leftUnitSide ι χ).app A =
    S'.tensorHom ι (𝟙 (F.obj A)) ≫ χApp χ U.unit A ≫ F.map (U.lApp A) := rfl

theorem leftUnitSide_naturality {A A' : M} (f : A ⟶ A') :
    (leftUnitSide ι χ).naturality f =
      pasteNat (S'.tensorNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
          (idNat (F.map f)))
        (pasteNat (χNat χ (𝟙 U.unit) f) (F.mapSquare (U.lNat f))) := rfl

theorem rightUnitSide_app (A : M) : (rightUnitSide ι χ).app A =
    S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit ≫ F.map (U.rApp A) := rfl

theorem rightUnitSide_naturality {A A' : M} (f : A ⟶ A') :
    (rightUnitSide ι χ).naturality f =
      pasteNat (S'.tensorNat (idNat (F.map f))
          (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm))
        (pasteNat (χNat χ f (𝟙 U.unit)) (F.mapSquare (U.rNat f))) := rfl

/-- The comparison beside an identity, on the left. -/
def χPairLeft :
    ((F.prod F).prod F).comp (S'.tensor.prod (Pseudofunctor.id M')) ⟶
      (S.tensor.prod (Pseudofunctor.id M)).comp (F.prod F) where
  app X := (χ.app X.1 ×ₘ 𝟙 (F.obj X.2) :
    (S'.tensorObj (F.obj X.1.1) (F.obj X.1.2), F.obj X.2) ⟶
      (F.obj (S.tensorObj X.1.1 X.1.2), F.obj X.2))
  naturality f := Iso.prod (χ.naturality f.1) (idNat (F.map f.2))
  naturality_naturality η := Prod.ext (χ.naturality_naturality η.1) (idNat_map₂ F η.2)
  naturality_id X := Prod.ext (χ.naturality_id X.1) (idNat_mapId F X.2)
  naturality_comp f g := Prod.ext (χ.naturality_comp f.1 g.1) (idNat_mapComp F f.2 g.2)

/-- The comparison beside an identity, on the right. -/
def χPairRight :
    (((F.prod F).prod F).comp (Bicategory.Prod.reassoc M' M' M').toPseudofunctor).comp
        ((Pseudofunctor.id M').prod S'.tensor) ⟶
      (Bicategory.Prod.reassoc M M M).toPseudofunctor.comp
        (((Pseudofunctor.id M).prod S.tensor).comp (F.prod F)) where
  app X := (𝟙 (F.obj X.1.1) ×ₘ χ.app (X.1.2, X.2) :
    (F.obj X.1.1, S'.tensorObj (F.obj X.1.2) (F.obj X.2)) ⟶
      (F.obj X.1.1, F.obj (S.tensorObj X.1.2 X.2)))
  naturality f := Iso.prod (idNat (F.map f.1.1)) (χ.naturality (f.1.2 ×ₘ f.2))
  naturality_naturality {a b f g} η := by
    refine Prod.ext ?_ ?_
    · exact idNat_map₂ F η.1.1
    · exact χ.naturality_naturality (f := f.1.2 ×ₘ f.2) (g := g.1.2 ×ₘ g.2) (η.1.2 ×ₘ η.2)
  naturality_id X := by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ ((idNat_mapId F X.1.1).trans ?_)
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
    · refine Eq.trans ?_ ((χ.naturality_id (X.1.2, X.2)).trans ?_)
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
  naturality_comp f g := by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ ((idNat_mapComp F f.1.1 g.1.1).trans ?_)
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
    · refine Eq.trans ?_ ((χ.naturality_comp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).trans ?_)
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]
      · simp [Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.comp, PrelaxFunctor.comp,
          PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
          Prefunctor.id, Bicategory.Prod.reassoc, StrictPseudofunctor.mk',
          PrelaxFunctor.mapFunctor]

/-- The transformation with components `χ ⊗ 1, χ, F a`. -/
def assocSideLeft :
    ((F.prod F).prod F).comp (tensorLeftAssoc S'.tensor) ⟶
      (tensorRightAssoc S.tensor).comp F :=
  assocSource (assocTarget (postWhisker (χPairLeft χ) S'.tensor)) ≫
    assocTarget' (preWhisker (S.tensor.prod (Pseudofunctor.id M)) χ) ≫
      postWhisker S.associator.hom F

/-- The transformation with components `a′, 1 ⊗ χ, χ`. -/
def assocSideRight :
    ((F.prod F).prod F).comp (tensorLeftAssoc S'.tensor) ⟶
      (tensorRightAssoc S.tensor).comp F :=
  preWhisker ((F.prod F).prod F) S'.associator.hom ≫
    assocSource (assocSource (assocTarget (postWhisker (χPairRight χ) S'.tensor))) ≫
      assocTarget' (preWhisker (Bicategory.Prod.reassoc M M M).toPseudofunctor
        (assocSource' (assocTarget' (preWhisker ((Pseudofunctor.id M).prod S.tensor) χ))))

theorem assocSideLeft_app (A B C : M) : (assocSideLeft χ).app ((A, B), C) =
    S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) ≫
      F.map (S.assocApp A B C) := rfl

theorem assocSideLeft_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (assocSideLeft χ).naturality ((f ×ₘ g) ×ₘ h) =
      pasteNat (S'.tensorNat (χNat χ f g) (idNat (F.map h)))
        (pasteNat (χNat χ (S.tensorHom f g) h) (F.mapSquare (S.assocNat f g h))) := rfl

theorem assocSideRight_app (A B C : M) : (assocSideRight χ).app ((A, B), C) =
    S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫ S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫
      χ.app (A, S.tensorObj B C) := rfl

theorem assocSideRight_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (assocSideRight χ).naturality ((f ×ₘ g) ×ₘ h) =
      pasteNat (S'.assocNat (F.map f) (F.map g) (F.map h))
        (pasteNat (S'.tensorNat (idNat (F.map f)) (χNat χ g h))
          (χNat χ f (S.tensorHom g h))) := rfl

end CategoryTheory.Bicategory.TensorComparison

end
