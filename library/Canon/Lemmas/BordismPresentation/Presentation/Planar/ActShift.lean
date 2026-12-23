/-
A 1-cell passing a multiplication of the two inputs next to it.
-/
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.SerreNatId
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LeftNatural
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker
import Canon.Lemmas.BordismPresentation.Presentation.Planar.RightLinear
import Canon.Lemmas.BordismPresentation.Presentation.Push.TensorNaturality

/-!
# Passing a multiplication of the two other inputs

For `g : P ⊗ Q ⟶ R` a 1-cell `f : X ⟶ Y` next to `P` and `Q` passes `a ≫ (1 ⊗ g)` by the
naturality of the associator and an interchange.  These cells form a transformation of the
pseudofunctors `X ↦ (X ⊗ P) ⊗ Q` and `X ↦ X ⊗ R`: they commute with 2-cells, paste at
composites and are unitors at identities.

## Main definitions

* `Planar.assocShift`: the naturality of the associator, read on the product `P ⊗ Q`.
* `Planar.actShift`: passing `a ≫ (1 ⊗ g)`.

## Main results

* `Planar.actShift_natural`, `actShift_id`, `actShift_comp`, `actShift_counit`.
* `Planar.tensorInterchange_comp_left`: the interchange at a composite.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

section Shift

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X Y Z P Q R : B}

/-- The square of the interchange in the product. -/
abbrev interchangePair (f : X ⟶ Y) (g : P ⟶ Q) :
    (f ×ₘ 𝟙 P) ≫ (𝟙 Y ×ₘ g) ⟶ (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 Q) :=
  ((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ g).hom ≫ (ρ_ g).inv)

/-- The interchange is the tensor product of its square in the product. -/
theorem map₂_interchangePair (f : X ⟶ Y) (g : P ⟶ Q) :
    mapSquare S.tensor (interchangePair f g) = (S.tensorInterchange f g).hom := by
  simp [mapSquare, TensorAssociator.tensorInterchange, tensorator,
    TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp_assoc]

/-- The interchange of an identity. -/
theorem tensorInterchange_id_left (g : P ⟶ Q) :
    (S.tensorInterchange (𝟙 X) g).hom =
      (S.tensorIdIso X P).hom ▷ S.tensorHom (𝟙 X) g ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        S.tensorHom (𝟙 X) g ◁ (S.tensorIdIso X Q).inv := by
  have h : interchangePair (𝟙 X) g = (λ_ (𝟙 X ×ₘ g)).hom ≫ (ρ_ (𝟙 X ×ₘ g)).inv := by
    apply Prod.ext <;> simp [unitors_equal, unitors_inv_equal]
  rw [← map₂_interchangePair, h]
  simp only [mapSquare, PrelaxFunctor.map₂_comp, S.tensor.map₂_iso_inv, Category.assoc]
  simp [TensorAssociator.tensorIdIso]

/-- The interchange of a composite is pasted from those of its factors. -/
theorem tensorInterchange_comp_left (f : X ⟶ Y) (f' : Y ⟶ Z) (g : P ⟶ Q) :
    (S.tensorInterchange (f ≫ f') g).hom =
      (S.tensorCompRight f f' P).hom ▷ S.tensorHom (𝟙 Z) g ≫ (α_ _ _ _).hom ≫
        S.tensorHom f (𝟙 P) ◁ (S.tensorInterchange f' g).hom ≫ (α_ _ _ _).inv ≫
        (S.tensorInterchange f g).hom ▷ S.tensorHom f' (𝟙 Q) ≫ (α_ _ _ _).hom ≫
        S.tensorHom (𝟙 X) g ◁ (S.tensorCompRight f f' Q).inv := by
  have h : interchangePair (f ≫ f') g =
      (show ((f ≫ f') ×ₘ 𝟙 P) ⟶ (f ×ₘ 𝟙 P) ≫ (f' ×ₘ 𝟙 P) from
          𝟙 (f ≫ f') ×ₘ (λ_ (𝟙 P)).inv) ▷ (𝟙 Z ×ₘ g) ≫ (α_ _ _ _).hom ≫
        (f ×ₘ 𝟙 P) ◁ interchangePair f' g ≫ (α_ _ _ _).inv ≫
        interchangePair f g ▷ (f' ×ₘ 𝟙 Q) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ×ₘ g) ◁ (show (f ×ₘ 𝟙 Q) ≫ (f' ×ₘ 𝟙 Q) ⟶ ((f ≫ f') ×ₘ 𝟙 Q) from
          𝟙 (f ≫ f') ×ₘ (λ_ (𝟙 Q)).hom) := by
    apply Prod.ext <;> simp [interchangePair]
  rw [← map₂_interchangePair, ← map₂_interchangePair, ← map₂_interchangePair, h]
  simp only [mapSquare, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, S.tensor.map₂_iso_inv, Category.assoc]
  simp [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, tensorator]

/-- The naturality of the associator, read on the product of the last two objects. -/
def assocShift (f : X ⟶ Y) (P Q : B) :
    S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ≫ S.assocApp Y P Q ≅
      S.assocApp X P Q ≫ S.tensorHom f (𝟙 (S.tensorObj P Q)) :=
  S.assocNat f (𝟙 P) (𝟙 Q) ≪≫
    whiskerLeftIso _ (S.tensorHomIso (Iso.refl f) (S.tensorIdIso P Q))

/-- Tensoring twice on the right respects composition. -/
def tensorCompRightTwice (f : X ⟶ Y) (f' : Y ⟶ Z) (P Q : B) :
    S.tensorHom (S.tensorHom (f ≫ f') (𝟙 P)) (𝟙 Q) ≅
      S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ≫ S.tensorHom (S.tensorHom f' (𝟙 P)) (𝟙 Q) :=
  S.tensorHomIso (S.tensorCompRight f f' P) (Iso.refl _) ≪≫ S.tensorCompRight _ _ Q

/-- The naturality of the associator, read on the product, commutes with 2-cells. -/
theorem assocShift_natural {f f' : X ⟶ Y} (η : f ⟶ f') :
    tensorMap₂ S.tensor (tensorMap₂ S.tensor η (𝟙 (𝟙 P))) (𝟙 (𝟙 Q)) ▷ S.assocApp Y P Q ≫
        (assocShift S f' P Q).hom =
      (assocShift S f P Q).hom ≫
        S.assocApp X P Q ◁ tensorMap₂ S.tensor η (𝟙 (𝟙 (S.tensorObj P Q))) := by
  simp only [assocShift, Iso.trans_hom, whiskerLeftIso_hom, TensorAssociator.tensorHomIso,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [Push.assocNat_natural_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
  congr 2
  change tensorMap₂ S.tensor η (tensorMap₂ S.tensor (𝟙 (𝟙 P)) (𝟙 (𝟙 Q))) ≫
      tensorMap₂ S.tensor (𝟙 f') _ = tensorMap₂ S.tensor (𝟙 f) _ ≫ _
  rw [← tensorMap₂_comp, ← tensorMap₂_comp, tensorMap₂_id]
  simp

/-- The naturality of the associator at an identity, read on the product. -/
theorem assocShift_id (M : MonoidalBicategory B) (X P Q : B) :
    (assocShift M.toTensorAssociator (𝟙 X) P Q).hom =
      (M.tensorHomIso (M.tensorIdIso X P) (Iso.refl _) ≪≫
          M.tensorIdIso (M.tensorObj X P) Q).hom ▷ M.assocApp X P Q ≫
        (λ_ _).hom ≫ (ρ_ _).inv ≫
          M.assocApp X P Q ◁ (M.tensorIdIso X (M.tensorObj P Q)).inv := by
  have e := MonoidalBicategory.assocNat_id (M := M) X P Q
  let E := M.tensorHomIso (M.tensorIdIso X P) (Iso.refl (𝟙 Q)) ≪≫
    M.tensorIdIso (M.tensorObj X P) Q
  rw [← cancel_epi (whiskerRightIso E (M.assocApp X P Q)).inv, whiskerRightIso_inv,
    inv_hom_whiskerRight_assoc]
  have hE : E.inv = (M.tensorIdIso (M.tensorObj X P) Q).inv ≫
      M.tensor.map₂ ((M.tensorIdIso X P).inv ×ₘ 𝟙 (𝟙 Q)) := rfl
  simp only [assocShift, Iso.trans_hom, whiskerLeftIso_hom]
  rw [hE, reassoc_of% e]
  simp [MonoidalBicategory.FullyDualPair.sqId, TensorAssociator.tensorHomIso,
    ← PrelaxFunctor.map₂_comp, ← whiskerLeft_comp]
  congr 1
  exact (whisker_eq _ (M.tensor.map₂_id _)).trans (Category.comp_id _)

/-- The naturality of the associator at a composite, read on the product, is pasted from
those of the factors. -/
theorem assocShift_comp (f : X ⟶ Y) (f' : Y ⟶ Z) (P Q : B) :
    (assocShift S (f ≫ f') P Q).hom =
      (tensorCompRightTwice S f f' P Q).hom ▷ S.assocApp Z P Q ≫ (α_ _ _ _).hom ≫
        _ ◁ (assocShift S f' P Q).hom ≫ (α_ _ _ _).inv ≫
        (assocShift S f P Q).hom ▷ S.tensorHom f' (𝟙 _) ≫ (α_ _ _ _).hom ≫
        S.assocApp X P Q ◁ (S.tensorCompRight f f' (S.tensorObj P Q)).inv := by
  let ι := S.tensorIdIso P Q
  have hn := Push.assocNat_natural (S := S) (𝟙 (f ≫ f')) (λ_ (𝟙 P)).inv (λ_ (𝟙 Q)).inv
  have hι : (tensorator S.tensor (𝟙 P) (𝟙 P) (𝟙 Q) (𝟙 Q)).hom ≫
      tensorMap₂ S.tensor (λ_ (𝟙 P)).hom (λ_ (𝟙 Q)).hom ≫ ι.hom =
      (ι.hom ▷ S.tensorHom (𝟙 P) (𝟙 Q) ≫ 𝟙 _ ◁ ι.hom) ≫ (λ_ (𝟙 (S.tensorObj P Q))).hom := by
    change _ ≫ S.tensor.map₂ (λ_ (𝟙 P ×ₘ 𝟙 Q)).hom ≫ _ = _
    simp [tensorator, ι, TensorAssociator.tensorIdIso]
  have htail : (tensorator S.tensor f f' (S.tensorHom (𝟙 P) (𝟙 Q))
        (S.tensorHom (𝟙 P) (𝟙 Q))).hom ≫
      tensorMap₂ S.tensor (𝟙 (f ≫ f')) ((tensorator S.tensor (𝟙 P) (𝟙 P) (𝟙 Q) (𝟙 Q)).hom ≫
        tensorMap₂ S.tensor (λ_ (𝟙 P)).hom (λ_ (𝟙 Q)).hom ≫ ι.hom) =
      tensorMap₂ S.tensor (𝟙 f) ι.hom ▷ S.tensorHom f' (S.tensorHom (𝟙 P) (𝟙 Q)) ≫
        S.tensorHom f (𝟙 (S.tensorObj P Q)) ◁ tensorMap₂ S.tensor (𝟙 f') ι.hom ≫
          (S.tensorCompRight f f' (S.tensorObj P Q)).inv := by
    rw [hι]
    have ht := tensorator_naturality S.tensor (𝟙 f) (𝟙 f') ι.hom ι.hom
    simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id] at ht
    rw [show 𝟙 (f ≫ f') = 𝟙 (f ≫ f') ≫ 𝟙 (f ≫ f') from (Category.comp_id _).symm,
      tensorMap₂_comp, reassoc_of% ht]
    simp [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, tensorMap₂]
  have hn' : (S.assocNat (f ≫ f') (𝟙 P) (𝟙 Q)).hom =
      tensorMap₂ S.tensor (tensorMap₂ S.tensor (𝟙 (f ≫ f')) (λ_ (𝟙 P)).inv) (λ_ (𝟙 Q)).inv ▷
          S.assocApp Z P Q ≫ (S.assocNat (f ≫ f') (𝟙 P ≫ 𝟙 P) (𝟙 Q ≫ 𝟙 Q)).hom ≫
        S.assocApp X P Q ◁ tensorMap₂ S.tensor (𝟙 (f ≫ f'))
          (tensorMap₂ S.tensor (λ_ (𝟙 P)).hom (λ_ (𝟙 Q)).hom) := by
    rw [reassoc_of% hn, ← whiskerLeft_comp, ← tensorMap₂_comp, ← tensorMap₂_comp]
    simp [tensorMap₂_id]
  have hF : (tensorCompRightTwice S f f' P Q).hom =
      tensorMap₂ S.tensor (tensorMap₂ S.tensor (𝟙 (f ≫ f')) (λ_ (𝟙 P)).inv) (λ_ (𝟙 Q)).inv ≫
        (tensorator S.tensor (S.tensorHom f (𝟙 P)) (S.tensorHom f' (𝟙 P)) (𝟙 Q) (𝟙 Q) ≪≫
          S.tensorHomIso (tensorator S.tensor f f' (𝟙 P) (𝟙 P)) (Iso.refl _)).inv := by
    simp [tensorCompRightTwice, TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso,
      tensorMap₂, ← PrelaxFunctor.map₂_comp_assoc, prod_comp]
  rw [hF, assocShift, Iso.trans_hom, hn', SymBicatGeneral.assocNat_comp]
  simp only [assocShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  trans 𝟙 _ ⊗≫ S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ◁ (S.assocNat f' (𝟙 P) (𝟙 Q)).hom ⊗≫
      (S.assocNat f (𝟙 P) (𝟙 Q)).hom ▷ S.tensorHom f' (S.tensorHom (𝟙 P) (𝟙 Q)) ⊗≫
        S.assocApp X P Q ◁ ((tensorator S.tensor f f' (S.tensorHom (𝟙 P) (𝟙 Q))
            (S.tensorHom (𝟙 P) (𝟙 Q))).hom ≫
          tensorMap₂ S.tensor (𝟙 (f ≫ f')) ((tensorator S.tensor (𝟙 P) (𝟙 P) (𝟙 Q) (𝟙 Q)).hom ≫
            tensorMap₂ S.tensor (λ_ (𝟙 P)).hom (λ_ (𝟙 Q)).hom ≫ ι.hom))
  · simp [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, tensorMap₂, ι,
      bicategoricalComp]
  rw [htail]
  trans 𝟙 _ ⊗≫ S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ◁ (S.assocNat f' (𝟙 P) (𝟙 Q)).hom ⊗≫
      ((S.assocNat f (𝟙 P) (𝟙 Q)).hom ▷ S.tensorHom f' (S.tensorHom (𝟙 P) (𝟙 Q)) ≫
        (S.assocApp X P Q ≫ S.tensorHom f (S.tensorHom (𝟙 P) (𝟙 Q))) ◁
          tensorMap₂ S.tensor (𝟙 f') ι.hom) ⊗≫
        S.assocApp X P Q ◁ tensorMap₂ S.tensor (𝟙 f) ι.hom ▷ S.tensorHom f' (𝟙 _) ⊗≫
          S.assocApp X P Q ◁ (S.tensorCompRight f f' (S.tensorObj P Q)).inv
  · calc _ = 𝟙 _ ⊗≫ S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ◁ (S.assocNat f' (𝟙 P) (𝟙 Q)).hom ⊗≫
          (S.assocNat f (𝟙 P) (𝟙 Q)).hom ▷ S.tensorHom f' (S.tensorHom (𝟙 P) (𝟙 Q)) ⊗≫
          S.assocApp X P Q ◁ (tensorMap₂ S.tensor (𝟙 f) ι.hom ▷
              S.tensorHom f' (S.tensorHom (𝟙 P) (𝟙 Q)) ≫
            S.tensorHom f (𝟙 _) ◁ tensorMap₂ S.tensor (𝟙 f') ι.hom) ⊗≫
          S.assocApp X P Q ◁ (S.tensorCompRight f f' (S.tensorObj P Q)).inv := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [← whisker_exchange]
  simp only [tensorMap₂, ι]
  bicategory

/-- A 1-cell next to the pair of inputs of `g` passes `a ≫ (1 ⊗ g)`. -/
def actShift (f : X ⟶ Y) (g : S.tensorObj P Q ⟶ R) :
    S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ≫ S.assocApp Y P Q ≫ S.tensorHom (𝟙 Y) g ≅
      (S.assocApp X P Q ≫ S.tensorHom (𝟙 X) g) ≫ S.tensorHom f (𝟙 R) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (assocShift S f P Q) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (S.tensorInterchange f g) ≪≫ (α_ _ _ _).symm

/-- Passing `a ≫ (1 ⊗ g)` commutes with 2-cells. -/
theorem actShift_natural {f f' : X ⟶ Y} (η : f ⟶ f') (g : S.tensorObj P Q ⟶ R) :
    tensorMap₂ S.tensor (tensorMap₂ S.tensor η (𝟙 (𝟙 P))) (𝟙 (𝟙 Q)) ▷
          (S.assocApp Y P Q ≫ S.tensorHom (𝟙 Y) g) ≫ (actShift S f' g).hom =
      (actShift S f g).hom ≫
        (S.assocApp X P Q ≫ S.tensorHom (𝟙 X) g) ◁ tensorMap₂ S.tensor η (𝟙 (𝟙 R)) := by
  have ha := assocShift_natural S (P := P) (Q := Q) η
  have hi := Push.tensorInterchange_natural (S := S) η (𝟙 g)
  simp only [tensorMap₂_id, whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at hi
  simp only [actShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (tensorMap₂ S.tensor (tensorMap₂ S.tensor η (𝟙 (𝟙 P))) (𝟙 (𝟙 Q)) ▷
          S.assocApp Y P Q ≫ (assocShift S f' P Q).hom) ▷ S.tensorHom (𝟙 Y) g ⊗≫
        S.assocApp X P Q ◁ (S.tensorInterchange f' g).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assocShift S f P Q).hom ▷ S.tensorHom (𝟙 Y) g ⊗≫
        S.assocApp X P Q ◁ (tensorMap₂ S.tensor η (𝟙 (𝟙 (S.tensorObj P Q))) ▷
          S.tensorHom (𝟙 Y) g ≫ (S.tensorInterchange f' g).hom) ⊗≫ 𝟙 _ := by
        rw [ha]; bicategory
    _ = _ := by rw [hi]; bicategory

/-- Passing `a ≫ (1 ⊗ g)` with an identity. -/
theorem actShift_id (M : MonoidalBicategory B) (X : B) (g : M.tensorObj P Q ⟶ R) :
    (actShift M.toTensorAssociator (𝟙 X) g).hom =
      (M.tensorHomIso (M.tensorIdIso X P) (Iso.refl _) ≪≫
          M.tensorIdIso (M.tensorObj X P) Q).hom ▷
          (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ◁ (M.tensorIdIso X R).inv := by
  simp only [actShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    assocShift_id M, tensorInterchange_id_left]
  generalize (M.tensorHomIso (M.tensorIdIso X P) (Iso.refl _)).hom ≫
    (M.tensorIdIso (M.tensorObj X P) Q).hom = E
  calc _ = 𝟙 _ ⊗≫ E ▷ (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ⊗≫
        M.assocApp X P Q ◁ ((M.tensorIdIso X (M.tensorObj P Q)).inv ≫
          (M.tensorIdIso X (M.tensorObj P Q)).hom) ▷ M.tensorHom (𝟙 X) g ⊗≫
        (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ◁ (M.tensorIdIso X R).inv := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Passing `a ≫ (1 ⊗ g)` with a composite is passing it with each factor. -/
theorem actShift_comp (f : X ⟶ Y) (f' : Y ⟶ Z) (g : S.tensorObj P Q ⟶ R) :
    (actShift S (f ≫ f') g).hom =
      (tensorCompRightTwice S f f' P Q).hom ▷ (S.assocApp Z P Q ≫ S.tensorHom (𝟙 Z) g) ≫
        (α_ _ _ _).hom ≫ _ ◁ (actShift S f' g).hom ≫ (α_ _ _ _).inv ≫
        (actShift S f g).hom ▷ S.tensorHom f' (𝟙 R) ≫ (α_ _ _ _).hom ≫
        (S.assocApp X P Q ≫ S.tensorHom (𝟙 X) g) ◁ (S.tensorCompRight f f' R).inv := by
  simp only [actShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    assocShift_comp, tensorInterchange_comp_left]
  generalize (tensorCompRightTwice S f f' P Q).hom = E
  generalize (S.tensorCompRight f f' R).inv = E'
  calc _ = 𝟙 _ ⊗≫ E ▷ (S.assocApp Z P Q ≫ S.tensorHom (𝟙 Z) g) ⊗≫
        S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ◁
          (assocShift S f' P Q).hom ▷ S.tensorHom (𝟙 Z) g ⊗≫
        (assocShift S f P Q).hom ▷ (S.tensorHom f' (𝟙 _) ≫ S.tensorHom (𝟙 Z) g) ⊗≫
        S.assocApp X P Q ◁ ((S.tensorCompRight f f' (S.tensorObj P Q)).inv ≫
          (S.tensorCompRight f f' (S.tensorObj P Q)).hom) ▷ S.tensorHom (𝟙 Z) g ⊗≫
        (S.assocApp X P Q ≫ S.tensorHom f (𝟙 _)) ◁ (S.tensorInterchange f' g).hom ⊗≫
        S.assocApp X P Q ◁ (S.tensorInterchange f g).hom ▷ S.tensorHom f' (𝟙 R) ⊗≫
        (S.assocApp X P Q ≫ S.tensorHom (𝟙 X) g) ◁ E' := by bicategory
    _ = 𝟙 _ ⊗≫ E ▷ (S.assocApp Z P Q ≫ S.tensorHom (𝟙 Z) g) ⊗≫
        S.tensorHom (S.tensorHom f (𝟙 P)) (𝟙 Q) ◁
          (assocShift S f' P Q).hom ▷ S.tensorHom (𝟙 Z) g ⊗≫
        ((assocShift S f P Q).hom ▷ (S.tensorHom f' (𝟙 _) ≫ S.tensorHom (𝟙 Z) g) ≫
          (S.assocApp X P Q ≫ S.tensorHom f (𝟙 _)) ◁ (S.tensorInterchange f' g).hom) ⊗≫
        S.assocApp X P Q ◁ (S.tensorInterchange f g).hom ▷ S.tensorHom f' (𝟙 R) ⊗≫
        (S.assocApp X P Q ≫ S.tensorHom (𝟙 X) g) ◁ E' := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Shift

section Counit

variable {B : Type u} [Bicategory.{w, v} B] {X Y P Q R : B}

/-- A counit tensored twice on the right. -/
theorem rightTensorCounit_twice (S : TensorAssociator B) {f : X ⟶ Y} {f' : Y ⟶ X}
    (x : f ≫ f' ⟶ 𝟙 X) (P Q : B) :
    S.rightTensorCounit (S.rightTensorCounit x P) Q =
      (tensorCompRightTwice S f f' P Q).inv ≫
        tensorMap₂ S.tensor (tensorMap₂ S.tensor x (𝟙 (𝟙 P))) (𝟙 (𝟙 Q)) ≫
          (S.tensorHomIso (S.tensorIdIso X P) (Iso.refl _) ≪≫
            S.tensorIdIso (S.tensorObj X P) Q).hom := by
  simp only [TensorAssociator.rightTensorCounit, tensorMap₂_comp_id, tensorCompRightTwice]
  simp [TensorAssociator.tensorHomIso, tensorMap₂]

/-- Passing `a ≫ (1 ⊗ g)` is compatible with counits. -/
theorem actShift_counit (M : MonoidalBicategory B) {f : X ⟶ Y} {f' : Y ⟶ X}
    (x : f ≫ f' ⟶ 𝟙 X) (g : M.tensorObj P Q ⟶ R) :
    (α_ _ _ _).hom ≫ M.tensorHom (M.tensorHom f (𝟙 P)) (𝟙 Q) ◁
          (actShift M.toTensorAssociator f' g).hom ≫ (α_ _ _ _).inv ≫
        (actShift M.toTensorAssociator f g).hom ▷ M.tensorHom f' (𝟙 R) ≫ (α_ _ _ _).hom ≫
        (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ◁ M.rightTensorCounit x R ≫ (ρ_ _).hom =
      M.rightTensorCounit (M.rightTensorCounit x P) Q ▷
        (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ≫ (λ_ _).hom := by
  have hn := actShift_natural M.toTensorAssociator x g
  rw [actShift_comp, actShift_id M] at hn
  have h := congrArg (fun t => (tensorCompRightTwice M.toTensorAssociator f f' P Q).inv ▷
    (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ≫ t ≫
      (M.assocApp X P Q ≫ M.tensorHom (𝟙 X) g) ◁ (M.tensorIdIso X R).hom ≫ (ρ_ _).hom) hn
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id,
    inv_hom_whiskerRight_assoc] at h
  rw [rightTensorCounit_twice]
  simp only [TensorAssociator.rightTensorCounit, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  exact h.symm

end Counit

end BordismPresentation.Planar
