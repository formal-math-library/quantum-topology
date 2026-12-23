/-
A colour passing itself twice.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ExchangeTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# A colour passes itself twice

The passage of a colour by itself made twice differs from the cancellation of the exchanges by the
monodromy of the algebra, the braiding twice and the syllepsis, applied between two merges.  So
two exchanges of letters of one colour in front of an open forest cancel up to this loop.

## Main definitions

* `Push.Forest.monodromy`, `Push.Forest.selfLoop`: the monodromy and the loop of two equal colours.

## Main results

* `Push.Forest.pantsBraid_twice`: the monodromy at the head.
* `Push.Forest.exchangeCell_self`: two exchanges of equal colours.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Braidings inserted around a cancelled pair of bracketings leave the braidings alone. -/
theorem whiskered_monodromy {B : Type u} [Bicategory.{w, v} B] {P Q R : B} (e : Q ≌ P)
    {b : Q ⟶ Q} {T : Q ⟶ R} (Z : b ≫ b ≅ 𝟙 Q) (x : T ≅ b ≫ T) :
    ((e.inv ◁ (x.hom ≫ b ◁ ((λ_ T).inv ≫ e.unit.hom ▷ T))) ⊗≫
        (e.inv ≫ b ≫ e.hom) ◁ (e.inv ◁ (x.hom ≫ b ◁ ((λ_ T).inv ≫ e.unit.hom ▷ T))) ⊗≫
        (cancelIso₃ e.counit Z e.unit.symm).hom ▷ (e.inv ≫ T) ≫ (λ_ _).hom) =
      e.inv ◁ (x.hom ≫ b ◁ x.hom ≫ (α_ b b T).inv ≫ Z.hom ▷ T ≫ (λ_ T).hom) := by
  have z : e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv =
      𝟙 (e.inv ≫ 𝟙 Q) ⊗≫ 𝟙 e.inv := by
    have h := isZigzag_equivalence_inv e
    simp only [IsZigzag, Iso.symm_hom] at h
    calc
      _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫ (e.counit.hom ▷ e.inv ≫ (λ_ _).hom) := by bicategory
      _ = 𝟙 _ ⊗≫ e.inv ◁ (e.unit.hom ≫ e.unit.inv) ⊗≫ 𝟙 _ := by rw [h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  dsimp [cancelIso₃, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ x.hom ⊗≫
          (e.inv ≫ b) ◁ (e.unit.hom ▷ T ≫
            (e.hom ≫ e.inv) ◁ (x.hom ⊗≫ b ◁ e.unit.hom ▷ T) ≫
            e.unit.inv ▷ (b ≫ (e.hom ≫ e.inv) ≫ T)) ⊗≫
          e.inv ◁ Z.hom ▷ (e.hom ≫ e.inv ≫ T) ⊗≫ e.counit.hom ▷ (e.inv ≫ T) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ x.hom ⊗≫
          (e.inv ≫ b) ◁ ((e.unit.hom ≫ e.unit.inv) ▷ T ⊗≫ (x.hom ⊗≫ b ◁ e.unit.hom ▷ T)) ⊗≫
          e.inv ◁ Z.hom ▷ (e.hom ≫ e.inv ≫ T) ⊗≫ e.counit.hom ▷ (e.inv ≫ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ x.hom ⊗≫ (e.inv ≫ b) ◁ x.hom ⊗≫
          e.inv ◁ ((b ≫ b) ◁ e.unit.hom ≫ Z.hom ▷ (e.hom ≫ e.inv)) ▷ T ⊗≫
          e.counit.hom ▷ (e.inv ≫ T) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ x.hom ⊗≫ (e.inv ≫ b) ◁ x.hom ⊗≫ e.inv ◁ Z.hom ▷ T ⊗≫
          (e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv) ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [z]; bicategory

/-- A pseudofunctor keeps a cell made twice and cancelled. -/
theorem map₂_twice {B : Type u} [Bicategory.{w, v} B] {C : Type u} [Bicategory.{w, v} C]
    (F : B ⥤ᵖ C) {P R : B} {b : P ⟶ P} {T : P ⟶ R} (s : b ≫ b ≅ 𝟙 P) (x : T ≅ b ≫ T) :
    (F.map₂Iso x ≪≫ F.mapComp b T).hom ≫ F.map b ◁ (F.map₂Iso x ≪≫ F.mapComp b T).hom ≫
        (α_ _ _ _).inv ≫ ((F.mapComp b b).symm ≪≫ F.map₂Iso s ≪≫ F.mapId P).hom ▷ F.map T ≫
          (λ_ _).hom =
      (F.map₂Iso (x ≪≫ whiskerLeftIso _ x ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso s _ ≪≫
        λ_ T)).hom := by
  have e : F.map₂ (α_ b b T).inv =
      (F.mapComp _ _).hom ≫ _ ◁ (F.mapComp _ _).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp _ _).inv ▷ _ ≫ (F.mapComp _ _).inv := by
    rw [← cancel_epi (F.map₂ (α_ b b T).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      F.map₂_associator]
    simp
  change (F.map₂ x.hom ≫ (F.mapComp b T).hom) ≫
      F.map b ◁ (F.map₂ x.hom ≫ (F.mapComp b T).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp b b).inv ≫ F.map₂ s.hom ≫ (F.mapId P).hom) ▷ F.map T ≫ (λ_ _).hom =
    F.map₂ (x.hom ≫ b ◁ x.hom ≫ (α_ b b T).inv ≫ s.hom ▷ T ≫ (λ_ T).hom)
  rw [F.map₂_comp, F.map₂_comp, F.map₂_comp, F.map₂_comp, e, F.map₂_whisker_left,
    F.map₂_whisker_right, F.map₂_left_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp,
    comp_whiskerRight]

/-- A passage made of two merges and a braiding, made twice. -/
theorem whiskered_passTwice {B : Type u} [Bicategory.{w, v} B] {A X Z : B} {σ : A ⟶ A} {P : A ⟶ X}
    {R : X ⟶ Z} {T : A ⟶ X} (J : σ ≫ σ ≅ 𝟙 A) (μ : T ≫ R ≅ P ≫ R) (pb : P ≅ σ ≫ P) (K : P ≅ P)
    (h : pb.hom ≫ σ ◁ pb.hom ≫ (α_ _ _ _).inv ≫ J.hom ▷ P ≫ (λ_ _).hom = K.hom) :
    let e := μ ≪≫ whiskerRightIso pb R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ μ.symm ≪≫ (α_ _ _ _).symm
    σ ◁ ((α_ σ T R).inv ≫ e.inv) ≫ (α_ σ T R).inv ≫ e.inv =
      (α_ σ σ (T ≫ R)).inv ≫ J.hom ▷ (T ≫ R) ≫ (λ_ (T ≫ R)).hom ≫ μ.hom ≫ K.inv ▷ R ≫
        μ.inv := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  have h' : σ ◁ pb.inv ≫ pb.inv =
      (α_ _ _ _).inv ≫ J.hom ▷ P ≫ (λ_ _).hom ≫ K.inv := by
    rw [← cancel_mono K.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (σ ≫ σ) ◁ μ.hom ⊗≫ σ ◁ pb.inv ▷ R ⊗≫ σ ◁ (μ.inv ≫ μ.hom) ⊗≫
          pb.inv ▷ R ⊗≫ μ.inv := by bicategory
    _ = 𝟙 _ ⊗≫ (σ ≫ σ) ◁ μ.hom ⊗≫ (σ ◁ pb.inv ≫ pb.inv) ▷ R ⊗≫ μ.inv := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((σ ≫ σ) ◁ μ.hom ≫ J.hom ▷ (P ≫ R)) ⊗≫
          K.inv ▷ R ⊗≫ μ.inv := by rw [h']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (β : m ≅ braiding a a ≫ m)

/-- The monodromy: the braiding twice, the two braidings of the object cancelled. -/
def monodromy : m ≅ m :=
  β ≪≫ whiskerLeftIso _ β ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (syllepsis a a).symm _ ≪≫ λ_ m

/-- **The pants absorbing two exchanges** make the monodromy. -/
theorem pantsBraid_twice (c : M) :
    (pantsBraid m β c).hom ≫ swapHead a a c ◁ (pantsBraid m β c).hom ≫ (α_ _ _ _).inv ≫
        (swapHeadInvolution a a c).hom ▷ pantsHead m c ≫ (λ_ _).hom =
      (whiskerLeftIso (associator a a c).inv (tensorIso (monodromy m β) (Iso.refl (𝟙 c)))).hom := by
  have h := whiskered_monodromy (associator a a c) (cancelTensorRight (syllepsis a a).symm c)
    (tensorIso β (Iso.refl (𝟙 c)) ≪≫ (compTensorRight (braiding a a) m c).symm)
  rw [← swapHeadInvolution_eq] at h
  have hm : (tensorIso β (Iso.refl (𝟙 c)) ≪≫ (compTensorRight (braiding a a) m c).symm).hom ≫
        tensorHom (braiding a a) (𝟙 c) ◁
          (tensorIso β (Iso.refl (𝟙 c)) ≪≫ (compTensorRight (braiding a a) m c).symm).hom ≫
        (α_ _ _ _).inv ≫ (cancelTensorRight (syllepsis a a).symm c).hom ▷ tensorHom m (𝟙 c) ≫
          (λ_ _).hom =
      (tensorIso (monodromy m β) (Iso.refl (𝟙 c))).hom := by
    rw [cancelTensorRight, SymmetricMonoidalHomomorphism.compTensorRight_eq,
      SymmetricMonoidalHomomorphism.compTensorRight_eq, ← rightTensoring_mapId]
    exact map₂_twice (SymmetricMonoidalHomomorphism.rightTensoring c) (syllepsis a a).symm β
  rw [hm] at h
  refine Eq.trans ?_ h
  have hP : (pantsBraid m β c).hom = 𝟙 _ ⊗≫ (associator a a c).inv ◁
      ((tensorIso β (Iso.refl (𝟙 c)) ≪≫ (compTensorRight (braiding a a) m c).symm).hom ≫
        tensorHom (braiding a a) (𝟙 c) ◁ ((λ_ _).inv ≫ (associator a a c).unit.hom ▷ _)) ⊗≫
      𝟙 _ := by
    simp [pantsBraid, bicategoricalIsoComp, bicategoricalComp]
  rw [hP]
  generalize (tensorIso β (Iso.refl (𝟙 c)) ≪≫ (compTensorRight (braiding a a) m c).symm).hom = x
  generalize (swapHeadInvolution a a c).hom = J
  generalize (associator a a c).unit.hom = U
  bicategory

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m) {q : ℕ}

/-- The loop of the actions of one colour twice: the monodromy undone between two merges. -/
def selfLoop (c : Fin q) :
    tensorHom (𝟙 a) (act m q c) ≫ act m q c ⟶ tensorHom (𝟙 a) (act m q c) ≫ act m q c :=
  (merge m α q c).hom ≫
    (whiskerLeftIso (associator a a (slots a q)).inv
      (tensorIso (monodromy m β) (Iso.refl (𝟙 (slots a q))))).inv ▷ act m q c ≫
    (merge m α q c).inv

variable {i : unit ⟶ a} {L : List PUnit.{o + 1}}

/-- **Two exchanges of equal colours** cancel up to the loop of the monodromy. -/
theorem exchangeCell_self (c : Fin q) (cs : NestColouring q L) :
    swapHead a a (nest (letterObj a) L) ◁ (exchangeCell (i := i) (passSelf m α β q c) cs).hom ≫
        (exchangeCell (passSelf m α β q c) cs).hom =
      (α_ _ _ _).inv ≫ (swapHeadInvolution a a (nest (letterObj a) L)).hom ▷ _ ≫ (λ_ _).hom ≫
        pairWordLoop (selfLoop m β α c) cs := by
  refine exchangeCell_twice _ _ _ ?_ cs
  have h := pantsBraid_twice m β (slots a q)
  simp only [passSelf, selfLoop]
  generalize whiskerLeftIso (associator a a (slots a q)).inv
    (tensorIso (monodromy m β) (Iso.refl (𝟙 (slots a q)))) = K at h ⊢
  generalize pantsBraid m β (slots a q) = pb at h ⊢
  generalize merge m α q c = μ
  generalize swapHeadInvolution a a (slots a q) = J at h ⊢
  exact whiskered_passTwice (P := pantsHead m (slots a q)) (R := act m q c)
    (T := tensorHom (𝟙 a) (act m q c)) J
    (μ : tensorHom (𝟙 a) (act m q c) ≫ act m q c ≅ pantsHead m (slots a q) ≫ act m q c) pb K h

end BordismPresentation.Push.Forest
