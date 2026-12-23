/-
The loop of a hole slides through a seam.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.BraidOfSlide
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Slide
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker

/-!
# Sliding the loop of a hole

A cell `X` of `m ≫ d` gives a cell of two tori in a row, and with a hole a loop of one torus.  If
`X` passes the seam to a cell `X'` of `m₁ ≫ d₁`, the slide carries the loop made with `X` to the
loop made with `X'` before `m`.  Tensored with an identity, the loop of a hole is the loop of the
tensored hole.

## Main results

* `BordismPresentation.Planar.slide_holeLoop`.
* `BordismPresentation.Planar.tensorMap₂_holeLoop_right`, `tensorMap₂_holeLoop_left`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

open MappingClass

section Slide

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
  (φ : d₁ ≫ a₀ ≫ n ≅ m ≫ d) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)

/-- **The slide carries the loop of a hole.** -/
theorem slide_holeLoop (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d)
    (ε : d ≫ m ⟶ 𝟙 a) (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (hz : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) (u₁ : 𝟙 b ⟶ d₁ ≫ m₁)
    (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (hφ : φ.hom = closeSeam η c₁ α.inv)
    (hφ' : φ.inv = openSeam ηd u₁ α.hom) (X : m ≫ d ⟶ m ≫ d) (X' : m₁ ≫ d₁ ⟶ m₁ ≫ d₁)
    (hX : 𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ X' ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) :
    m ◁ holeLoop εd ε (𝟙 _ ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 _) ≫ (slide φ α).hom =
      (slide φ α).hom ≫
        holeLoop u₁ c₁ (𝟙 _ ⊗≫ d₁ ◁ X' ▷ m₁ ⊗≫ 𝟙 _) ▷ m := by
  have hc := closeSeam_whiskerRight η ε hz c₁ α.inv
  rw [← hφ] at hc
  have ho := open_slide_hom φ α εd ηd hd u₁ hφ'
  calc m ◁ holeLoop εd ε (𝟙 _ ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 _) ≫ (slide φ α).hom
      = 𝟙 _ ⊗≫ m ◁ εd ▷ (d ≫ m) ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
        ((m ≫ d ≫ m) ◁ ε ≫ (slide φ α).hom ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
        simp only [holeLoop]; bicategory
    _ = 𝟙 _ ⊗≫ m ◁ εd ▷ (d ≫ m) ⊗≫ ((m ≫ d) ◁ X ≫ φ.inv ▷ (m ≫ d)) ▷ m ⊗≫
        d₁ ◁ α.inv ▷ (d ≫ m) ⊗≫ ((d₁ ≫ m₁) ≫ m) ◁ ε ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ m ◁ εd ▷ (d ≫ m) ⊗≫ φ.inv ▷ ((m ≫ d) ≫ m) ⊗≫
        d₁ ◁ (𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) ▷ m ⊗≫
          ((d₁ ≫ m₁) ≫ m) ◁ ε ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ m).inv ≫ m ◁ εd ≫ (slide φ α).hom) ▷ (d ≫ m) ⊗≫
        (d₁ ≫ m₁) ◁ φ.inv ▷ m ⊗≫ d₁ ◁ X' ▷ ((a₀ ≫ n) ≫ m) ⊗≫
          (d₁ ≫ m₁) ◁ (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ⊗≫ 𝟙 _ := by
        rw [hX]
        simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (u₁ ▷ (m ≫ d ≫ m) ≫ (d₁ ≫ m₁) ◁ ((α_ m d m).inv ≫ φ.inv ▷ m)) ⊗≫
        d₁ ◁ (X' ▷ (a₀ ≫ n ≫ m) ≫ (m₁ ≫ d₁) ◁ α.inv) ⊗≫
          (d₁ ≫ m₁) ◁ c₁ ▷ m ⊗≫ 𝟙 _ := by
        rw [ho, hc]
        bicategory
    _ = 𝟙 _ ⊗≫ φ.inv ▷ m ⊗≫ (u₁ ▷ ((d₁ ≫ a₀ ≫ n) ≫ m) ≫
          (d₁ ≫ m₁) ◁ ((α_ d₁ (a₀ ≫ n) m).hom ≫ d₁ ◁ ((α_ a₀ n m).hom ≫ α.inv))) ⊗≫
        d₁ ◁ X' ▷ (m₁ ≫ m) ⊗≫ (d₁ ≫ m₁) ◁ c₁ ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        simp only [slide, holeLoop, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

end Slide

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X A A' : B}
  {f : A ⟶ A'} {g : A' ⟶ A}

/-- Tensoring an inverse with an identity gives the inverse, on the left. -/
theorem tensorMap₂_inv_right {Y Y' : B} {h k : Y ⟶ Y'} (i : h ≅ k)
    (j : S.tensorHom (𝟙 X) h ≅ S.tensorHom (𝟙 X) k)
    (e : tensorMap₂ S.tensor (𝟙 (𝟙 X)) i.hom = j.hom) :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) i.inv = j.inv :=
  congrArg Iso.inv (Iso.ext e : S.tensorHomIso (Iso.refl (𝟙 X)) i = j)

/-- Tensoring an inverse with an identity gives the inverse, on the right. -/
theorem tensorMap₂_inv_left {Y Y' : B} {h k : Y ⟶ Y'} (i : h ≅ k)
    (j : S.tensorHom h (𝟙 X) ≅ S.tensorHom k (𝟙 X))
    (e : tensorMap₂ S.tensor i.hom (𝟙 (𝟙 X)) = j.hom) :
    tensorMap₂ S.tensor i.inv (𝟙 (𝟙 X)) = j.inv :=
  congrArg Iso.inv (Iso.ext e : S.tensorHomIso i (Iso.refl (𝟙 X)) = j)

/-- A right unitor with an identity on its left. -/
theorem tensorMap₂_rightUnitor_right {Y Y' : B} (h : Y ⟶ Y') :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (ρ_ h).hom =
      (S.tensorCompLeft X h (𝟙 Y')).hom ≫ S.tensorHom (𝟙 X) h ◁ (S.tensorIdIso X Y').hom ≫
        (ρ_ _).hom := by
  have hw := tensorMap₂_rightUnitor S.tensor (𝟙 X) h
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom, TensorAssociator.tensorIdIso]
  rw [← hw]
  change _ = tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 _) ≫ _
  rw [← tensorMap₂_comp, unitors_inv_equal, Iso.inv_hom_id, Category.id_comp]

/-- A right unitor with an identity on its right. -/
theorem tensorMap₂_rightUnitor_left {Y Y' : B} (h : Y ⟶ Y') :
    tensorMap₂ S.tensor (ρ_ h).hom (𝟙 (𝟙 X)) =
      (S.tensorCompRight h (𝟙 Y') X).hom ≫ S.tensorHom h (𝟙 X) ◁ (S.tensorIdIso Y' X).hom ≫
        (ρ_ _).hom := by
  have hw := tensorMap₂_rightUnitor S.tensor h (𝟙 X)
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom, TensorAssociator.tensorIdIso]
  rw [← hw]
  change _ = tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).inv ≫ _
  rw [← tensorMap₂_comp, unitors_inv_equal, Iso.inv_hom_id, Category.id_comp]

/-- An identity next to the loop of a hole is the loop of the tensored hole. -/
theorem tensorMap₂_holeLoop_right (p : 𝟙 A ⟶ f ≫ g) (q : f ≫ g ⟶ 𝟙 A) (Y : g ≫ f ⟶ g ≫ f) :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (holeLoop p q (𝟙 _ ⊗≫ f ◁ Y ▷ g ⊗≫ 𝟙 _)) =
      (S.tensorCompLeft X f g).hom ≫
        holeLoop (S.leftTensorUnit X p) (S.leftTensorCounit X q)
          (𝟙 _ ⊗≫ S.tensorHom (𝟙 X) f ◁ ((S.tensorCompLeft X g f).inv ≫
            tensorMap₂ S.tensor (𝟙 (𝟙 X)) Y ≫ (S.tensorCompLeft X g f).hom) ▷
              S.tensorHom (𝟙 X) g ⊗≫ 𝟙 _) ≫
        (S.tensorCompLeft X f g).inv := by
  have e : holeLoop p q (𝟙 _ ⊗≫ f ◁ Y ▷ g ⊗≫ 𝟙 _) =
      (λ_ _).inv ≫ p ▷ (f ≫ g) ≫ (α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫
        f ◁ Y ▷ g ≫ f ◁ (α_ g f g).hom ≫ (α_ f g (f ≫ g)).inv ≫ (f ≫ g) ◁ q ≫
          (ρ_ _).hom := by
    simp only [holeLoop]; bicategory
  have hl := tensorMap₂_inv_right S (X := X) (λ_ (f ≫ g)) (S.tensorCompLeft X (𝟙 A) (f ≫ g) ≪≫
    whiskerRightIso (S.tensorIdIso X A) _ ≪≫ λ_ _) (tensorMap₂_leftUnitor_right S (f ≫ g))
  have ha : ∀ {P Q R W : B} (u : P ⟶ Q) (v : Q ⟶ R) (t : R ⟶ W),
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) (α_ u v t).inv =
        (S.tensorCompLeft X (u) (v ≫ t) ≪≫ whiskerLeftIso _ (S.tensorCompLeft X v t) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (S.tensorCompLeft X u v).symm _ ≪≫
            (S.tensorCompLeft X (u ≫ v) t).symm).hom := fun u v t =>
    tensorMap₂_inv_right S (α_ u v t) (S.tensorCompLeft X (u ≫ v) t ≪≫
      whiskerRightIso (S.tensorCompLeft X u v) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (S.tensorCompLeft X v t).symm ≪≫ (S.tensorCompLeft X u (v ≫ t)).symm)
      (tensorMap₂_associator_right S u v t) |>.trans (by simp)
  rw [e]
  conv_lhs => rw [show (𝟙 (𝟙 X)) = 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫
    𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) by simp]
  simp only [tensorMap₂_comp, tensorMap₂_whiskerLeft_right, tensorMap₂_whiskerRight_right,
    tensorMap₂_rightUnitor_right, tensorMap₂_associator_right, hl, ha,
      Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerRightIso_inv,
    TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit, holeLoop]
  simp [bicategoricalComp]
  calc
    _ = 𝟙 _ ⊗≫ ((S.leftTensorUnit X p) ▷ S.tensorHom (𝟙 X) (f ≫ g) ≫
          (S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g) ◁ (S.tensorCompLeft X f g).hom) ⊗≫
        S.tensorHom (𝟙 X) f ◁ ((S.tensorCompLeft X g f).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) Y ≫
              (S.tensorCompLeft X g f).hom) ▷ S.tensorHom (𝟙 X) g ⊗≫
        ((S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g) ◁ (S.tensorCompLeft X f g).inv ≫
          (S.tensorCompLeft X f g).inv ▷ S.tensorHom (𝟙 X) (f ≫ g)) ⊗≫
        S.tensorHom (𝟙 X) (f ≫ g) ◁ ((S.tensorCompLeft X f g).hom ≫ S.leftTensorCounit X q) ⊗≫
          𝟙 (S.tensorHom (𝟙 X) (f ≫ g)) := by
      simp [TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit,
        bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (S.tensorCompLeft X f g).hom ⊗≫
        (S.leftTensorUnit X p) ▷ (S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g) ⊗≫
        S.tensorHom (𝟙 X) f ◁ ((S.tensorCompLeft X g f).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) Y ≫
              (S.tensorCompLeft X g f).hom) ▷ S.tensorHom (𝟙 X) g ⊗≫
        ((S.tensorCompLeft X f g).inv ▷ (S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g) ≫
          S.tensorHom (𝟙 X) (f ≫ g) ◁ (S.leftTensorCounit X q)) ⊗≫
          𝟙 (S.tensorHom (𝟙 X) (f ≫ g)) := by
      rw [← whisker_exchange, whisker_exchange (S.tensorCompLeft X f g).inv
        (S.tensorCompLeft X f g).inv]
      simp [bicategoricalComp]
    _ = _ := by
      rw [← whisker_exchange]
      simp [TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit,
        bicategoricalComp]

/-- The loop of a hole next to an identity is the loop of the tensored hole. -/
theorem tensorMap₂_holeLoop_left (p : 𝟙 A ⟶ f ≫ g) (q : f ≫ g ⟶ 𝟙 A) (Y : g ≫ f ⟶ g ≫ f) :
    tensorMap₂ S.tensor (holeLoop p q (𝟙 _ ⊗≫ f ◁ Y ▷ g ⊗≫ 𝟙 _)) (𝟙 (𝟙 X)) =
      (S.tensorCompRight f g X).hom ≫
        holeLoop (S.rightTensorUnit p X) (S.rightTensorCounit q X)
          (𝟙 _ ⊗≫ S.tensorHom f (𝟙 X) ◁ ((S.tensorCompRight g f X).inv ≫
            tensorMap₂ S.tensor Y (𝟙 (𝟙 X)) ≫ (S.tensorCompRight g f X).hom) ▷
              S.tensorHom g (𝟙 X) ⊗≫ 𝟙 _) ≫
        (S.tensorCompRight f g X).inv := by
  have e : holeLoop p q (𝟙 _ ⊗≫ f ◁ Y ▷ g ⊗≫ 𝟙 _) =
      (λ_ _).inv ≫ p ▷ (f ≫ g) ≫ (α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫
        f ◁ Y ▷ g ≫ f ◁ (α_ g f g).hom ≫ (α_ f g (f ≫ g)).inv ≫ (f ≫ g) ◁ q ≫
          (ρ_ _).hom := by
    simp only [holeLoop]; bicategory
  have hl := tensorMap₂_inv_left S (X := X) (λ_ (f ≫ g)) (S.tensorCompRight (𝟙 A) (f ≫ g) X ≪≫
    whiskerRightIso (S.tensorIdIso A X) _ ≪≫ λ_ _) (tensorMap₂_leftUnitor_left S (f ≫ g))
  have ha : ∀ {P Q R W : B} (u : P ⟶ Q) (v : Q ⟶ R) (t : R ⟶ W),
      tensorMap₂ S.tensor (α_ u v t).inv (𝟙 (𝟙 X)) =
        (S.tensorCompRight u (v ≫ t) X ≪≫ whiskerLeftIso _ (S.tensorCompRight v t X) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (S.tensorCompRight u v X).symm _ ≪≫
            (S.tensorCompRight (u ≫ v) t X).symm).hom := fun u v t =>
    tensorMap₂_inv_left S (α_ u v t) (S.tensorCompRight (u ≫ v) t X ≪≫
      whiskerRightIso (S.tensorCompRight u v X) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (S.tensorCompRight v t X).symm ≪≫ (S.tensorCompRight u (v ≫ t) X).symm)
      (tensorMap₂_associator_left S u v t) |>.trans (by simp)
  rw [e]
  conv_lhs => rw [show (𝟙 (𝟙 X)) = 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫
    𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) by simp]
  simp only [tensorMap₂_comp, tensorMap₂_whiskerLeft_left, tensorMap₂_whiskerRight_left,
    tensorMap₂_rightUnitor_left, tensorMap₂_associator_left, hl, ha,
      Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerRightIso_inv,
    TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit, holeLoop]
  simp [bicategoricalComp]
  calc
    _ = 𝟙 _ ⊗≫ ((S.rightTensorUnit p X) ▷ S.tensorHom (f ≫ g) (𝟙 X) ≫
          (S.tensorHom f (𝟙 X) ≫ S.tensorHom g (𝟙 X)) ◁ (S.tensorCompRight f g X).hom) ⊗≫
        S.tensorHom f (𝟙 X) ◁ ((S.tensorCompRight g f X).inv ≫ tensorMap₂ S.tensor Y (𝟙 (𝟙 X)) ≫
              (S.tensorCompRight g f X).hom) ▷ S.tensorHom g (𝟙 X) ⊗≫
        ((S.tensorHom f (𝟙 X) ≫ S.tensorHom g (𝟙 X)) ◁ (S.tensorCompRight f g X).inv ≫
          (S.tensorCompRight f g X).inv ▷ S.tensorHom (f ≫ g) (𝟙 X)) ⊗≫
        S.tensorHom (f ≫ g) (𝟙 X) ◁ ((S.tensorCompRight f g X).hom ≫ S.rightTensorCounit q X) ⊗≫
          𝟙 (S.tensorHom (f ≫ g) (𝟙 X)) := by
      simp [TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit,
        bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (S.tensorCompRight f g X).hom ⊗≫
        (S.rightTensorUnit p X) ▷ (S.tensorHom f (𝟙 X) ≫ S.tensorHom g (𝟙 X)) ⊗≫
        S.tensorHom f (𝟙 X) ◁ ((S.tensorCompRight g f X).inv ≫ tensorMap₂ S.tensor Y (𝟙 (𝟙 X)) ≫
              (S.tensorCompRight g f X).hom) ▷ S.tensorHom g (𝟙 X) ⊗≫
        ((S.tensorCompRight f g X).inv ▷ (S.tensorHom f (𝟙 X) ≫ S.tensorHom g (𝟙 X)) ≫
          S.tensorHom (f ≫ g) (𝟙 X) ◁ (S.rightTensorCounit q X)) ⊗≫
          𝟙 (S.tensorHom (f ≫ g) (𝟙 X)) := by
      rw [← whisker_exchange, whisker_exchange (S.tensorCompRight f g X).inv
        (S.tensorCompRight f g X).inv]
      simp [bicategoricalComp]
    _ = _ := by
      rw [← whisker_exchange]
      simp [TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit,
        bicategoricalComp]

end Tensor

end BordismPresentation.Planar
