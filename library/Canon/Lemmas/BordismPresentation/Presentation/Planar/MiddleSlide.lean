/-
A torus between two segment twists slides out of the pants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SlideLoop

/-!
# A torus between two segments

Three tori in a row meet in `m ≫ d`, `d ≫ m` and `m ≫ d`.  A twist of the torus between twists of
the two segments, with the torus opened before and closed after, is read through a seam as the
same composite on `d₁ ≫ m₁` followed by `d₁`, when the cells pass the seam.

## Main results

* `BordismPresentation.Planar.middle_slide`: the composite read through the seam.
* `BordismPresentation.Planar.tensorMap₂_middle`: the composite at the first of two factors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

section Slide

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
  (φ : d₁ ≫ a₀ ≫ n ≅ m ≫ d) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)

/-- **The composite on the middle torus, read through the seam.** -/
theorem middle_slide (εd : 𝟙 a ⟶ d ≫ m) (ε : d ≫ m ⟶ 𝟙 a) (u₁ : 𝟙 b ⟶ d₁ ≫ m₁)
    (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b)
    (hu : (ρ_ m).inv ≫ m ◁ εd ≫ (slide φ α).hom = (λ_ m).inv ≫ u₁ ▷ m)
    (hc : (slide φ α).hom ≫ c₁ ▷ m ≫ (λ_ m).hom = m ◁ ε ≫ (ρ_ m).hom)
    (X : m ≫ d ⟶ m ≫ d) (X' : m₁ ≫ d₁ ⟶ m₁ ≫ d₁)
    (hX : 𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ X' ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d))
    (E : d ≫ m ⟶ d ≫ m) (Y₁ Y₂ : d₁ ≫ m₁ ⟶ d₁ ≫ m₁)
    (hA : (α_ m d m).inv ≫ X ▷ m ≫ (α_ m d m).hom ≫ (slide φ α).hom =
      (slide φ α).hom ≫ Y₁ ▷ m)
    (hE : m ◁ E ≫ (slide φ α).hom = (slide φ α).hom ≫ Y₂ ▷ m) :
    𝟙 (m ≫ d) ⊗≫ m ◁ εd ▷ d ⊗≫ (m ≫ d) ◁ X ⊗≫ m ◁ E ▷ d ⊗≫ X ▷ (m ≫ d) ⊗≫
        m ◁ ε ▷ d ⊗≫ 𝟙 (m ≫ d) =
      φ.inv ≫ (𝟙 d₁ ⊗≫ u₁ ▷ d₁ ⊗≫ d₁ ◁ X' ⊗≫ Y₂ ▷ d₁ ⊗≫ Y₁ ▷ d₁ ⊗≫ c₁ ▷ d₁ ⊗≫ 𝟙 d₁) ▷
        (a₀ ≫ n) ⊗≫ φ.hom := by
  have hE' : m ◁ E = (slide φ α).hom ≫ Y₂ ▷ m ≫ (slide φ α).inv := by
    rw [← reassoc_of% hE, Iso.hom_inv_id, Category.comp_id]
  have hA' : (α_ m d m).inv ≫ X ▷ m ≫ (α_ m d m).hom =
      (slide φ α).hom ≫ Y₁ ▷ m ≫ (slide φ α).inv := by
    rw [← reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
  have hu' : (ρ_ m).inv ≫ m ◁ εd = (λ_ m).inv ≫ u₁ ▷ m ≫ (slide φ α).inv := by
    rw [← reassoc_of% hu, Iso.hom_inv_id, Category.comp_id]
  have hc' : m ◁ ε ≫ (ρ_ m).hom = (slide φ α).hom ≫ c₁ ▷ m ≫ (λ_ m).hom := hc.symm
  have hX' : 𝟙 ((m ≫ d) ≫ m ≫ d) ⊗≫ (m ≫ d) ◁ X ⊗≫ (slide φ α).hom ▷ d ⊗≫
        𝟙 ((d₁ ≫ m₁) ≫ m ≫ d) =
      𝟙 ((m ≫ d) ≫ m ≫ d) ⊗≫ (slide φ α).hom ▷ d ⊗≫ (d₁ ≫ m₁) ◁ φ.inv ⊗≫
        d₁ ◁ X' ▷ (a₀ ≫ n) ⊗≫ (d₁ ≫ m₁) ◁ φ.hom ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ((m ≫ d) ◁ X ≫ φ.inv ▷ (m ≫ d)) ⊗≫ d₁ ◁ α.inv ▷ d ⊗≫ 𝟙 _ := by
          simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ φ.inv ▷ (m ≫ d) ⊗≫ d₁ ◁ (𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫
            α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by
          rw [hX]
          simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
  calc _ = 𝟙 _ ⊗≫ ((ρ_ m).inv ≫ m ◁ εd) ▷ d ⊗≫
        (𝟙 ((m ≫ d) ≫ m ≫ d) ⊗≫ (m ≫ d) ◁ X ⊗≫ (slide φ α).hom ▷ d ⊗≫
          𝟙 ((d₁ ≫ m₁) ≫ m ≫ d)) ⊗≫ (slide φ α).inv ▷ d ⊗≫ (m ◁ E) ▷ d ⊗≫
        ((α_ m d m).inv ≫ X ▷ m ≫ (α_ m d m).hom) ▷ d ⊗≫
          (m ◁ ε ≫ (ρ_ m).hom) ▷ d ⊗≫ 𝟙 _ := by
        symm
        calc _ = 𝟙 (m ≫ d) ⊗≫ m ◁ εd ▷ d ⊗≫ (m ≫ d) ◁ X ⊗≫
              ((slide φ α).hom ≫ (slide φ α).inv) ▷ d ⊗≫ m ◁ E ▷ d ⊗≫ X ▷ (m ≫ d) ⊗≫
              m ◁ ε ▷ d ⊗≫ 𝟙 (m ≫ d) := by bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ▷ (m ≫ d) ⊗≫ ((slide φ α).inv ≫ (slide φ α).hom) ▷ d ⊗≫
        (d₁ ≫ m₁) ◁ φ.inv ⊗≫ d₁ ◁ X' ▷ (a₀ ≫ n) ⊗≫ (d₁ ≫ m₁) ◁ φ.hom ⊗≫
        ((slide φ α).inv ≫ (slide φ α).hom) ▷ d ⊗≫ Y₂ ▷ (m ≫ d) ⊗≫
        ((slide φ α).inv ≫ (slide φ α).hom) ▷ d ⊗≫ Y₁ ▷ (m ≫ d) ⊗≫
        ((slide φ α).inv ≫ (slide φ α).hom) ▷ d ⊗≫ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [hu', hX', hE', hA', hc']; bicategory
    _ = 𝟙 _ ⊗≫ (u₁ ▷ (m ≫ d) ≫ (d₁ ≫ m₁) ◁ φ.inv) ⊗≫ d₁ ◁ X' ▷ (a₀ ≫ n) ⊗≫
        ((d₁ ≫ m₁) ◁ φ.hom ≫ (Y₂ ≫ Y₁ ≫ c₁) ▷ (m ≫ d)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ φ.inv ⊗≫ u₁ ▷ d₁ ▷ (a₀ ≫ n) ⊗≫ d₁ ◁ X' ▷ (a₀ ≫ n) ⊗≫
        (Y₂ ≫ Y₁ ≫ c₁) ▷ (d₁ ≫ a₀ ≫ n) ⊗≫ φ.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange (Y₂ ≫ Y₁ ≫ c₁) φ.hom]; bicategory
    _ = _ := by bicategory

end Slide

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X A A' : B}
  {f : A ⟶ A'} {g : A' ⟶ A}

/-- The composite next to an identity is the composite of the tensored cells. -/
theorem tensorMap₂_middle (p : 𝟙 A ⟶ f ≫ g) (q : f ≫ g ⟶ 𝟙 A) (Y : g ≫ f ⟶ g ≫ f)
    (y₂ y₁ : f ≫ g ⟶ f ≫ g) :
    tensorMap₂ S.tensor
        (𝟙 f ⊗≫ p ▷ f ⊗≫ f ◁ Y ⊗≫ y₂ ▷ f ⊗≫ y₁ ▷ f ⊗≫ q ▷ f ⊗≫ 𝟙 f) (𝟙 (𝟙 X)) =
      𝟙 (S.tensorHom f (𝟙 X)) ⊗≫ S.rightTensorUnit p X ▷ S.tensorHom f (𝟙 X) ⊗≫
        S.tensorHom f (𝟙 X) ◁ ((S.tensorCompRight g f X).inv ≫
          tensorMap₂ S.tensor Y (𝟙 (𝟙 X)) ≫ (S.tensorCompRight g f X).hom) ⊗≫
        ((S.tensorCompRight f g X).inv ≫ tensorMap₂ S.tensor y₂ (𝟙 (𝟙 X)) ≫
          (S.tensorCompRight f g X).hom) ▷ S.tensorHom f (𝟙 X) ⊗≫
        ((S.tensorCompRight f g X).inv ≫ tensorMap₂ S.tensor y₁ (𝟙 (𝟙 X)) ≫
          (S.tensorCompRight f g X).hom) ▷ S.tensorHom f (𝟙 X) ⊗≫
        S.rightTensorCounit q X ▷ S.tensorHom f (𝟙 X) ⊗≫ 𝟙 (S.tensorHom f (𝟙 X)) := by
  have e : 𝟙 f ⊗≫ p ▷ f ⊗≫ f ◁ Y ⊗≫ y₂ ▷ f ⊗≫ y₁ ▷ f ⊗≫ q ▷ f ⊗≫ 𝟙 f =
      (λ_ f).inv ≫ p ▷ f ≫ (α_ f g f).hom ≫ f ◁ Y ≫ (α_ f g f).inv ≫ y₂ ▷ f ≫ y₁ ▷ f ≫
        q ▷ f ≫ (λ_ f).hom := by bicategory
  have hl := tensorMap₂_inv_left S (X := X) (λ_ f) (S.tensorCompRight (𝟙 A) f X ≪≫
    whiskerRightIso (S.tensorIdIso A X) _ ≪≫ λ_ _) (tensorMap₂_leftUnitor_left S f)
  have ha := tensorMap₂_inv_left S (X := X) (α_ f g f) (S.tensorCompRight (f ≫ g) f X ≪≫
      whiskerRightIso (S.tensorCompRight f g X) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (S.tensorCompRight g f X).symm ≪≫ (S.tensorCompRight f (g ≫ f) X).symm)
      ((tensorMap₂_associator_left S f g f).trans (by simp))
  rw [e]
  conv_lhs => rw [show (𝟙 (𝟙 X)) = 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫
    𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) ≫ 𝟙 (𝟙 X) by simp]
  simp only [tensorMap₂_comp, tensorMap₂_whiskerLeft_left, tensorMap₂_whiskerRight_left,
    tensorMap₂_leftUnitor_left, tensorMap₂_associator_left, hl, ha,
      Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit]
  simp [bicategoricalComp]

end Tensor

end BordismPresentation.Planar
