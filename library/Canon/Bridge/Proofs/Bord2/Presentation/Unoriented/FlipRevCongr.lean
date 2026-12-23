/-
Reversed cusp flips do not depend on the elbows up to isomorphism.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.FlipCongr

/-!
# Reversed cusp flips under isomorphisms of the elbows

As for the cusp flips: the reversed flip has the same form with the two folds exchanged, so it
moves along isomorphisms of the elbows, in the saddles and the cusps that occur in it.

## Main results

* `Canon.Bord2.ElbowCells.flipRev_of_congr`: the flip from the fold on the right to that on the
  left.
-/

namespace Canon.Bord2.ElbowCells

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {a b : B} {e e₁ : tensorObj a b ⟶ unit} {c c₁ : unit ⟶ tensorObj a b}
  {e' e'₁ : tensorObj b a ⟶ unit} {c' c'₁ : unit ⟶ tensorObj b a}

/-- The inverse saddle on the left of a strand is natural in the first elbows. -/
theorem leftSaddleInv_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e ≅ e₁) (j : c ≅ c₁)
    (h : d₁.saddle.inv = d.saddle.inv ≫ i.hom ▷ c ≫ e₁ ◁ j.hom) :
    d₁.leftSaddleInv = d.leftSaddleInv ≫
      (whiskerRightIso (tensorIso i (Iso.refl (𝟙 a))) (leftUnitor a).hom).hom ▷ unfoldLeft c ≫
        foldLeft e₁ ◁ (whiskerLeftIso (leftUnitor a).inv (tensorIso j (Iso.refl (𝟙 a)))).hom := by
  have n : (compTensorRight e c a).inv ≫ tensorHom₂ i.hom (𝟙 (𝟙 a)) ▷ tensorHom c (𝟙 a) ≫
      tensorHom e₁ (𝟙 a) ◁ tensorHom₂ j.hom (𝟙 (𝟙 a)) =
      tensorHom₂ (i.hom ▷ c ≫ e₁ ◁ j.hom) (𝟙 (𝟙 a)) ≫ (compTensorRight e₁ c₁ a).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc (compTensorRight e c a).hom, Iso.eq_comp_inv,
      Category.assoc]
    exact compTensorRight_natural (B := B) i.hom j.hom a
  have split : tensorHom₂ (d.saddle.inv ≫ i.hom ▷ c ≫ e₁ ◁ j.hom) (𝟙 (𝟙 a)) =
      tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
        tensorHom₂ (i.hom ▷ c ≫ e₁ ◁ j.hom) (𝟙 (𝟙 a)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  symm
  calc _ = ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
          (compTensorRight e c a).inv) ⊗≫
        (tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.hom ≫
          tensorHom₂ i.hom (𝟙 (𝟙 a)) ▷ ((leftUnitor a).hom ≫ (leftUnitor a).inv)) ▷
            tensorHom c (𝟙 a) ⊗≫
        (tensorHom e₁ (𝟙 a) ≫ (leftUnitor a).hom ≫ (leftUnitor a).inv) ◁
          tensorHom₂ j.hom (𝟙 (𝟙 a)) ⊗≫ 𝟙 _ := by
        dsimp only [leftSaddleInv, compTensorRight, Iso.trans_inv, Iso.symm_inv, whiskerRightIso,
          whiskerLeftIso, tensorIso]
        bicategory
    _ = ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
          (compTensorRight e c a).inv ≫ tensorHom₂ i.hom (𝟙 (𝟙 a)) ▷ tensorHom c (𝟙 a)) ⊗≫
        tensorHom e₁ (𝟙 a) ◁ ((leftUnitor a).unit.hom ▷ tensorHom c (𝟙 a) ≫
          ((leftUnitor a).hom ≫ (leftUnitor a).inv) ◁ tensorHom₂ j.hom (𝟙 (𝟙 a))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        dsimp only [compTensorRight, Iso.trans_inv, Iso.symm_inv]
        bicategory
    _ = ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
          ((compTensorRight e c a).inv ≫ tensorHom₂ i.hom (𝟙 (𝟙 a)) ▷ tensorHom c (𝟙 a) ≫
            tensorHom e₁ (𝟙 a) ◁ tensorHom₂ j.hom (𝟙 (𝟙 a)))) ⊗≫
        tensorHom e₁ (𝟙 a) ◁ (leftUnitor a).unit.hom ▷ tensorHom c₁ (𝟙 a) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp only [compTensorRight, Iso.trans_inv, Iso.symm_inv]
        bicategory
    _ = _ := by
        rw [n, leftSaddleInv, h, split]
        dsimp only [compTensorRight, Iso.trans_inv, Iso.symm_inv]
        bicategory

/-- The saddle on the right of a strand is natural in the turned elbows. -/
theorem rightSaddle_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e' ≅ e'₁) (j : c' ≅ c'₁)
    (h : d₁.saddle'.hom = (i.inv ▷ c'₁ ≫ e' ◁ j.inv) ≫ d.saddle'.hom) :
    d₁.rightSaddle =
      ((whiskerLeftIso (associator a b a).hom (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) i)
          (rightUnitor a).inv)).inv ▷ unfoldRight c'₁ ≫
        foldRight e' ◁ (whiskerLeftIso (rightUnitor a).hom (whiskerRightIso
          (tensorIso (Iso.refl (𝟙 a)) j) (associator a b a).inv)).inv) ≫ d.rightSaddle := by
  have n₁ := HomFunctor.compTensorLeft_natural_left a i.inv c'₁
  have n₂ := HomFunctor.compTensorLeft_natural_right a e' j.inv
  have split : tensorHom₂ (𝟙 (𝟙 a)) ((i.inv ▷ c'₁ ≫ e' ◁ j.inv) ≫ d.saddle'.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) (i.inv ▷ c'₁) ≫ tensorHom₂ (𝟙 (𝟙 a)) (e' ◁ j.inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, Category.comp_id,
      Category.comp_id, Category.assoc]
  let α := (associator a b a).hom
  let α' := (associator a b a).inv
  let r := (rightUnitor a).hom
  let r' := (rightUnitor a).inv
  symm
  calc _ = 𝟙 _ ⊗≫ α ◁ (tensorHom₂ (𝟙 (𝟙 a)) i.inv ▷ (r' ≫ r)) ▷
          (tensorHom (𝟙 a) c'₁ ≫ α') ⊗≫
        (α ≫ tensorHom (𝟙 a) e') ◁ ((r' ≫ r) ◁ tensorHom₂ (𝟙 (𝟙 a)) j.inv ≫
          (rightUnitor a).counit.hom ▷ tensorHom (𝟙 a) c') ▷ α' ⊗≫
        α ◁ ((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
          (tensorId a (tensorObj b a)).hom) ▷ α' ⊗≫ (associator a b a).unit.inv := by
        dsimp only [rightSaddle, compTensorLeft, Iso.trans_hom, Iso.symm_hom, whiskerRightIso,
          whiskerLeftIso, tensorIso, α, α', r, r']
        bicategory
    _ = 𝟙 _ ⊗≫ α ◁ (tensorHom₂ (𝟙 (𝟙 a)) i.inv ▷ (r' ≫ r) ≫
          tensorHom (𝟙 a) e' ◁ (rightUnitor a).counit.hom) ▷ (tensorHom (𝟙 a) c'₁ ≫ α') ⊗≫
        α ◁ (tensorHom (𝟙 a) e' ◁ tensorHom₂ (𝟙 (𝟙 a)) j.inv ≫
          (compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
          (tensorId a (tensorObj b a)).hom) ▷ α' ⊗≫ (associator a b a).unit.inv := by
        rw [whisker_exchange]
        dsimp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory
    _ = 𝟙 _ ⊗≫ (α ≫ tensorHom (𝟙 a) e'₁) ◁ (rightUnitor a).counit.hom ▷
          (tensorHom (𝟙 a) c'₁ ≫ α') ⊗≫
        α ◁ (tensorHom₂ (𝟙 (𝟙 a)) i.inv ▷ tensorHom (𝟙 a) c'₁ ≫
          (tensorHom (𝟙 a) e' ◁ tensorHom₂ (𝟙 (𝟙 a)) j.inv ≫ (compTensorLeft a e' c').hom) ≫
          tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫ (tensorId a (tensorObj b a)).hom) ▷ α' ⊗≫
        (associator a b a).unit.inv := by
        rw [← whisker_exchange]
        dsimp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory
    _ = _ := by
        rw [n₂]
        simp only [Category.assoc]
        rw [reassoc_of% n₁, rightSaddle, h, split]
        dsimp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory

/-- The flip from the fold on the right to the fold on the left transfers along isomorphisms of
the elbows. -/
theorem flipRev_of_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e ≅ e₁) (j : c ≅ c₁) (i' : e' ≅ e'₁) (j' : c' ≅ c'₁)
    (hS : d₁.saddle.inv = d.saddle.inv ≫ i.hom ▷ c ≫ e₁ ◁ j.hom)
    (hS' : d₁.saddle'.hom = (i'.inv ▷ c'₁ ≫ e' ◁ j'.inv) ≫ d.saddle'.hom)
    (hP : d₁.cuspFst.inv = d.cuspFst.inv ≫ (zigzagFstCongr i j').hom)
    (hQ : d₁.cuspFst'.hom = (zigzagSndCongr i' j).inv ≫ d.cuspFst'.hom)
    (h : d.flipCuspSaddleRev = d.flipSaddleCuspRev) :
    d₁.flipCuspSaddleRev = d₁.flipSaddleCuspRev := by
  let I := whiskerRightIso (tensorIso i (Iso.refl (𝟙 a))) (leftUnitor a).hom
  let J := whiskerLeftIso (leftUnitor a).inv (tensorIso j (Iso.refl (𝟙 a)))
  let I' := whiskerLeftIso (associator a b a).hom
    (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) i') (rightUnitor a).inv)
  let J' := whiskerLeftIso (rightUnitor a).hom
    (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) j') (associator a b a).inv)
  have eq₁ : (d.cuspFst.inv ⊗≫ 𝟙 (unfoldRight c' ≫ foldLeft e)) ≫
      J'.hom ▷ foldLeft e ≫ unfoldRight c'₁ ◁ I.hom =
      d₁.cuspFst.inv ⊗≫ 𝟙 (unfoldRight c'₁ ≫ foldLeft e₁) := by
    rw [hP]
    simp only [J', I, zigzagFstCongr, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have eq₂ : (unfoldLeft c₁ ◁ I'.inv ≫ J.inv ▷ foldRight e') ≫
      (𝟙 (unfoldLeft c ≫ foldRight e') ⊗≫ d.cuspFst'.hom) =
      𝟙 (unfoldLeft c₁ ≫ foldRight e'₁) ⊗≫ d₁.cuspFst'.hom := by
    rw [hQ]
    simp only [J, I', zigzagSndCongr, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have key := flip_congr (S := d.rightSaddle) (Ti := d.leftSaddleInv)
    (p := 𝟙 (unfoldLeft c ≫ foldRight e') ⊗≫ d.cuspFst'.hom)
    (qi := d.cuspFst.inv ⊗≫ 𝟙 (unfoldRight c' ≫ foldLeft e)) I' J' I J (by
      calc _ = d.flipCuspSaddleRev := by
            dsimp only [flipCuspSaddleRev, rightSaddle, leftSaddleInv, compTensorRight,
              compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := h
        _ = _ := by
          dsimp only [flipSaddleCuspRev, rightSaddle, leftSaddleInv, compTensorRight,
            compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
          bicategory)
  rw [eq₁, eq₂, ← rightSaddle_congr d d₁ i' j' hS', ← leftSaddleInv_congr d d₁ i j hS] at key
  refine Eq.trans ?_ (key.trans ?_) <;>
    (dsimp only [flipCuspSaddleRev, flipSaddleCuspRev, rightSaddle, leftSaddleInv, compTensorRight,
        compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

end Canon.Bord2.ElbowCells
