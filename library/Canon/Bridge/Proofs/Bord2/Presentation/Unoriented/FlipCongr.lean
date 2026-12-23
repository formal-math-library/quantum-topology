/-
Cusp flips do not depend on the elbows up to isomorphism.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CoevaluationFlips
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# Cusp flips under isomorphisms of the elbows

If two families of elbow cells differ by isomorphisms of the four elbows, in the saddles and the
cusps that occur in a cusp flip, then the flip holds in one as soon as it holds in the other.

## Main results

* `Canon.Bord2.ElbowCells.flip_of_congr`: the flip from the fold on the left to that on the right.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

section Congr

variable {B : Type u} [Bicategory.{w, v} B] {X a : B} {fL fL₁ fR fR₁ : X ⟶ a}
  {uL uL₁ uR uR₁ : a ⟶ X} (I : fL ≅ fL₁) (J : uL ≅ uL₁) (I' : fR ≅ fR₁) (J' : uR ≅ uR₁)
  {S : fL ≫ uL ⟶ 𝟙 X} {Ti : 𝟙 X ⟶ fR ≫ uR} {p : uR ≫ fL ⟶ 𝟙 a} {qi : 𝟙 a ⟶ uL ≫ fR}

/-- The two sides of a flip, moved along isomorphisms of its four 1-morphisms, still agree. -/
theorem flip_congr
    (h : 𝟙 fL ⊗≫ fL ◁ qi ⊗≫ S ▷ fR ⊗≫ 𝟙 fR = 𝟙 fL ⊗≫ Ti ▷ fL ⊗≫ fR ◁ p ⊗≫ 𝟙 fR) :
    𝟙 fL₁ ⊗≫ fL₁ ◁ (qi ≫ J.hom ▷ fR ≫ uL₁ ◁ I'.hom) ⊗≫
        ((I.inv ▷ uL₁ ≫ fL ◁ J.inv) ≫ S) ▷ fR₁ ⊗≫ 𝟙 fR₁ =
      𝟙 fL₁ ⊗≫ (Ti ≫ I'.hom ▷ uR ≫ fR₁ ◁ J'.hom) ▷ fL₁ ⊗≫
        fR₁ ◁ ((uR₁ ◁ I.inv ≫ J'.inv ▷ fL) ≫ p) ⊗≫ 𝟙 fR₁ := by
  have e₁ : 𝟙 fL₁ ⊗≫ fL₁ ◁ (qi ≫ J.hom ▷ fR ≫ uL₁ ◁ I'.hom) ⊗≫
      ((I.inv ▷ uL₁ ≫ fL ◁ J.inv) ≫ S) ▷ fR₁ ⊗≫ 𝟙 fR₁ =
      I.inv ⊗≫ (𝟙 fL ⊗≫ fL ◁ qi ⊗≫ S ▷ fR ⊗≫ 𝟙 fR) ⊗≫ I'.hom := by
    calc _ = 𝟙 fL₁ ⊗≫ fL₁ ◁ qi ⊗≫
          ((fL₁ ◁ J.hom) ▷ fR ≫ ((fL₁ ≫ uL₁) ◁ I'.hom ≫ (I.inv ▷ uL₁) ▷ fR₁)) ⊗≫
            (fL ◁ J.inv) ▷ fR₁ ⊗≫ S ▷ fR₁ ⊗≫ 𝟙 fR₁ := by bicategory
      _ = 𝟙 fL₁ ⊗≫ fL₁ ◁ qi ⊗≫ (fL₁ ◁ J.hom ≫ I.inv ▷ uL₁) ▷ fR ⊗≫
          ((fL ≫ uL₁) ◁ I'.hom ≫ (fL ◁ J.inv) ▷ fR₁) ⊗≫ S ▷ fR₁ ⊗≫ 𝟙 fR₁ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 fL₁ ⊗≫ fL₁ ◁ qi ⊗≫ (I.inv ▷ uL ≫ fL ◁ J.hom) ▷ fR ⊗≫
          ((fL ◁ J.inv) ▷ fR ≫ (fL ≫ uL) ◁ I'.hom) ⊗≫ S ▷ fR₁ ⊗≫ 𝟙 fR₁ := by
        rw [whisker_exchange, whisker_exchange]
      _ = 𝟙 fL₁ ⊗≫ (fL₁ ◁ qi ≫ I.inv ▷ (uL ≫ fR)) ⊗≫ fL ◁ (J.hom ≫ J.inv) ▷ fR ⊗≫
          ((fL ≫ uL) ◁ I'.hom ≫ S ▷ fR₁) ⊗≫ 𝟙 fR₁ := by bicategory
      _ = _ := by rw [whisker_exchange, whisker_exchange, J.hom_inv_id]; bicategory
  have e₂ : 𝟙 fL₁ ⊗≫ (Ti ≫ I'.hom ▷ uR ≫ fR₁ ◁ J'.hom) ▷ fL₁ ⊗≫
      fR₁ ◁ ((uR₁ ◁ I.inv ≫ J'.inv ▷ fL) ≫ p) ⊗≫ 𝟙 fR₁ =
      I.inv ⊗≫ (𝟙 fL ⊗≫ Ti ▷ fL ⊗≫ fR ◁ p ⊗≫ 𝟙 fR) ⊗≫ I'.hom := by
    calc _ = 𝟙 fL₁ ⊗≫ Ti ▷ fL₁ ⊗≫ I'.hom ▷ uR ▷ fL₁ ⊗≫
          fR₁ ◁ (J'.hom ▷ fL₁ ≫ uR₁ ◁ I.inv) ⊗≫ fR₁ ◁ J'.inv ▷ fL ⊗≫ fR₁ ◁ p ⊗≫
            𝟙 fR₁ := by bicategory
      _ = 𝟙 fL₁ ⊗≫ Ti ▷ fL₁ ⊗≫ (I'.hom ▷ (uR ≫ fL₁) ≫ fR₁ ◁ (uR ◁ I.inv)) ⊗≫
          fR₁ ◁ (J'.hom ≫ J'.inv) ▷ fL ⊗≫ fR₁ ◁ p ⊗≫ 𝟙 fR₁ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 fL₁ ⊗≫ (Ti ▷ fL₁ ≫ (fR ≫ uR) ◁ I.inv) ⊗≫
          (I'.hom ▷ (uR ≫ fL) ≫ fR₁ ◁ p) ⊗≫ 𝟙 fR₁ := by
        rw [← whisker_exchange, J'.hom_inv_id]; bicategory
      _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; bicategory
  rw [e₁, e₂, h]

end Congr

namespace ElbowCells

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {a b : B} {e e₁ : tensorObj a b ⟶ unit} {c c₁ : unit ⟶ tensorObj a b}
  {e' e'₁ : tensorObj b a ⟶ unit} {c' c'₁ : unit ⟶ tensorObj b a}

/-- Tensoring with an object respects composition, naturally in both 1-morphisms. -/
theorem compTensorRight_natural {x y z : B} {f f₁ : x ⟶ y} {g g₁ : y ⟶ z} (η : f ⟶ f₁)
    (θ : g ⟶ g₁) (o : B) :
    tensorHom₂ η (𝟙 (𝟙 o)) ▷ tensorHom g (𝟙 o) ≫ tensorHom f₁ (𝟙 o) ◁ tensorHom₂ θ (𝟙 (𝟙 o)) ≫
        (compTensorRight f₁ g₁ o).hom =
      (compTensorRight f g o).hom ≫ tensorHom₂ (η ▷ g ≫ f₁ ◁ θ) (𝟙 (𝟙 o)) := by
  have h := HomFunctor.tensorComp_natural η (𝟙 (𝟙 o)) θ (𝟙 (𝟙 o))
  change _ ≫ _ ≫ (tensorComp f₁ (𝟙 o) g₁ (𝟙 o)).hom ≫ tensorHom₂ (𝟙 (f₁ ≫ g₁)) (λ_ (𝟙 o)).hom =
    ((tensorComp f (𝟙 o) g (𝟙 o)).hom ≫ tensorHom₂ (𝟙 (f ≫ g)) (λ_ (𝟙 o)).hom) ≫ _
  rw [reassoc_of% h, Category.assoc, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

/-- A tensor product with an identity of an inverse is inverse. -/
theorem tensorHom₂_inv_id {x y : B} {f f₁ : x ⟶ y} (i : f ≅ f₁) (o : B) :
    (tensorIso i (Iso.refl (𝟙 o))).inv = tensorHom₂ i.inv (𝟙 (𝟙 o)) :=
  rfl

/-- The saddle on the left of a strand is natural in the first elbows. -/
theorem leftSaddle_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e ≅ e₁) (j : c ≅ c₁)
    (h : d₁.saddle.hom = (i.inv ▷ c₁ ≫ e ◁ j.inv) ≫ d.saddle.hom) :
    d₁.leftSaddle =
      ((whiskerRightIso (tensorIso i (Iso.refl (𝟙 a))) (leftUnitor a).hom).inv ▷ unfoldLeft c₁ ≫
        foldLeft e ◁ (whiskerLeftIso (leftUnitor a).inv (tensorIso j (Iso.refl (𝟙 a)))).inv) ≫
          d.leftSaddle := by
  have n := compTensorRight_natural (B := B) i.inv j.inv a
  have split : tensorHom₂ ((i.inv ▷ c₁ ≫ e ◁ j.inv) ≫ d.saddle.hom) (𝟙 (𝟙 a)) =
      tensorHom₂ (i.inv ▷ c₁ ≫ e ◁ j.inv) (𝟙 (𝟙 a)) ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  symm
  calc _ = 𝟙 _ ⊗≫ tensorHom₂ i.inv (𝟙 (𝟙 a)) ▷ (leftUnitor a).hom ▷
        ((leftUnitor a).inv ≫ tensorHom c₁ (𝟙 a)) ⊗≫
        ((tensorHom e (𝟙 a) ≫ (leftUnitor a).hom ≫ (leftUnitor a).inv) ◁
            tensorHom₂ j.inv (𝟙 (𝟙 a)) ≫
          (tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.inv) ▷ tensorHom c (𝟙 a)) ⊗≫
        ((compTensorRight e c a).hom ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫
          (tensorId (tensorObj a b) a).hom) := by
        dsimp only [leftSaddle, compTensorRight, Iso.trans_hom, Iso.symm_hom, whiskerRightIso,
          whiskerLeftIso, tensorHom₂_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorHom₂ i.inv (𝟙 (𝟙 a)) ▷
          ((leftUnitor a).hom ≫ (leftUnitor a).inv) ≫
        tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.inv) ▷ tensorHom c₁ (𝟙 a) ⊗≫
        tensorHom e (𝟙 a) ◁ tensorHom₂ j.inv (𝟙 (𝟙 a)) ⊗≫
        ((compTensorRight e c a).hom ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫
          (tensorId (tensorObj a b) a).hom) := by
        rw [whisker_exchange]; dsimp only [compTensorRight, Iso.trans_hom, Iso.symm_hom]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom e₁ (𝟙 a) ◁ (leftUnitor a).unit.inv ▷ tensorHom c₁ (𝟙 a) ⊗≫
        (tensorHom₂ i.inv (𝟙 (𝟙 a)) ▷ tensorHom c₁ (𝟙 a) ≫
          tensorHom e (𝟙 a) ◁ tensorHom₂ j.inv (𝟙 (𝟙 a)) ≫ (compTensorRight e c a).hom) ≫
            tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫ (tensorId (tensorObj a b) a).hom := by
        rw [← whisker_exchange]; dsimp only [compTensorRight, Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = _ := by
        rw [n, leftSaddle, h, split]; dsimp only [compTensorRight, Iso.trans_hom, Iso.symm_hom]
        bicategory

/-- The saddle on the right of a strand is natural in the turned elbows. -/
theorem rightSaddleInv_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e' ≅ e'₁) (j : c' ≅ c'₁)
    (h : d₁.saddle'.inv = d.saddle'.inv ≫ i.hom ▷ c' ≫ e'₁ ◁ j.hom) :
    d₁.rightSaddleInv = d.rightSaddleInv ≫
      (whiskerLeftIso (associator a b a).hom (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) i)
          (rightUnitor a).inv)).hom ▷ unfoldRight c' ≫
        foldRight e'₁ ◁ (whiskerLeftIso (rightUnitor a).hom (whiskerRightIso
          (tensorIso (Iso.refl (𝟙 a)) j) (associator a b a).inv)).hom := by
  have n₁ : (compTensorLeft a e' c').inv ≫
      tensorHom₂ (𝟙 (𝟙 a)) i.hom ▷ tensorHom (𝟙 a) c' =
      tensorHom₂ (𝟙 (𝟙 a)) (i.hom ▷ c') ≫ (compTensorLeft a e'₁ c').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomFunctor.compTensorLeft_natural_left a i.hom c'
  have n₂ : (compTensorLeft a e'₁ c').inv ≫
      tensorHom (𝟙 a) e'₁ ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom =
      tensorHom₂ (𝟙 (𝟙 a)) (e'₁ ◁ j.hom) ≫ (compTensorLeft a e'₁ c'₁).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomFunctor.compTensorLeft_natural_right a e'₁ j.hom
  have split : tensorHom₂ (𝟙 (𝟙 a)) (d.saddle'.inv ≫ i.hom ▷ c' ≫ e'₁ ◁ j.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (i.hom ▷ c') ≫
        tensorHom₂ (𝟙 (𝟙 a)) (e'₁ ◁ j.hom) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, Category.comp_id,
      Category.comp_id]
  let α := (associator a b a).hom
  let α' := (associator a b a).inv
  let r := (rightUnitor a).hom
  let r' := (rightUnitor a).inv
  symm
  calc _ = (associator a b a).unit.hom ⊗≫
        α ◁ ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
          (compTensorLeft a e' c').inv) ▷ α' ⊗≫
        α ◁ (tensorHom (𝟙 a) e' ◁ (rightUnitor a).counit.inv ≫
          tensorHom₂ (𝟙 (𝟙 a)) i.hom ▷ (r' ≫ r)) ▷ (tensorHom (𝟙 a) c' ≫ α') ⊗≫
        (α ≫ tensorHom (𝟙 a) e'₁ ≫ r' ≫ r) ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom ▷ α' ⊗≫ 𝟙 _ := by
        dsimp only [rightSaddleInv, compTensorLeft, Iso.trans_inv, Iso.symm_inv, whiskerRightIso,
          whiskerLeftIso, α, α', r, r']
        bicategory
    _ = (associator a b a).unit.hom ⊗≫
        α ◁ ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
          (compTensorLeft a e' c').inv ≫
            tensorHom₂ (𝟙 (𝟙 a)) i.hom ▷ tensorHom (𝟙 a) c') ▷ α' ⊗≫
        α ◁ (tensorHom (𝟙 a) e'₁ ◁ ((rightUnitor a).counit.inv ▷ tensorHom (𝟙 a) c' ≫
          (r' ≫ r) ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom)) ▷ α' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp only [compTensorLeft, Iso.trans_inv, Iso.symm_inv]; bicategory
    _ = (associator a b a).unit.hom ⊗≫
        α ◁ ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
          tensorHom₂ (𝟙 (𝟙 a)) (i.hom ▷ c') ≫ ((compTensorLeft a e'₁ c').inv ≫
            tensorHom (𝟙 a) e'₁ ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom)) ▷ α' ⊗≫
        (α ≫ tensorHom (𝟙 a) e'₁) ◁ (rightUnitor a).counit.inv ▷
          (tensorHom (𝟙 a) c'₁ ≫ α') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, n₁]
        dsimp only [compTensorLeft, Iso.trans_inv, Iso.symm_inv, α, α', r, r']; bicategory
    _ = _ := by
        rw [n₂, rightSaddleInv, h, split]
        dsimp only [compTensorLeft, Iso.trans_inv, Iso.symm_inv, α, α', r, r']; bicategory

/-- The flip from the fold on the left to the fold on the right transfers along isomorphisms of
the elbows. -/
theorem flip_of_congr (d : ElbowCells a b e c e' c') (d₁ : ElbowCells a b e₁ c₁ e'₁ c'₁)
    (i : e ≅ e₁) (j : c ≅ c₁) (i' : e' ≅ e'₁) (j' : c' ≅ c'₁)
    (hS : d₁.saddle.hom = (i.inv ▷ c₁ ≫ e ◁ j.inv) ≫ d.saddle.hom)
    (hS' : d₁.saddle'.inv = d.saddle'.inv ≫ i'.hom ▷ c' ≫ e'₁ ◁ j'.hom)
    (hP : d₁.cuspFst.hom = (zigzagFstCongr i j').inv ≫ d.cuspFst.hom)
    (hQ : d₁.cuspFst'.inv = d.cuspFst'.inv ≫ (zigzagSndCongr i' j).hom)
    (h : d.flipCuspSaddle = d.flipSaddleCusp) : d₁.flipCuspSaddle = d₁.flipSaddleCusp := by
  let I := whiskerRightIso (tensorIso i (Iso.refl (𝟙 a))) (leftUnitor a).hom
  let J := whiskerLeftIso (leftUnitor a).inv (tensorIso j (Iso.refl (𝟙 a)))
  let I' := whiskerLeftIso (associator a b a).hom
    (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) i') (rightUnitor a).inv)
  let J' := whiskerLeftIso (rightUnitor a).hom
    (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) j') (associator a b a).inv)
  have eq₁ : (d.cuspFst'.inv ⊗≫ 𝟙 (unfoldLeft c ≫ foldRight e')) ≫
      J.hom ▷ foldRight e' ≫ unfoldLeft c₁ ◁ I'.hom =
      d₁.cuspFst'.inv ⊗≫ 𝟙 (unfoldLeft c₁ ≫ foldRight e'₁) := by
    rw [hQ]
    simp only [J, I', zigzagSndCongr, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have eq₂ : (unfoldRight c'₁ ◁ I.inv ≫ J'.inv ▷ foldLeft e) ≫
      (𝟙 (unfoldRight c' ≫ foldLeft e) ⊗≫ d.cuspFst.hom) =
      𝟙 (unfoldRight c'₁ ≫ foldLeft e₁) ⊗≫ d₁.cuspFst.hom := by
    rw [hP]
    simp only [J', I, zigzagFstCongr, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have key := flip_congr (S := d.leftSaddle) (Ti := d.rightSaddleInv)
    (p := 𝟙 (unfoldRight c' ≫ foldLeft e) ⊗≫ d.cuspFst.hom)
    (qi := d.cuspFst'.inv ⊗≫ 𝟙 (unfoldLeft c ≫ foldRight e')) I J I' J' (by
      calc _ = d.flipCuspSaddle := by
            dsimp only [flipCuspSaddle, leftSaddle, rightSaddleInv, compTensorRight,
              compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := h
        _ = _ := by
          dsimp only [flipSaddleCusp, leftSaddle, rightSaddleInv, compTensorRight,
            compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
          bicategory)
  rw [eq₁, eq₂, ← leftSaddle_congr d d₁ i j hS, ← rightSaddleInv_congr d d₁ i' j' hS'] at key
  refine Eq.trans ?_ (key.trans ?_) <;>
    (dsimp only [flipCuspSaddle, flipSaddleCusp, leftSaddle, rightSaddleInv, compTensorRight,
        compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

end ElbowCells

end Canon.Bord2
