/-
Cells on identities acting at the ends of the cells of a monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Loops at the ends of a 1-cell

A 2-cell of an identity 1-cell, a loop, acts on every 1-cell out of its object and on every
1-cell into it, naturally in the 1-cell.  A loop therefore commutes with every 2-cell, which is
what makes a twist of an input or of the output of a composite of multiplications central.  Here
the two actions are compared with composition, with the tensor product and with the equivalences
`a` and `b` of a monoidal bicategory, through which the loops of the factors travel.

## Main definitions

* `BordismPresentation.Planar.inLoop`, `BordismPresentation.Planar.outLoop`: the two actions.
* `BordismPresentation.Planar.pairLoop`: the loop of a tensor product made of two loops.

## Main results

* `BordismPresentation.Planar.inLoop_natural`, `BordismPresentation.Planar.outLoop_natural`.
* `BordismPresentation.Planar.tensorMap₂_inLoop`, `BordismPresentation.Planar.tensorMap₂_outLoop`.
* `BordismPresentation.Planar.inLoop_assocApp`, `BordismPresentation.Planar.inLoop_bApp`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B]

section Plain

variable {X Y Z : B}

/-- A loop at the source of a 1-cell, as a 2-cell of the 1-cell. -/
def inLoop (x : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ Y) : f ⟶ f :=
  (λ_ f).inv ≫ x ▷ f ≫ (λ_ f).hom

/-- A loop at the target of a 1-cell, as a 2-cell of the 1-cell. -/
def outLoop (f : X ⟶ Y) (y : 𝟙 Y ⟶ 𝟙 Y) : f ⟶ f :=
  (ρ_ f).inv ≫ f ◁ y ≫ (ρ_ f).hom

theorem inLoop_id (f : X ⟶ Y) : inLoop (𝟙 (𝟙 X)) f = 𝟙 f := by simp [inLoop]

theorem outLoop_id (f : X ⟶ Y) : outLoop f (𝟙 (𝟙 Y)) = 𝟙 f := by simp [outLoop]

theorem inLoop_comp (x x' : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ Y) :
    inLoop (x ≫ x') f = inLoop x f ≫ inLoop x' f := by
  simp [inLoop]

theorem outLoop_comp (f : X ⟶ Y) (y y' : 𝟙 Y ⟶ 𝟙 Y) :
    outLoop f (y ≫ y') = outLoop f y ≫ outLoop f y' := by
  simp [outLoop]

/-- A loop at the source commutes with every 2-cell. -/
@[reassoc]
theorem inLoop_natural (x : 𝟙 X ⟶ 𝟙 X) {f g : X ⟶ Y} (η : f ⟶ g) :
    inLoop x f ≫ η = η ≫ inLoop x g := by
  simp only [inLoop, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- A loop at the target commutes with every 2-cell. -/
@[reassoc]
theorem outLoop_natural {f g : X ⟶ Y} (η : f ⟶ g) (y : 𝟙 Y ⟶ 𝟙 Y) :
    outLoop f y ≫ η = η ≫ outLoop g y := by
  simp only [outLoop, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- A loop at the source of a composite acts on the first factor. -/
theorem inLoop_comp₁ (x : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    inLoop x (f ≫ g) = inLoop x f ▷ g := by
  simp only [inLoop]
  bicategory

/-- A loop at the target of a composite acts on the second factor. -/
theorem outLoop_comp₂ (f : X ⟶ Y) (g : Y ⟶ Z) (z : 𝟙 Z ⟶ 𝟙 Z) :
    outLoop (f ≫ g) z = f ◁ outLoop g z := by
  simp only [outLoop]
  bicategory

/-- A loop between two 1-cells acts on either of them. -/
theorem outLoop_whiskerRight (f : X ⟶ Y) (y : 𝟙 Y ⟶ 𝟙 Y) (g : Y ⟶ Z) :
    outLoop f y ▷ g = f ◁ inLoop y g := by
  simp only [inLoop, outLoop]
  bicategory

/-- On an identity 1-cell the two actions agree. -/
theorem outLoop_one (x : 𝟙 X ⟶ 𝟙 X) : outLoop (𝟙 X) x = inLoop x (𝟙 X) := by
  simp [inLoop, outLoop, id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal]

/-- A square between identities up to isomorphism carries loops. -/
theorem inLoop_eq_outLoop_of_square {F : X ⟶ X} {G : Y ⟶ Y} (t : X ⟶ Y) (i : F ≅ 𝟙 X)
    (j : G ≅ 𝟙 Y) (N : F ≫ t ≅ t ≫ G)
    (hi : N.hom ≫ t ◁ j.hom = i.hom ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv) {a : F ⟶ F} {b : G ⟶ G}
    (hn : a ▷ t ≫ N.hom = N.hom ≫ t ◁ b) :
    inLoop (i.inv ≫ a ≫ i.hom) t = outLoop t (j.inv ≫ b ≫ j.hom) := by
  have hi' : (λ_ t).inv ≫ i.inv ▷ t ≫ N.hom = (ρ_ t).inv ≫ t ◁ j.inv := by
    rw [← cancel_mono (t ◁ j.hom)]
    simp only [Category.assoc, hi, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
  have hi'' : i.hom ▷ t ≫ (λ_ t).hom = N.hom ≫ t ◁ j.hom ≫ (ρ_ t).hom := by
    rw [reassoc_of% hi]; simp
  simp only [inLoop, outLoop, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hi'', reassoc_of% hn, reassoc_of% hi']

end Plain

section Tensor

variable (S : TensorAssociator B) {X X' Y Y' Z : B}

/-- The loop of `X ⊗ Y` made of two loops, through `1 ⊗ 1 ≅ 1`. -/
def pairLoop (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) :
    𝟙 (S.tensorObj X Y) ⟶ 𝟙 (S.tensorObj X Y) :=
  (S.tensorIdIso X Y).inv ≫ tensorMap₂ S.tensor x y ≫ (S.tensorIdIso X Y).hom

theorem pairLoop_id : pairLoop S (𝟙 (𝟙 X)) (𝟙 (𝟙 Y)) = 𝟙 _ := by
  simp [pairLoop, tensorMap₂_id]

theorem pairLoop_comp (x x' : 𝟙 X ⟶ 𝟙 X) (y y' : 𝟙 Y ⟶ 𝟙 Y) :
    pairLoop S (x ≫ x') (y ≫ y') = pairLoop S x y ≫ pairLoop S x' y' := by
  simp [pairLoop, tensorMap₂_comp]

/-- The left unitors of two 1-cells, tensored. -/
theorem tensorMap₂_leftUnitor_inv (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap₂ S.tensor (λ_ f).inv (λ_ g).inv =
      (λ_ (S.tensorHom f g)).inv ≫ (S.tensorIdIso X Y).inv ▷ S.tensorHom f g ≫
        (tensorator S.tensor (𝟙 X) f (𝟙 Y) g).hom := by
  have h := tensorMap₂_comp S.tensor (λ_ f).inv (λ_ f).hom (λ_ g).inv (λ_ g).hom
  rw [Iso.inv_hom_id, Iso.inv_hom_id, tensorMap₂_id, tensorMap₂_leftUnitor] at h
  rw [← cancel_mono ((tensorator S.tensor (𝟙 X) f (𝟙 Y) g).inv ≫
    (S.tensor.mapId (X, Y)).hom ▷ S.tensorHom f g ≫ (λ_ (S.tensorHom f g)).hom)]
  refine h.symm.trans ?_
  simp only [TensorAssociator.tensorIdIso, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

/-- The right unitors of two 1-cells, tensored. -/
theorem tensorMap₂_rightUnitor_inv (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap₂ S.tensor (ρ_ f).inv (ρ_ g).inv =
      (ρ_ (S.tensorHom f g)).inv ≫ S.tensorHom f g ◁ (S.tensorIdIso X' Y').inv ≫
        (tensorator S.tensor f (𝟙 X') g (𝟙 Y')).hom := by
  have h := tensorMap₂_comp S.tensor (ρ_ f).inv (ρ_ f).hom (ρ_ g).inv (ρ_ g).hom
  rw [Iso.inv_hom_id, Iso.inv_hom_id, tensorMap₂_id, tensorMap₂_rightUnitor] at h
  rw [← cancel_mono ((tensorator S.tensor f (𝟙 X') g (𝟙 Y')).inv ≫
    S.tensorHom f g ◁ (S.tensor.mapId (X', Y')).hom ≫ (ρ_ (S.tensorHom f g)).hom)]
  refine h.symm.trans ?_
  simp only [TensorAssociator.tensorIdIso, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

/-- Loops at the sources of two 1-cells, tensored. -/
theorem tensorMap₂_inLoop (x : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ X') (y : 𝟙 Y ⟶ 𝟙 Y) (g : Y ⟶ Y') :
    tensorMap₂ S.tensor (inLoop x f) (inLoop y g) =
      inLoop (pairLoop S x y) (S.tensorHom f g) := by
  simp only [inLoop, pairLoop, tensorMap₂_comp, tensorMap₂_whiskerRight,
    tensorMap₂_leftUnitor, tensorMap₂_leftUnitor_inv, TensorAssociator.tensorIdIso,
    Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- Loops at the targets of two 1-cells, tensored. -/
theorem tensorMap₂_outLoop (f : X ⟶ X') (x : 𝟙 X' ⟶ 𝟙 X') (g : Y ⟶ Y') (y : 𝟙 Y' ⟶ 𝟙 Y') :
    tensorMap₂ S.tensor (outLoop f x) (outLoop g y) =
      outLoop (S.tensorHom f g) (pairLoop S x y) := by
  simp only [outLoop, pairLoop, tensorMap₂_comp, tensorMap₂_whiskerLeft,
    tensorMap₂_rightUnitor, tensorMap₂_rightUnitor_inv, TensorAssociator.tensorIdIso,
    Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc]

/-- A loop of the first factor, on a 1-cell tensored with an identity. -/
theorem tensorMap₂_inLoop_left (x : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ X') :
    tensorMap₂ S.tensor (inLoop x f) (𝟙 (𝟙 Z)) =
      inLoop (pairLoop S x (𝟙 (𝟙 Z))) (S.tensorHom f (𝟙 Z)) := by
  conv_lhs => rw [← inLoop_id (𝟙 Z)]
  rw [tensorMap₂_inLoop]

/-- A loop of the second factor, on a 1-cell tensored with an identity. -/
theorem tensorMap₂_inLoop_right (x : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ X') :
    tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (inLoop x f) =
      inLoop (pairLoop S (𝟙 (𝟙 Z)) x) (S.tensorHom (𝟙 Z) f) := by
  conv_lhs => rw [← inLoop_id (𝟙 Z)]
  rw [tensorMap₂_inLoop]

/-- A loop after a 1-cell tensored with an identity, on the first factor. -/
theorem tensorMap₂_outLoop_left (f : X ⟶ X') (x : 𝟙 X' ⟶ 𝟙 X') :
    tensorMap₂ S.tensor (outLoop f x) (𝟙 (𝟙 Z)) =
      outLoop (S.tensorHom f (𝟙 Z)) (pairLoop S x (𝟙 (𝟙 Z))) := by
  conv_lhs => rw [← outLoop_id (𝟙 Z)]
  rw [tensorMap₂_outLoop]

/-- A loop after a 1-cell tensored with an identity, on the second factor. -/
theorem tensorMap₂_outLoop_right (f : X ⟶ X') (x : 𝟙 X' ⟶ 𝟙 X') :
    tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (outLoop f x) =
      outLoop (S.tensorHom (𝟙 Z) f) (pairLoop S (𝟙 (𝟙 Z)) x) := by
  conv_lhs => rw [← outLoop_id (𝟙 Z)]
  rw [tensorMap₂_outLoop]

/-- The loop of `X ⊗ Y` acting on the second factor, as a loop after `f ⊗ 1`. -/
theorem outLoop_tensor_second (f : X ⟶ X') (y : 𝟙 Y ⟶ 𝟙 Y) :
    outLoop (S.tensorHom f (𝟙 Y)) (pairLoop S (𝟙 (𝟙 X')) y) =
      inLoop (pairLoop S (𝟙 (𝟙 X)) y) (S.tensorHom f (𝟙 Y)) := by
  rw [← tensorMap₂_inLoop, ← tensorMap₂_outLoop, outLoop_id, inLoop_id, outLoop_one]

/-- The loop of `X ⊗ Y` acting on the first factor, as a loop after `1 ⊗ g`. -/
theorem outLoop_tensor_first (x : 𝟙 X ⟶ 𝟙 X) (g : Y ⟶ Y') :
    outLoop (S.tensorHom (𝟙 X) g) (pairLoop S x (𝟙 (𝟙 Y'))) =
      inLoop (pairLoop S x (𝟙 (𝟙 Y))) (S.tensorHom (𝟙 X) g) := by
  rw [← tensorMap₂_inLoop, ← tensorMap₂_outLoop, outLoop_id, inLoop_id, outLoop_one]

/-- Loops of three factors pass through the associativity equivalence. -/
theorem inLoop_assocApp (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) (z : 𝟙 Z ⟶ 𝟙 Z) :
    inLoop (pairLoop S (pairLoop S x y) z) (S.assocApp X Y Z) =
      outLoop (S.assocApp X Y Z) (pairLoop S x (pairLoop S y z)) := by
  have hn := S.associator.hom.naturality_naturality (a := ((X, Y), Z)) (b := ((X, Y), Z))
    (f := (𝟙 X ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) (g := (𝟙 X ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) ((x ×ₘ y) ×ₘ z)
  have hi := S.associator.hom.naturality_id ((X, Y), Z)
  refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (S.assocApp X Y Z)
    ((tensorLeftAssoc S.tensor).mapId ((X, Y), Z)) ((tensorRightAssoc S.tensor).mapId ((X, Y), Z))
    (S.associator.hom.naturality ((𝟙 X ×ₘ 𝟙 Y) ×ₘ 𝟙 Z)) hi hn).trans ?_)
  · congr 1
    change _ = ((S.tensor.mapId (S.tensorObj X Y, Z)).inv ≫
      tensorMap₂ S.tensor (S.tensor.mapId (X, Y)).inv (𝟙 (𝟙 Z))) ≫
      tensorMap₂ S.tensor (tensorMap₂ S.tensor x y) z ≫
      tensorMap₂ S.tensor (S.tensor.mapId (X, Y)).hom (𝟙 (𝟙 Z)) ≫
      (S.tensor.mapId (S.tensorObj X Y, Z)).hom
    simp only [pairLoop, TensorAssociator.tensorIdIso, Category.assoc]
    conv_lhs => rw [show z = 𝟙 (𝟙 Z) ≫ z ≫ 𝟙 (𝟙 Z) by simp]
    simp only [tensorMap₂_comp, Category.assoc]
  · congr 1
    change (((S.tensor.mapId (X, S.tensorObj Y Z)).inv ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) (S.tensor.mapId (Y, Z)).inv) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) (tensorMap₂ S.tensor (𝟙 (𝟙 Y)) (𝟙 (𝟙 Z)))) ≫
      tensorMap₂ S.tensor x (tensorMap₂ S.tensor y z) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) (tensorMap₂ S.tensor (𝟙 (𝟙 Y)) (𝟙 (𝟙 Z))) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) (S.tensor.mapId (Y, Z)).hom ≫
      (S.tensor.mapId (X, S.tensorObj Y Z)).hom = _
    rw [tensorMap₂_id S.tensor (𝟙 Y) (𝟙 Z)]
    simp only [pairLoop, TensorAssociator.tensorIdIso, ← Category.assoc]
    simp only [Category.assoc (f := (S.tensor.mapId (X, S.tensorObj Y Z)).inv), ← tensorMap₂_comp,
      Category.id_comp, Category.comp_id]
    simp

/-- Loops of two factors pass through a braiding, changing places. -/
theorem inLoop_bApp (β : Braiding S) (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) :
    inLoop (pairLoop S x y) (β.bApp X Y) = outLoop (β.bApp X Y) (pairLoop S y x) := by
  have hn := β.hom.naturality_naturality (a := (X, Y)) (b := (X, Y))
    (f := 𝟙 X ×ₘ 𝟙 Y) (g := 𝟙 X ×ₘ 𝟙 Y) (x ×ₘ y)
  have hi := β.hom.naturality_id (X, Y)
  refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (β.bApp X Y)
    (S.tensor.mapId (X, Y))
    ((((Bicategory.Prod.swap B B).toPseudofunctor).comp S.tensor).mapId (X, Y))
    (β.hom.naturality (𝟙 X ×ₘ 𝟙 Y)) hi hn).trans ?_)
  · rfl
  · congr 1
    change ((S.tensor.mapId (Y, X)).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 Y)) (𝟙 (𝟙 X))) ≫
      tensorMap₂ S.tensor y x ≫ tensorMap₂ S.tensor (𝟙 (𝟙 Y)) (𝟙 (𝟙 X)) ≫
      (S.tensor.mapId (Y, X)).hom = _
    rw [tensorMap₂_id S.tensor (𝟙 Y) (𝟙 X)]
    simp [pairLoop, TensorAssociator.tensorIdIso]

end Tensor

end BordismPresentation.Planar
