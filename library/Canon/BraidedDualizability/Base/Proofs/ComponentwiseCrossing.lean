import Canon.BraidedDualizability.Base.Proofs.Crossing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Componentwise

/-!
# Comparisons of two actions on componentwise products of bimodule categories

Let pairs act componentwise on the values of `box : M × N ⥤ Z`, from both sides and compatibly
with the middle associators. A comparison of the two actions on `Z` is componentwise when on the
values of `box` it is, through comparisons of the acting objects, a pair of comparisons.

* `BraidedDualizability.Crossing.IsComponentwise`: this condition.
* `BraidedDualizability.Crossing.IsComponentwise.tensor`: it passes to tensor products.
-/

namespace BraidedDualizability.Crossing

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat.BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {C' : Type u} [Category.{v} C']
  [MonoidalCategory C'] {P : Type u} [Category.{v} P] [MonoidalCategory P]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] {D' : Type u} [Category.{v} D']
  [MonoidalCategory D'] {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]
  {N : Type u} [Category.{v} N] [MonoidalLeftAction C' N] [MonoidalRightAction D' N]
  [TensorCat.BimoduleCategory C' D' N]
  {Z : Type u} [Category.{v} Z] [MonoidalLeftAction P Z] [MonoidalRightAction Q Z]
  [TensorCat.BimoduleCategory P Q Z]
  {bc : C × C' ⥤ P} [bc.Monoidal] {bd : D × D' ⥤ Q} [bd.Monoidal] {box : M × N ⥤ Z}
  (L : Canon.ComponentwiseLeft bc box) (R : Canon.ComponentwiseRight bd box)

/-- The family `e` at the acting objects `a` and `b` is, through `i` and `j`, the pair of the
families `f` and `f'` on the values of `box`. -/
def IsComponentwise {p : C × C'} {q : D × D'} {a : P} {b : Q} (i : bc.obj p ⟶ a)
    (j : bd.obj q ⟶ b) (f : ∀ m : M, p.1 ⊙ₗ m ≅ m ⊙ᵣ q.1) (f' : ∀ n : N, p.2 ⊙ₗ n ≅ n ⊙ᵣ q.2)
    (e : ∀ z : Z, a ⊙ₗ z ≅ z ⊙ᵣ b) : Prop :=
  ∀ (m : M) (n : N), (i ⊵ₗ box.obj (m, n)) ≫ (e (box.obj (m, n))).hom =
    (L.iso p m n).hom ≫ box.map ((f m).hom ×ₘ (f' n).hom) ≫ (R.iso m n q).inv ≫
      (box.obj (m, n) ⊴ᵣ j)

namespace IsComponentwise

variable {L R} {p p' : C × C'} {q q' : D × D'} {a a' : P} {b b' : Q} {i : bc.obj p ⟶ a}
  {j : bd.obj q ⟶ b} {f : ∀ m : M, p.1 ⊙ₗ m ≅ m ⊙ᵣ q.1} {f' : ∀ n : N, p.2 ⊙ₗ n ≅ n ⊙ᵣ q.2}
  {e : ∀ z : Z, a ⊙ₗ z ≅ z ⊙ᵣ b}

omit [TensorCat.BimoduleCategory C D M] [TensorCat.BimoduleCategory C' D' N]
  [TensorCat.BimoduleCategory P Q Z] in
/-- Morphisms that carry the comparison to another one are absorbed by the two maps. -/
theorem comp_intertwines (h : IsComponentwise L R i j f f' e) {s : a ⟶ a'} {t : b ⟶ b'}
    {e' : ∀ z : Z, a' ⊙ₗ z ≅ z ⊙ᵣ b'} (h' : Intertwines s t e e') :
    IsComponentwise L R (i ≫ s) (j ≫ t) f f' e' := by
  intro m n
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h' _, reassoc_of% (h m n),
    MonoidalRightAction.actionHomRight_comp]

omit [TensorCat.BimoduleCategory C D M] [TensorCat.BimoduleCategory C' D' N]
  [TensorCat.BimoduleCategory P Q Z] in
/-- Pairs of morphisms that carry pairs of families to the given one are absorbed. -/
theorem of_intertwines (h : IsComponentwise L R i j f f' e) {g : p' ⟶ p} {g' : q' ⟶ q}
    {f₁ : ∀ m : M, p'.1 ⊙ₗ m ≅ m ⊙ᵣ q'.1} {f₁' : ∀ n : N, p'.2 ⊙ₗ n ≅ n ⊙ᵣ q'.2}
    (h₁ : Intertwines g.1 g'.1 f₁ f) (h₂ : Intertwines g.2 g'.2 f₁' f') :
    IsComponentwise L R (bc.map g ≫ i) (bd.map g' ≫ j) f₁ f₁' e := by
  intro m n
  have hn : box.map ((m ⊴ᵣ g'.1) ×ₘ (n ⊴ᵣ g'.2)) ≫ (R.iso m n q).inv =
      (R.iso m n q').inv ≫ box.obj (m, n) ⊴ᵣ bd.map g' := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, R.naturality_right]
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h m n, L.naturality_left_assoc,
    MonoidalRightAction.actionHomRight_comp, ← reassoc_of% hn, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, prod_comp, prod_comp, h₁ m, h₂ n]

/-- The condition passes to tensor products, for componentwise middle associators. -/
theorem tensor
    (hLR : ∀ p m n q, (L.iso p m n).hom ⊵ᵣ bd.obj q ≫ (R.iso _ _ q).hom ≫
        box.map ((middleAssocIso p.1 m q.1).hom ×ₘ (middleAssocIso p.2 n q.2).hom) =
      (middleAssocIso (bc.obj p) (box.obj (m, n)) (bd.obj q)).hom ≫
        bc.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom)
    (h : IsComponentwise L R i j f f' e) {i' : bc.obj p' ⟶ a'} {j' : bd.obj q' ⟶ b'}
    {g : ∀ m : M, p'.1 ⊙ₗ m ≅ m ⊙ᵣ q'.1} {g' : ∀ n : N, p'.2 ⊙ₗ n ≅ n ⊙ᵣ q'.2}
    {e' : ∀ z : Z, a' ⊙ₗ z ≅ z ⊙ᵣ b'} (h' : IsComponentwise L R i' j' g g' e') :
    IsComponentwise L R (δ bc p p' ≫ (i ⊗ₘ i')) (δ bd q q' ≫ (j ⊗ₘ j')) (Crossing.tensor f g)
      (Crossing.tensor f' g') (Crossing.tensor e e') := by
  intro m n
  have h₁ : (i ⊗ₘ i') ⊵ₗ box.obj (m, n) ≫ (Crossing.tensor e e' (box.obj (m, n))).hom =
      (αₗ _ _ _).hom ≫ bc.obj p ⊴ₗ (i' ⊵ₗ box.obj (m, n) ≫ (e' _).hom) ≫
        (middleAssocIso (bc.obj p) (box.obj (m, n)) b').inv ≫
          (i ⊵ₗ box.obj (m, n) ≫ (e _).hom) ⊵ᵣ b' ≫ (αᵣ _ _ _).inv := by
    rw [tensor_hom]
    simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [← middle_inv_natural_left_assoc, MonoidalLeftAction.action_exchange_assoc]
    simp [MonoidalCategory.tensorHom_def']
  have hb : (αᵣ (box.obj (m, n)) (bd.obj q) (bd.obj q')).inv ≫
        box.obj (m, n) ⊴ᵣ (j ⊗ₘ j') =
      (box.obj (m, n) ⊴ᵣ j) ⊵ᵣ bd.obj q' ≫ (box.obj (m, n) ⊙ᵣ b) ⊴ᵣ j' ≫
        (αᵣ (box.obj (m, n)) b b').inv := by
    simp [MonoidalCategory.tensorHom_def]
  have hl : bc.obj p ⊴ₗ box.map ((g m).hom ×ₘ (g' n).hom) ≫ (L.iso p _ _).hom =
      (L.iso p _ _).hom ≫ box.map ((p.1 ⊴ₗ (g m).hom) ×ₘ (p.2 ⊴ₗ (g' n).hom)) :=
    L.naturality_right p (g m).hom (g' n).hom
  have hm : bc.obj p ⊴ₗ (R.iso m n q').inv ≫ (middleAssocIso (bc.obj p) _ (bd.obj q')).inv ≫
        (L.iso p m n).hom ⊵ᵣ bd.obj q' =
      (L.iso p _ _).hom ≫ box.map ((middleAssocIso p.1 m q'.1).inv ×ₘ
          (middleAssocIso p.2 n q'.2).inv) ≫ (R.iso _ _ q').inv := by
    have h₀ := hLR p m n q'
    have : IsIso (box.map ((middleAssocIso p.1 m q'.1).hom ×ₘ
        (middleAssocIso p.2 n q'.2).hom)) :=
      (box.mapIso (Iso.prod (middleAssocIso p.1 m q'.1) (middleAssocIso p.2 n q'.2))).isIso_hom
    rw [← cancel_mono (R.iso _ _ q').hom,
      ← cancel_mono (box.map ((middleAssocIso p.1 m q'.1).hom ×ₘ
        (middleAssocIso p.2 n q'.2).hom))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
    rw [h₀, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc]
    simp [← prod_id]
  have hr : box.map ((f m).hom ×ₘ (f' n).hom) ⊵ᵣ bd.obj q' =
      (R.iso _ _ q').hom ≫ box.map (((f m).hom ⊵ᵣ q'.1) ×ₘ ((f' n).hom ⊵ᵣ q'.2)) ≫
        (R.iso _ _ q').inv := by
    rw [← R.naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  have ha : (R.iso _ _ q').inv ≫ (R.iso m n q).inv ⊵ᵣ bd.obj q' ≫
        (αᵣ (box.obj (m, n)) (bd.obj q) (bd.obj q')).inv =
      box.map ((αᵣ m q.1 q'.1).inv ×ₘ (αᵣ n q.2 q'.2).inv) ≫ (R.iso m n (q ⊗ q')).inv ≫
        box.obj (m, n) ⊴ᵣ δ bd q q' := by
    have h₀ := R.assoc m n q q'
    rw [← cancel_mono (αᵣ (box.obj (m, n)) (bd.obj q) (bd.obj q')).hom,
      ← cancel_mono ((R.iso m n q).hom ⊵ᵣ bd.obj q'), ← cancel_mono (R.iso _ _ q').hom]
    simp only [Category.assoc]
    rw [← h₀]
    simp [← Functor.map_comp]
  have hj : ∀ {z z' : Z} (F : z ⟶ z'),
      z ⊴ᵣ j' ≫ F ⊵ᵣ b' = F ⊵ᵣ bd.obj q' ≫ z' ⊴ᵣ j' := fun F =>
    MonoidalRightAction.action_exchange F j'
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h₁, h' m n]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [middle_inv_natural_right_assoc]
  rw [h m n]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% (hj (L.iso p m n).hom),
    reassoc_of% (hj (box.map ((f m).hom ×ₘ (f' n).hom))),
    reassoc_of% (hj (R.iso m n q).inv), reassoc_of% hm, reassoc_of% hl, hr]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (hj (box.obj (m, n) ⊴ᵣ j)), ← hb, reassoc_of% ha,
    ← reassoc_of% (L.assoc p p' m n), ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, MonoidalRightAction.actionHomRight_comp]
  simp [tensor_hom]

end IsComponentwise

end BraidedDualizability.Crossing
