import Canon.Lemmas.Autonomous.ListTensorCongr

/-!
# A morphism at one letter of a list tensor product

`Autonomous.letterMap o l φ r` is a single morphism `φ : o x ⟶ o y` at one letter of a list
tensor product, between the passive letters `l` on the left and `r` on the right; it is the
morphism `φ` whiskered by the tensor products of `l` and of `r`, between the comparison
isomorphisms of the concatenations (`letterMap_eq`). Two such morphisms for lists with the same
objects are heterogeneously equal when the morphisms at the letter are (`letterMap_heq`).
Whiskering such a morphism by the product of a further list of passive letters on the left gives
the morphism at the same letter of the concatenated list
(`whiskerLeft_letterMap_comp_appIso_inv`).
-/

universe v u w w'

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D]

section LetterMap

variable (o : L → D)

/-- A morphism `φ : o x ⟶ o y` at one letter of a list tensor product, between the passive
letters `l` on its left and `r` on its right. -/
def letterMap : (l : List L) → {x y : L} → (o x ⟶ o y) → (r : List L) →
    (listObj o (l ++ x :: r) ⟶ listObj o (l ++ y :: r))
  | [], _, _, φ, r => φ ▷ listObj o r
  | z :: l, _, _, φ, r => o z ◁ letterMap l φ r

/-- A morphism at one letter of a list tensor product is the morphism whiskered by the tensor
products of the passive letters, between the comparison isomorphisms of the concatenations. -/
theorem letterMap_eq (l : List L) {x y : L} (φ : o x ⟶ o y) (r : List L) :
    letterMap o l φ r = (appIso o l (x :: r)).hom ≫
      listObj o l ◁ (φ ▷ listObj o r) ≫ (appIso o l (y :: r)).inv := by
  induction l with
  | nil =>
    change φ ▷ listObj o r = (λ_ _).inv ≫ 𝟙_ D ◁ (φ ▷ listObj o r) ≫ (λ_ _).hom
    simp
  | cons z l ih =>
    change o z ◁ letterMap o l φ r = (o z ◁ (appIso o l (x :: r)).hom ≫ (α_ _ _ _).inv) ≫
      (o z ⊗ listObj o l) ◁ (φ ▷ listObj o r) ≫
        ((α_ _ _ _).hom ≫ o z ◁ (appIso o l (y :: r)).inv)
    rw [ih]
    simp

/-- A morphism at one letter behind a list of passive letters: whiskering by the product of the
list, between the comparison isomorphisms of the concatenations, is the morphism at that letter
of the concatenated list. -/
theorem whiskerLeft_letterMap_comp_appIso_inv (a l : List L) {x y : L} (φ : o x ⟶ o y)
    (r : List L) :
    listObj o a ◁ letterMap o l φ r ≫ (appIso o a (l ++ y :: r)).inv =
      (appIso o a (l ++ x :: r)).inv ≫ (castIso o (List.append_assoc a l (x :: r)).symm).hom ≫
        letterMap o (a ++ l) φ r ≫ (castIso o (List.append_assoc a l (y :: r))).hom := by
  induction a with
  | nil =>
    change 𝟙_ D ◁ letterMap o l φ r ≫ (λ_ _).hom =
      (λ_ _).hom ≫ 𝟙 _ ≫ letterMap o l φ r ≫ 𝟙 _
    simp
  | cons z a ih =>
    have h1 : (castIso o (List.append_assoc (z :: a) l (x :: r)).symm).hom =
        o z ◁ (castIso o (List.append_assoc a l (x :: r)).symm).hom :=
      castIso_cons' o z _
    have h2 : (castIso o (List.append_assoc (z :: a) l (y :: r))).hom =
        o z ◁ (castIso o (List.append_assoc a l (y :: r))).hom :=
      castIso_cons' o z _
    rw [h1, h2]
    change (o z ⊗ listObj o a) ◁ letterMap o l φ r ≫
        ((α_ _ _ _).hom ≫ o z ◁ (appIso o a (l ++ y :: r)).inv) =
      ((α_ _ _ _).hom ≫ o z ◁ (appIso o a (l ++ x :: r)).inv) ≫
        o z ◁ (castIso o (List.append_assoc a l (x :: r)).symm).hom ≫
          o z ◁ letterMap o (a ++ l) φ r ≫
            o z ◁ (castIso o (List.append_assoc a l (y :: r))).hom
    rw [MonoidalCategory.tensor_whiskerLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ih]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end LetterMap

/-- Morphisms at one letter of two list tensor products with the same objects, which are
heterogeneously equal, give heterogeneously equal morphisms of the list tensor products. -/
theorem letterMap_heq {L' : Type w'} {o : L → D} {o' : L' → D} {l r : List L}
    {l' r' : List L'} (hl : l.map o = l'.map o') (hr : r.map o = r'.map o') {x y : L}
    {x' y' : L'} (hx : o x = o' x') (hy : o y = o' y') {φ : o x ⟶ o y} {φ' : o' x' ⟶ o' y'}
    (h : HEq φ φ') : HEq (letterMap o l φ r) (letterMap o' l' φ' r') := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact whiskerRight_heq hx hy (listObj_eq_of_map_eq hr) h
    | cons z' l' => simp at hl
  | cons z l ih =>
    cases l' with
    | nil => simp at hl
    | cons z' l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at hl
      have e₁ : listObj o (l ++ x :: r) = listObj o' (l' ++ x' :: r') :=
        listObj_eq_of_map_eq (by
          rw [List.map_append, List.map_append, List.map_cons, List.map_cons, hl.2, hx, hr])
      have e₂ : listObj o (l ++ y :: r) = listObj o' (l' ++ y' :: r') :=
        listObj_eq_of_map_eq (by
          rw [List.map_append, List.map_append, List.map_cons, List.map_cons, hl.2, hy, hr])
      exact whiskerLeft_heq hl.1 e₁ e₂ (ih hl.2)

end Autonomous
