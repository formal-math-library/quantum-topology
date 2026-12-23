/-
Crossings of an object with a list tensor product in a braided monoidal category.
-/
import Canon.Lemmas.Autonomous.ListTensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# An object crossing a list tensor product

In a braided monoidal category an object crosses a tensor product of a list of objects one
factor at a time, and a morphism from the unit object into the tensor product of the list passes
freely through the crossing, whichever of the two crossings is taken.

* `Autonomous.listWhiskerLeft`: a morphism between list tensor products with a list of passive
  factors on its left.
* `Autonomous.crossMap`: the braiding or the inverse braiding of two objects.
* `Autonomous.passMap`: the first factor of a list tensor product crossing the factors of a list
  that follow it.
* `Autonomous.passMap_cons`: it crosses the factors one at a time.
* `Autonomous.insertMap`: a morphism from the unit object into the tensor product of a list, put
  in between two lists.
* `Autonomous.insertMap_comp_passMap`: a morphism from the unit put in behind the first factor,
  followed by the crossing, is the morphism put in before that factor.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-! ### Passive factors on the left -/

/-- A morphism between list tensor products, with the factors of a list on its left. -/
def listWhiskerLeft : (l : List L) → {a b : List L} → (listObj o a ⟶ listObj o b) →
    (listObj o (l ++ a) ⟶ listObj o (l ++ b))
  | [], _, _, f => f
  | x :: l, _, _, f => o x ◁ listWhiskerLeft l f

theorem listWhiskerLeft_cons (x : L) (l : List L) {a b : List L}
    (f : listObj o a ⟶ listObj o b) :
    listWhiskerLeft o (x :: l) f = o x ◁ listWhiskerLeft o l f := rfl

@[simp]
theorem listWhiskerLeft_id (l a : List L) :
    listWhiskerLeft o l (𝟙 (listObj o a)) = 𝟙 (listObj o (l ++ a)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [listWhiskerLeft_cons, ih]
    exact MonoidalCategory.whiskerLeft_id _ _

@[reassoc]
theorem listWhiskerLeft_comp (l : List L) {a b c : List L} (f : listObj o a ⟶ listObj o b)
    (g : listObj o b ⟶ listObj o c) :
    listWhiskerLeft o l (f ≫ g) = listWhiskerLeft o l f ≫ listWhiskerLeft o l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [listWhiskerLeft_cons, ih]
    exact MonoidalCategory.whiskerLeft_comp _ _ _

/-- Passive factors on the left are a left whiskering, between the comparisons of the products
of the concatenations. -/
theorem listWhiskerLeft_eq (l : List L) {a b : List L} (f : listObj o a ⟶ listObj o b) :
    listWhiskerLeft o l f = (appIso o l a).hom ≫ listObj o l ◁ f ≫ (appIso o l b).inv := by
  induction l with
  | nil =>
    change f = (λ_ _).inv ≫ 𝟙_ D ◁ f ≫ (λ_ _).hom
    simp
  | cons x l ih =>
    rw [listWhiskerLeft_cons, ih]
    change o x ◁ ((appIso o l a).hom ≫ listObj o l ◁ f ≫ (appIso o l b).inv) =
      (o x ◁ (appIso o l a).hom ≫ (α_ _ _ _).inv) ≫ (o x ⊗ listObj o l) ◁ f ≫
        (α_ _ _ _).hom ≫ o x ◁ (appIso o l b).inv
    monoidal

/-- Transport along an equality of lists commutes with passive factors on the left. -/
theorem listWhiskerLeft_castIso (l : List L) {a b : List L} (h : a = b) :
    listWhiskerLeft o l (castIso o h).hom = (castIso o (congrArg (l ++ ·) h)).hom := by
  subst h
  simp

/-- The passive factors of a concatenation of two lists: first those of the second list, then
those of the first. -/
theorem listWhiskerLeft_append (l m : List L) {a b : List L} (f : listObj o a ⟶ listObj o b) :
    listWhiskerLeft o (l ++ m) f =
      (castIso o (List.append_assoc l m a)).hom ≫
        listWhiskerLeft o l (listWhiskerLeft o m f) ≫
          (castIso o (List.append_assoc l m b).symm).hom := by
  induction l with
  | nil => simp [listWhiskerLeft]
  | cons x l ih =>
    have h₁ : (castIso o (List.append_assoc (x :: l) m a)).hom =
        o x ◁ (castIso o (List.append_assoc l m a)).hom :=
      castIso_cons o x (List.append_assoc l m a)
    have h₂ : (castIso o (List.append_assoc (x :: l) m b).symm).hom =
        o x ◁ (castIso o (List.append_assoc l m b).symm).hom :=
      castIso_cons o x (List.append_assoc l m b).symm
    rw [h₁, h₂]
    change o x ◁ listWhiskerLeft o (l ++ m) f = _
    rw [ih]
    simp only [listWhiskerLeft_cons, MonoidalCategory.whiskerLeft_comp]

/-! ### A morphism from the unit put in between two lists -/

/-- A morphism from the unit object into the tensor product of the list `a`, put in before the
factors of the list `r`. -/
def insertMap {a : List L} (q : 𝟙_ D ⟶ listObj o a) (r : List L) :
    listObj o r ⟶ listObj o (a ++ r) :=
  (λ_ _).inv ≫ q ▷ listObj o r ≫ (appIso o a r).inv

/-- A morphism from the unit put in before the factors of a list is natural in the list: a
morphism between the products of two lists, followed by the morphism from the unit put in, is
the morphism from the unit put in, followed by the morphism with the new factors on its left. -/
theorem insertMap_naturality {a : List L} (q : 𝟙_ D ⟶ listObj o a) {r r' : List L}
    (f : listObj o r ⟶ listObj o r') :
    f ≫ insertMap o q r' = insertMap o q r ≫ listWhiskerLeft o a f := by
  rw [insertMap, insertMap, listWhiskerLeft_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- A morphism from the unit object with passive factors on its left: the morphism put in on
the right of the product of the passive factors. -/
theorem listWhiskerLeft_unit (l : List L) {a : List L} (q : 𝟙_ D ⟶ listObj o a) :
    listWhiskerLeft o l (a := []) (b := a) q =
      (castIso o (List.append_nil l)).hom ≫ (ρ_ _).inv ≫ listObj o l ◁ q ≫
        (appIso o l a).inv := by
  rw [listWhiskerLeft_eq, appIso_nil_right, Category.assoc]

/-- Passive factors on the left of a morphism with one more passive factor on its left: the
passive factors of the list with that factor at its end, between the transports. -/
theorem listWhiskerLeft_whiskerLeft (l : List L) (t : L) {a b : List L}
    (f : listObj o a ⟶ listObj o b) (e₁ : l ++ t :: a = (l ++ [t]) ++ a)
    (e₂ : (l ++ [t]) ++ b = l ++ t :: b) :
    listWhiskerLeft o l (a := t :: a) (b := t :: b) (o t ◁ f) =
      (castIso o e₁).hom ≫ listWhiskerLeft o (l ++ [t]) f ≫ (castIso o e₂).hom := by
  have h₁ : ∀ e : l ++ t :: a = l ++ ([t] ++ a), (castIso o e).hom = 𝟙 _ := fun _ => rfl
  have h₂ : ∀ e : l ++ ([t] ++ b) = l ++ t :: b, (castIso o e).hom = 𝟙 _ := fun _ => rfl
  rw [listWhiskerLeft_append]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  rw [h₁, h₂, Category.id_comp, Category.comp_id]
  rfl

variable [BraidedCategory D]

/-! ### Crossings -/

/-- The crossing of two objects: the braiding for `true`, the inverse of the braiding of the two
objects in the other order for `false`. -/
def crossMap (p : Bool) (A B : D) : A ⊗ B ⟶ B ⊗ A :=
  if p then (β_ A B).hom else (β_ B A).inv

/-- The crossing with the unit object on the right. -/
theorem crossMap_unit_right (p : Bool) (A : D) :
    crossMap p A (𝟙_ D) = (ρ_ A).hom ≫ (λ_ A).inv := by
  cases p
  · exact braiding_inv_tensorUnit_left A
  · exact braiding_tensorUnit_right A

/-- Crossings are natural in the second object. -/
theorem crossMap_naturality_right (p : Bool) (A : D) {B B' : D} (f : B ⟶ B') :
    A ◁ f ≫ crossMap p A B' = crossMap p A B ≫ f ▷ A := by
  cases p
  · exact BraidedCategory.braiding_inv_naturality_right A f
  · exact BraidedCategory.braiding_naturality_right A f

/-- An object crosses a tensor product one factor at a time. -/
theorem crossMap_tensor_right (p : Bool) (A B B' : D) :
    crossMap p A (B ⊗ B') = (α_ A B B').inv ≫ crossMap p A B ▷ B' ≫ (α_ B A B').hom ≫
      B ◁ crossMap p A B' ≫ (α_ B B' A).inv := by
  cases p
  · exact BraidedCategory.braiding_tensor_left_inv B B' A
  · exact BraidedCategory.braiding_tensor_right_hom A B B'

/-! ### The first factor crossing the factors of a list -/

/-- The first factor `y` of the product of the list `y :: (a ++ r)` crossing the factors of the
list `a`, by crossings of the kind `p`: a morphism to the product of `a ++ y :: r`. -/
def passMap (p : Bool) (y : L) (a r : List L) :
    listObj o (y :: (a ++ r)) ⟶ listObj o (a ++ y :: r) :=
  o y ◁ (appIso o a r).hom ≫ (α_ _ _ _).inv ≫ crossMap p (o y) (listObj o a) ▷ listObj o r ≫
    (α_ _ _ _).hom ≫ (appIso o a (y :: r)).inv

/-- Crossing no factor is the identity. -/
theorem passMap_nil (p : Bool) (y : L) (r : List L) : passMap o p y [] r = 𝟙 _ := by
  change o y ◁ (λ_ (listObj o r)).inv ≫ (α_ _ _ _).inv ≫
    crossMap p (o y) (𝟙_ D) ▷ listObj o r ≫ (α_ _ _ _).hom ≫ (λ_ (o y ⊗ listObj o r)).hom = 𝟙 _
  rw [crossMap_unit_right]
  monoidal

/-- **The first factor crosses the factors of a list one at a time**: first the crossing with
the first factor of the list, then the crossing with the rest behind that factor. -/
theorem passMap_cons (p : Bool) (y t : L) (a r : List L) :
    passMap o p y (t :: a) r =
      (α_ (o y) (o t) (listObj o (a ++ r))).inv ≫ crossMap p (o y) (o t) ▷ listObj o (a ++ r) ≫
        (α_ (o t) (o y) (listObj o (a ++ r))).hom ≫ o t ◁ passMap o p y a r := by
  change o y ◁ (o t ◁ (appIso o a r).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
      crossMap p (o y) (o t ⊗ listObj o a) ▷ listObj o r ≫ (α_ _ _ _).hom ≫
        (α_ _ _ _).hom ≫ o t ◁ (appIso o a (y :: r)).inv = _
  have e : crossMap p (o y) (o t) ▷ listObj o (a ++ r) ≫
      (α_ (o t) (o y) (listObj o (a ++ r))).hom ≫ o t ◁ o y ◁ (appIso o a r).hom =
      (o y ⊗ o t) ◁ (appIso o a r).hom ≫ crossMap p (o y) (o t) ▷ (listObj o a ⊗ listObj o r) ≫
        (α_ (o t) (o y) (listObj o a ⊗ listObj o r)).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
  rw [crossMap_tensor_right, passMap]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e]
  monoidal

omit [BraidedCategory D] in
/-- A morphism of two factors between the right unitors, whiskered by the product of a list
between the comparisons of the products of the concatenations, is the morphism whiskered
between the associators. -/
theorem appIso_pair_conj (y t : L) (r : List L) (f : o y ⊗ o t ⟶ o t ⊗ o y) :
    (appIso o [y, t] r).hom ≫
        (o y ◁ (ρ_ (o t)).hom ≫ f ≫ o t ◁ (ρ_ (o y)).inv) ▷ listObj o r ≫
          (appIso o [t, y] r).inv =
      (α_ (o y) (o t) (listObj o r)).inv ≫ f ▷ listObj o r ≫
        (α_ (o t) (o y) (listObj o r)).hom := by
  change (o y ◁ (o t ◁ (λ_ (listObj o r)).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
      (o y ◁ (ρ_ (o t)).hom ≫ f ≫ o t ◁ (ρ_ (o y)).inv) ▷ listObj o r ≫
        (α_ _ _ _).hom ≫ o t ◁ ((α_ _ _ _).hom ≫ o y ◁ (λ_ (listObj o r)).hom) = _
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The step of the crossing of a factor with the factors of a list, with passive factors on
the left: the crossing with the first factor of the list, followed by the crossing with the
rest behind that factor, is the crossing with the whole list. -/
theorem listWhiskerLeft_passMap_step (p : Bool) (l : List L) (y t : L) (a r : List L)
    (e₁ : l ++ t :: y :: (a ++ r) = (l ++ [t]) ++ y :: (a ++ r))
    (e₂ : (l ++ [t]) ++ (a ++ y :: r) = l ++ (t :: a ++ y :: r)) :
    listWhiskerLeft o l (a := y :: t :: (a ++ r)) (b := t :: y :: (a ++ r))
          ((α_ (o y) (o t) (listObj o (a ++ r))).inv ≫
            crossMap p (o y) (o t) ▷ listObj o (a ++ r) ≫
              (α_ (o t) (o y) (listObj o (a ++ r))).hom) ≫
        (castIso o e₁).hom ≫ listWhiskerLeft o (l ++ [t]) (passMap o p y a r) ≫
          (castIso o e₂).hom =
      listWhiskerLeft o l (passMap o p y (t :: a) r) := by
  have h₁ : ∀ e : l ++ t :: y :: (a ++ r) = l ++ ([t] ++ y :: (a ++ r)),
      (castIso o e).hom = 𝟙 _ := fun _ => rfl
  have h₂ : ∀ e : l ++ ([t] ++ (a ++ y :: r)) = l ++ (t :: a ++ y :: r),
      (castIso o e).hom = 𝟙 _ := fun _ => rfl
  rw [listWhiskerLeft_append]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  rw [h₁, h₂, Category.id_comp, Category.comp_id, ← listWhiskerLeft_comp, passMap_cons]
  simp only [Category.assoc]
  rfl

/-- **A morphism from the unit passes freely through a crossing.** A morphism from the unit
object into the product of the list `a`, put in behind the first factor `y`, followed by the
crossing of `y` with the factors of `a`, of either kind, is the morphism put in before `y`. -/
theorem insertMap_comp_passMap (p : Bool) (y : L) {a : List L} (q : 𝟙_ D ⟶ listObj o a)
    (r : List L) :
    o y ◁ insertMap o q r ≫ passMap o p y a r = insertMap o q (y :: r) := by
  rw [passMap, insertMap, insertMap]
  have h : o y ◁ q ≫ crossMap p (o y) (listObj o a) = (ρ_ _).hom ≫ (λ_ _).inv ≫ q ▷ o y := by
    rw [crossMap_naturality_right, crossMap_unit_right, Category.assoc]
  have h' := congrArg (fun f => f ▷ listObj o r) h
  simp only [comp_whiskerRight] at h'
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  calc o y ◁ (λ_ (listObj o r)).inv ≫ o y ◁ q ▷ listObj o r ≫
        (α_ (o y) (listObj o a) (listObj o r)).inv ≫
          crossMap p (o y) (listObj o a) ▷ listObj o r ≫
            (α_ (listObj o a) (o y) (listObj o r)).hom ≫ (appIso o a (y :: r)).inv
      = o y ◁ (λ_ (listObj o r)).inv ≫ (α_ _ _ _).inv ≫
          ((o y ◁ q) ▷ listObj o r ≫ crossMap p (o y) (listObj o a) ▷ listObj o r) ≫
            (α_ (listObj o a) (o y) (listObj o r)).hom ≫ (appIso o a (y :: r)).inv := by
        simp
    _ = _ := by
        rw [h']
        simp only [Category.assoc]
        monoidal

end Autonomous
