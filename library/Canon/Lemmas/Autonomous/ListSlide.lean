/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.ListCross

/-!
# Sliding a factor past a pair that is born or dies

In a list tensor product over a braided monoidal category, a factor that crosses one of two
factors born together crosses the other one in the same way, seen from the other side; likewise
for two factors that die together.  Morphisms of different factors commute.

## Main results

* `Autonomous.passMap_singleton_inv`: the two crossings of two neighbours are inverse to each
  other.
* `Autonomous.insertMap_crossing`, `Autonomous.crossing_removeMap`: sliding past a pair.
* `Autonomous.appIso_conj_listWhiskerLeft`: morphisms of different factors commute.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- A morphism of the first factors of a product commutes with one of the others. -/
theorem appIso_conj_listWhiskerLeft {a b r r' : List L} (g : listObj o a ⟶ listObj o b)
    (h : listObj o r ⟶ listObj o r') :
    ((appIso o a r).hom ≫ g ▷ listObj o r ≫ (appIso o b r).inv) ≫ listWhiskerLeft o b h =
      listWhiskerLeft o a h ≫ (appIso o a r').hom ≫ g ▷ listObj o r' ≫ (appIso o b r').inv := by
  simp only [listWhiskerLeft_eq, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc]

variable [BraidedCategory D]

/-- The crossings of two neighbours of the two kinds are inverse to each other. -/
theorem passMap_singleton_inv (p : Bool) (y t : L) (r : List L) :
    passMap o p y [t] r ≫ passMap o (!p) t [y] r = 𝟙 (listObj o (y :: t :: r)) := by
  rw [passMap_cons, passMap_cons, passMap_nil, passMap_nil]
  have h : crossMap p (o y) (o t) ≫ crossMap (!p) (o t) (o y) = 𝟙 _ := by
    cases p <;> simp [crossMap]
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  calc _ = (α_ _ _ _).inv ≫
        (crossMap p (o y) (o t) ≫ crossMap (!p) (o t) (o y)) ▷ listObj o r ≫ (α_ _ _ _).hom := by
        simp
    _ = _ := by rw [h]; simp

/-- Crossing a list is crossing its first factor, then the others. -/
theorem passMap_cons_singleton (p : Bool) (y t : L) (a r : List L) :
    passMap o p y (t :: a) r = passMap o p y [t] (a ++ r) ≫ o t ◁ passMap o p y a r := by
  rw [passMap_cons, passMap_cons o p y t [] (a ++ r), passMap_nil]
  simp

/-- A morphism into the unit object passes freely through a crossing. -/
theorem passMap_comp_removeMap (p : Bool) (y : L) {a : List L}
    (q : listObj o a ⟶ listObj o []) (r : List L) :
    passMap o p y a r ≫ (appIso o a (y :: r)).hom ≫ q ▷ listObj o (y :: r) ≫
        (appIso o [] (y :: r)).inv =
      o y ◁ ((appIso o a r).hom ≫ q ▷ listObj o r ≫ (appIso o [] r).inv) := by
  change passMap o p y a r ≫ (appIso o a (y :: r)).hom ≫ q ▷ (o y ⊗ listObj o r) ≫
      (λ_ (o y ⊗ listObj o r)).hom =
    o y ◁ ((appIso o a r).hom ≫ q ▷ listObj o r ≫ (λ_ (listObj o r)).hom)
  have h : crossMap p (o y) (listObj o a) ≫ q ▷ o y =
      o y ◁ q ≫ (ρ_ (o y)).hom ≫ (λ_ (o y)).inv := by
    rw [← crossMap_naturality_right]
    exact congrArg (_ ≫ ·) (crossMap_unit_right p (o y))
  calc _ = 𝟙 _ ⊗≫ o y ◁ (appIso o a r).hom ⊗≫
        (crossMap p (o y) (listObj o a) ≫ q ▷ o y) ▷ listObj o r ⊗≫ 𝟙 _ := by
        simp only [passMap, Category.assoc, Iso.inv_hom_id_assoc]
        monoidal
    _ = _ := by rw [h]; monoidal

/-- **A factor slides past a pair that is born.** -/
theorem insertMap_crossing (p : Bool) (y a b : L) (q : 𝟙_ D ⟶ listObj o [a, b]) (r : List L) :
    insertMap o q (y :: r) ≫ o a ◁ passMap o p b [y] r =
      o y ◁ insertMap o q r ≫ passMap o (!p) y [a] (b :: r) := by
  have h : passMap o (!p) y [b] r ≫ passMap o p b [y] r = 𝟙 _ := by
    simpa using passMap_singleton_inv o (!p) y b r
  rw [← insertMap_comp_passMap o (!p) y q r, passMap_cons_singleton o (!p) y a [b] r,
    Category.assoc]
  refine (congrArg (fun z => _ ≫ z) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact (congrArg (o a ◁ ·) h).trans (MonoidalCategory.whiskerLeft_id _ _)

/-- **A factor slides past a pair that dies.** -/
theorem crossing_removeMap (p : Bool) (y a b : L) (q : listObj o [a, b] ⟶ listObj o [])
    (r : List L) :
    o a ◁ passMap o p y [b] r ≫ (appIso o [a, b] (y :: r)).hom ≫ q ▷ listObj o (y :: r) ≫
        (appIso o [] (y :: r)).inv =
      passMap o (!p) a [y] (b :: r) ≫
        o y ◁ ((appIso o [a, b] r).hom ≫ q ▷ listObj o r ≫ (appIso o [] r).inv) := by
  have h : passMap o (!p) a [y] (b :: r) ≫ passMap o p y [a] (b :: r) = 𝟙 _ := by
    simpa using passMap_singleton_inv o (!p) a y (b :: r)
  rw [← passMap_comp_removeMap o p y q r, passMap_cons_singleton o p y a [b] r]
  exact ((reassoc_of% h) _).symm.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

end Autonomous
