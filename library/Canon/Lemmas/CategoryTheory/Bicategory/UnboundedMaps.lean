/-
A 2-category in which every 1-cell has a left adjoint, and doubling has no two-sided one.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.GaloisConnection.Basic

/-!
# Unbounded monotone maps of the integers

The 2-category with one object whose 1-cells are the monotone maps of the integers that are
unbounded in both directions, with their pointwise order as 2-cells. Each map has a left adjoint,
which sends a point to the least point that goes at or above it. The left adjoint of doubling is not
right adjoint to it.
-/

open CategoryTheory Bicategory

namespace UnboundedMaps

/-- The one object. -/
structure Obj where

/-- A monotone map of the integers, unbounded in both directions. -/
abbrev Map : Type :=
  {f : ℤ →o ℤ // (∀ y, ∃ x, y ≤ f x) ∧ ∀ y, ∃ x, f x < y}

/-- The composite, the first map applied first. -/
def seq (f g : Map) : Map :=
  ⟨g.1.comp f.1, fun z => by
    obtain ⟨y, hy⟩ := g.2.1 z
    obtain ⟨x, hx⟩ := f.2.1 y
    exact ⟨x, hy.trans (g.1.monotone hx)⟩, fun z => by
    obtain ⟨y, hy⟩ := g.2.2 z
    obtain ⟨x, hx⟩ := f.2.2 y
    exact ⟨x, (g.1.monotone hx.le).trans_lt hy⟩⟩

/-- The identity. -/
def idMap : Map := ⟨OrderHom.id, fun y => ⟨y, le_rfl⟩, fun y => ⟨y - 1, by simp⟩⟩

instance : CategoryStruct Obj where
  Hom _ _ := Map
  id _ := idMap
  comp := seq

instance homCat (a b : Obj) : Category (a ⟶ b) :=
  inferInstanceAs (Category Map)

theorem hom_subsingleton {a b : Obj} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  exact Subsingleton.elim _ _

instance bicat : Bicategory Obj where
  homCategory := homCat
  whiskerLeft {a b c} f {g h} η :=
    (homOfLE fun x => leOfHom (X := Map) η ((f : Map).1 x) : (seq f g : Map) ⟶ seq f h)
  whiskerRight {a b c f g} η h :=
    (homOfLE fun x => (h : Map).1.monotone (leOfHom (X := Map) η x) :
      (seq f h : Map) ⟶ seq g h)
  associator f g h := Iso.refl _
  leftUnitor f := Iso.refl _
  rightUnitor f := Iso.refl _
  whiskerLeft_id := by intros; exact hom_subsingleton _ _
  whiskerLeft_comp := by intros; exact hom_subsingleton _ _
  id_whiskerLeft := by intros; exact hom_subsingleton _ _
  comp_whiskerLeft := by intros; exact hom_subsingleton _ _
  id_whiskerRight := by intros; exact hom_subsingleton _ _
  comp_whiskerRight := by intros; exact hom_subsingleton _ _
  whiskerRight_id := by intros; exact hom_subsingleton _ _
  whiskerRight_comp := by intros; exact hom_subsingleton _ _
  whisker_assoc := by intros; exact hom_subsingleton _ _
  whisker_exchange := by intros; exact hom_subsingleton _ _
  pentagon := by intros; exact hom_subsingleton _ _
  triangle := by intros; exact hom_subsingleton _ _

instance : Bicategory.Strict Obj where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The least point that `f` sends at or above a given one. -/
theorem exists_least (f : Map) (y : ℤ) : ∃ x, y ≤ f.1 x ∧ ∀ z, y ≤ f.1 z → x ≤ z := by
  classical
  obtain ⟨x₀, hx₀⟩ := f.2.2 y
  exact Int.exists_least_of_bdd
    ⟨x₀, fun z hz => le_of_not_gt fun h =>
      absurd (hz.trans (f.1.monotone h.le)) (not_le.2 hx₀)⟩ (f.2.1 y)

/-- Every map has a left adjoint. -/
theorem exists_leftAdjoint {a b : Obj} (f : a ⟶ b) : ∃ l : b ⟶ a, Nonempty (l ⊣ f) := by
  choose l h₁ h₂ using exists_least f
  obtain ⟨f, hu, hd⟩ := f
  let L : Map := ⟨⟨l, fun y y' h => h₂ y _ (h.trans (h₁ y'))⟩,
    fun x => by
      refine ⟨f x + 1, le_of_lt (lt_of_not_ge fun h => ?_)⟩
      exact absurd ((h₁ (f x + 1)).trans (f.monotone h)) (by omega),
    fun x => ⟨f (x - 1), lt_of_le_of_lt (h₂ _ (x - 1) le_rfl) (by omega)⟩⟩
  exact ⟨L,
    ⟨{ unit := (homOfLE (fun y => h₁ y) : idMap ⟶ seq L ⟨f, hu, hd⟩)
       counit := (homOfLE (fun x => h₂ (f x) x le_rfl) : seq ⟨f, hu, hd⟩ L ⟶ idMap)
       left_triangle := hom_subsingleton _ _
       right_triangle := hom_subsingleton _ _ }⟩⟩

/-- Isomorphic maps are equal. -/
theorem eq_of_iso {a b : Obj} {f g : a ⟶ b} (e : f ≅ g) : f = g :=
  le_antisymm (α := Map) (leOfHom e.hom) (leOfHom e.inv)

/-- Doubling. -/
def double : Map :=
  ⟨⟨fun x => 2 * x, fun x y h => by show 2 * x ≤ 2 * y; omega⟩,
    fun y => ⟨max y 0, by show y ≤ 2 * max y 0; omega⟩,
    fun y => ⟨min y 0 - 1, by show 2 * (min y 0 - 1) < y; omega⟩⟩

/-- Doubling has no left adjoint that is also its right adjoint. -/
theorem false_of_adj (d : Map) (hu : idMap ≤ seq d double)
    (hc' : seq d double ≤ idMap) : False := by
  have h₁ : (1 : ℤ) ≤ 2 * d.1 1 := hu 1
  have h₂ : 2 * d.1 1 ≤ (1 : ℤ) := hc' 1
  omega

end UnboundedMaps
