import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Free `ℕ`-sets

The category `FreeNatSet` of free `ℕ`-sets: an object is a type `X`, standing for the
`ℕ`-set `X × ℕ` on which `ℕ` acts by translation of the second component, and a morphism from
`X` to `Y` is a function `X → Y × ℕ`, which gives for each generator its image: a generator
translated by a natural number.  Composition adds the translations.

This category has binary coproducts, the disjoint unions, so that its diagonal functor has a
left adjoint, and it is not filtered: the identity of the free `ℕ`-set on one generator and
its translation by `1` are not coequalized by any map.

## Main definitions and results

* `InfinityCat.FreeNatSet`: the category of free `ℕ`-sets.
* `InfinityCat.FreeNatSet.sumAdjunction`: the disjoint union is left adjoint to the diagonal.
* `InfinityCat.FreeNatSet.not_isFiltered`: the category of free `ℕ`-sets is not filtered.
-/

open CategoryTheory

namespace InfinityCat

/-- Sets and maps weighted by natural numbers: a morphism from `X` to `Y` is a function
`X → Y × ℕ`, and weights add up under composition.  This is the category of free `ℕ`-sets,
with `X` standing for the free `ℕ`-set `X × ℕ`. -/
def FreeNatSet : Type 1 := Type

namespace FreeNatSet

/-- Free `ℕ`-sets form a category: translations add up under composition. -/
instance : Category.{0} FreeNatSet where
  Hom X Y := X → Y × ℕ
  id _ := fun x ↦ (x, 0)
  comp f g := fun x ↦ ((g (f x).1).1, (f x).2 + (g (f x).1).2)
  id_comp _ := funext fun _ ↦ Prod.ext rfl (Nat.zero_add _)
  comp_id _ := rfl
  assoc _ _ _ := funext fun _ ↦ Prod.ext rfl (Nat.add_assoc _ _ _)

/-- The disjoint union of free `ℕ`-sets, as a functor. -/
def sum : FreeNatSet × FreeNatSet ⥤ FreeNatSet where
  obj X := (X.1 ⊕ X.2 : Type)
  map {X Y} f := Sum.elim (fun a ↦ (Sum.inl (f.1 a).1, (f.1 a).2))
    (fun b ↦ (Sum.inr (f.2 b).1, (f.2 b).2))
  map_id X := funext fun x ↦ by cases x <;> rfl
  map_comp f g := funext fun x ↦ by cases x <;> rfl

/-- The disjoint union is left adjoint to the diagonal: it is the coproduct of free
`ℕ`-sets. -/
def sumAdjunction : sum ⊣ Functor.diag FreeNatSet :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ (fun a ↦ f (Sum.inl a), fun b ↦ f (Sum.inr b))
          invFun := fun g ↦ Sum.elim g.1 g.2
          left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- There is a free `ℕ`-set. -/
instance : Nonempty FreeNatSet := ⟨(PUnit : Type)⟩

/-- The category of free `ℕ`-sets is not filtered: no map coequalizes the identity of a free
`ℕ`-set on one generator and the translation by `1`. -/
theorem not_isFiltered : ¬ IsFiltered FreeNatSet := by
  intro h
  obtain ⟨Z, k, hk⟩ := IsFilteredOrEmpty.cocone_maps (C := FreeNatSet)
    (X := (PUnit : Type)) (Y := (PUnit : Type)) (fun x ↦ (x, 0)) (fun x ↦ (x, 1))
  have := congrArg Prod.snd (congrFun hk PUnit.unit)
  change 0 + (k PUnit.unit).2 = 1 + (k PUnit.unit).2 at this
  omega

end FreeNatSet

end InfinityCat
