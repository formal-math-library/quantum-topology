import Canon.CategoryTheory.OrdinaryCategory
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Basic

namespace CategoryTheory

universe v u

/-- The category of sets: the objects are the types of a universe, the morphisms from `X` to
`Y` are the maps `X → Y`, with identity maps and composition of maps. -/
@[instance_reducible]
def OrdinaryCategory.ofSets : OrdinaryCategory.{u} (Type u) where
  Hom X Y := X → Y
  id _ := id
  comp f g := g ∘ f

/-- A monoid `M` as a category with one object, whose morphisms are the elements of `M`; the
composite of `a` followed by `b` is `b * a`. -/
@[instance_reducible]
def OrdinaryCategory.ofMonoid (M : Type u) [Monoid M] : OrdinaryCategory.{u} Unit where
  Hom _ _ := M
  id _ := (1 : M)
  comp a b := (b * a : M)
  id_comp _ := mul_one _
  comp_id _ := one_mul _
  assoc _ _ _ := (mul_assoc _ _ _).symm

/-- A preordered set `P` as a category: there is one morphism from `x` to `y` when `x ≤ y` and
none otherwise. -/
@[instance_reducible]
def OrdinaryCategory.ofPreorder (P : Type u) [Preorder P] : OrdinaryCategory.{0} P where
  Hom x y := PLift (x ≤ y)
  id x := ⟨le_refl x⟩
  comp f g := ⟨le_trans f.down g.down⟩

/-- Composition in the category of sets is composition of maps, in the order `g ∘ f` for
`f : X → Y` followed by `g : Y → Z`, and its identities are the identity maps. -/
theorem OrdinaryCategory.ofSets_comp_apply {X Y Z : Type u} (f : X → Y) (g : Y → Z) (x : X) :
    OrdinaryCategory.ofSets.comp f g x = g (f x) ∧ OrdinaryCategory.ofSets.id X x = x :=
  ⟨rfl, rfl⟩

/-- In the category of a monoid the composite of `a` followed by `b` is the product `b * a`. -/
theorem OrdinaryCategory.ofMonoid_comp (M : Type u) [Monoid M] (a b : M) :
    (OrdinaryCategory.ofMonoid M).comp (X := ()) (Y := ()) (Z := ()) a b = b * a :=
  rfl

/-- The category of a preorder has at most one morphism between two objects, and has one from
`x` to `y` exactly when `x ≤ y`. -/
theorem OrdinaryCategory.ofPreorder_hom (P : Type u) [Preorder P] (x y : P) :
    Subsingleton ((OrdinaryCategory.ofPreorder P).Hom x y) ∧
      (Nonempty ((OrdinaryCategory.ofPreorder P).Hom x y) ↔ x ≤ y) :=
  ⟨⟨fun f g => by cases f; cases g; rfl⟩, ⟨fun ⟨f⟩ => f.down, fun h => ⟨⟨h⟩⟩⟩⟩

/-- The unit law is part of the notion: subtraction of integers, with `0` as the identity, is
not the composition of a category with one object, since `0 - 1 ≠ 1`. -/
theorem OrdinaryCategory.not_exists_comp_eq_sub :
    ¬ ∃ C : OrdinaryCategory.{0} Unit, ∃ e : C.Hom () () ≃ ℤ,
      e (C.id ()) = 0 ∧ ∀ a b : C.Hom () (), e (C.comp a b) = e a - e b := by
  rintro ⟨C, e, h0, h⟩
  have h1 := h (C.id ()) (e.symm 1)
  rw [C.id_comp, h0, e.apply_symm_apply] at h1
  exact absurd h1 (by decide)

/-- Associativity is part of the notion: the distance `|a - b|` of natural numbers has `0` as a
two-sided unit, but it is not the composition of a category with one object, since
`||1 - 2| - 3| = 2` and `|1 - |2 - 3|| = 0`. -/
theorem OrdinaryCategory.not_exists_comp_eq_dist :
    (∀ a : ℕ, Nat.dist 0 a = a ∧ Nat.dist a 0 = a) ∧
      ¬ ∃ C : OrdinaryCategory.{0} Unit, ∃ e : C.Hom () () ≃ ℕ,
        e (C.id ()) = 0 ∧ ∀ a b : C.Hom () (), e (C.comp a b) = Nat.dist (e a) (e b) := by
  refine ⟨fun a => ⟨Nat.dist_zero_left a, Nat.dist_zero_right a⟩, ?_⟩
  rintro ⟨C, e, -, h⟩
  have h1 := congrArg e (C.assoc (e.symm 1) (e.symm 2) (e.symm 3))
  simp only [h, e.apply_symm_apply] at h1
  exact absurd h1 (by decide)

/-- Identities are unique: in a category a morphism `e : X ⟶ X` that is a left unit for the
morphisms out of `X` is the identity of `X`. -/
theorem OrdinaryCategory.eq_id_of_comp {obj : Type u} [OrdinaryCategory.{v} obj] {X : obj}
    (e : X ⟶ X) (h : ∀ (Y : obj) (f : X ⟶ Y), e ≫ f = f) : e = 𝟙 X := by
  rw [← Category.comp_id e]
  exact h X (𝟙 X)

/-- Two-sided inverses are unique: if `g` and `g'` are both inverse to `f`, then `g = g'`. -/
theorem OrdinaryCategory.inverse_unique {obj : Type u} [OrdinaryCategory.{v} obj] {X Y : obj}
    (f : X ⟶ Y) (g g' : Y ⟶ X) (hg : g ≫ f = 𝟙 Y) (hg' : f ≫ g' = 𝟙 X) : g = g' := by
  rw [← Category.comp_id g, ← hg', ← Category.assoc, hg, Category.id_comp]

/-- Reversing the morphisms of a category gives a category again, its opposite, whose
composite of `f` followed by `g` is the old composite of `g` followed by `f`. -/
theorem OrdinaryCategory.exists_opposite {obj : Type u} (C : OrdinaryCategory.{v} obj) :
    ∃ D : OrdinaryCategory.{v} obj, ∃ e : ∀ X Y : obj, D.Hom X Y ≃ C.Hom Y X,
      ∀ (X Y Z : obj) (f : D.Hom X Y) (g : D.Hom Y Z),
        e X Z (D.comp f g) = C.comp (e Y Z g) (e X Y f) :=
  ⟨{ Hom := fun X Y => C.Hom Y X
     id := fun X => C.id X
     comp := fun f g => C.comp g f
     id_comp := fun f => C.comp_id f
     comp_id := fun f => C.id_comp f
     assoc := fun f g h => (C.assoc h g f).symm }, fun _ _ => Equiv.refl _, fun _ _ _ _ _ => rfl⟩

/-- The name stands for Mathlib's notion of a category. -/
theorem ordinaryCategory_eq_category : @OrdinaryCategory.{v, u} = @Category.{v, u} :=
  rfl

end CategoryTheory
