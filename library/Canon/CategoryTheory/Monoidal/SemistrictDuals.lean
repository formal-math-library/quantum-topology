import Canon.TensorCat.StrictMonoidal
import Mathlib.Algebra.Star.MonoidHom
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Semistrict k-tuply monoidal n-categories with duals, and the free one on an object

Axioms for duals are known in semistrict form for `n = 0` and for `n = 1`. For `n = 0` they are
those of a set, a monoid or a commutative monoid with involution, according as `k = 0`, `k = 1`
or `k ≥ 2`. For `n = 1` they are those of a category with duals, of a strict monoidal category
with duals, of a braided one with unitary braiding and balancing, and of a symmetric one,
according as `k = 0`, `1`, `2` or `k ≥ 3`. The free object on one object among these is written
`C_{n,k}`.

## Main definitions

* `CategoryTheory.CategoryWithDuals`, `CategoryTheory.MonoidalCategoryWithDuals`: the axioms
  for `n = 1`.
* `CategoryTheory.SemistrictWithDuals n k` for `n : Fin 2`: the semistrict k-tuply monoidal
  n-categories with duals, and `CategoryTheory.SemistrictWithDuals.Hom` their structure-preserving maps.
* `CategoryTheory.SemistrictWithDuals.IsFreeOnObject X x`: `X` is `C_{n,k}` with generator `x`.
-/

universe u

namespace CategoryTheory

open MonoidalCategory

/-- A category with duals: a map `x ↦ x*` on objects with `x** = x` and an operation taking
`f : x ⟶ y` to `f† : y ⟶ x`, with `f†† = f` and `(f g)† = g† f†`. No unit or counit relates an
object to its dual.

See more: standard textbooks
See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
structure CategoryWithDuals (C : Type*) [Category C] where
  /-- The dual object. -/
  star : C → C
  star_star (x : C) : star (star x) = x
  /-- The dual morphism. -/
  dagger {x y : C} : (x ⟶ y) → (y ⟶ x)
  dagger_dagger {x y : C} (f : x ⟶ y) : dagger (dagger f) = f
  dagger_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : dagger (f ≫ g) = dagger g ≫ dagger f

/-- A monoidal category with duals: a category with duals that is monoidal, with
`(x ⊗ y)* = y* ⊗ x*` and `(f ⊗ g)† = f† ⊗ g†`, and with a unit `i_x : 1 ⟶ x ⊗ x*` and a
counit `e_x : x* ⊗ x ⟶ 1` for every object that satisfy the triangle identities, such that
`e_x† = i_{x*}`. Units and counits are natural: every `f : x ⟶ y` has a dual `f* : y* ⟶ x*`
with which it can be exchanged next to `i` and next to `i† = e`, and the unit of a tensor product
is the nested pair of units.

See more: baez-dolan-higher-dimensional-algebra-tqft p.25
Convention: the monoidal category may be weak, with its associators and unitors inserted; the naturality of units and counits that the source asks for is read as their compatibility with morphisms and with the tensor product. -/
structure MonoidalCategoryWithDuals (C : Type*) [Category C] [MonoidalCategory C]
    extends CategoryWithDuals C where
  star_tensor (x y : C) : star (x ⊗ y) = star y ⊗ star x
  dagger_tensor {x y x' y' : C} (f : x ⟶ y) (g : x' ⟶ y') :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  /-- The unit `i_x`. -/
  unit (x : C) : 𝟙_ C ⟶ x ⊗ star x
  /-- The counit `e_x`. -/
  counit (x : C) : star x ⊗ x ⟶ 𝟙_ C
  triangle_left (x : C) :
    (λ_ x).inv ≫ unit x ▷ x ≫ (α_ x (star x) x).hom ≫ x ◁ counit x ≫ (ρ_ x).hom = 𝟙 x
  triangle_right (x : C) :
    (ρ_ (star x)).inv ≫ star x ◁ unit x ≫ (α_ (star x) x (star x)).inv ≫
      counit x ▷ star x ≫ (λ_ (star x)).hom = 𝟙 (star x)
  dagger_counit (x : C) :
    dagger (counit x) = unit (star x) ≫ eqToHom (by rw [star_star])
  unit_natural {x y : C} (f : x ⟶ y) : ∃ g : star y ⟶ star x,
    unit x ≫ f ▷ star x = unit y ≫ y ◁ g ∧
      f ▷ star y ≫ dagger (unit y) = x ◁ g ≫ dagger (unit x)
  unit_tensor (x y : C) :
    unit (x ⊗ y) = unit x ≫
      x ◁ ((λ_ (star x)).inv ≫ unit y ▷ star x ≫ (α_ y (star y) (star x)).hom) ≫
      (α_ x y (star y ⊗ star x)).inv ≫ eqToHom (by rw [star_tensor])

namespace MonoidalCategoryWithDuals

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A morphism is unitary when its dual is inverse to it on both sides. -/
def IsUnitary (D : MonoidalCategoryWithDuals C) {x y : C} (f : x ⟶ y) : Prop :=
  f ≫ D.dagger f = 𝟙 x ∧ D.dagger f ≫ f = 𝟙 y

variable [BraidedCategory C]

/-- The balancing of an object `x` of a braided monoidal category with duals: the loop made of
the unit of `x`, the braiding of `x` with itself and the dual of the unit. -/
def balancing (D : MonoidalCategoryWithDuals C) (x : C) : x ⟶ x :=
  (ρ_ x).inv ≫ x ◁ D.unit x ≫ (α_ x x (D.star x)).inv ≫ (β_ x x).hom ▷ D.star x ≫
    (α_ x x (D.star x)).hom ≫ x ◁ D.dagger (D.unit x) ≫ (ρ_ x).hom

/-- A braided monoidal category with duals is a braided monoidal category and a monoidal
category with duals in which the braiding and the balancing are unitary. The balancing commutes
with all morphisms, as the units are natural. -/
def IsBraidedWithDuals (D : MonoidalCategoryWithDuals C) : Prop :=
  (∀ x y : C, D.IsUnitary (β_ x y).hom) ∧ ∀ x : C, D.IsUnitary (D.balancing x)

end MonoidalCategoryWithDuals

/-- A semistrict k-tuply monoidal n-category with duals, in the cases in which its axioms are
known: `n = 0` and `n = 1`. For `n = 0` it is a set with involution (`k = 0`), a monoid with
involution, `(x y)* = y* x*` (`k = 1`), or a commutative monoid with involution (`k ≥ 2`). For
`n = 1` it is a category with duals (`k = 0`), a strict monoidal category with duals (`k = 1`),
a strict braided monoidal one with unitary braiding and balancing (`k = 2`), or one that is
moreover symmetric (`k ≥ 3`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.25
See more: baez-dolan-higher-dimensional-algebra-tqft p.26
Convention: the index n is 0 or 1, the cases whose axioms the source gives; that units and counits are natural, as the source asks, means that they are compatible with morphisms and with the tensor product. -/
inductive SemistrictWithDuals : Fin 2 → ℕ → Type (u + 1)
  | set (α : Type u) [InvolutiveStar α] : SemistrictWithDuals 0 0
  | monoid (M : Type u) [Monoid M] [StarMul M] : SemistrictWithDuals 0 1
  | commMonoid (k : ℕ) (M : Type u) [CommMonoid M] [StarMul M] : SemistrictWithDuals 0 (k + 2)
  | category (C : Type u) [Category.{u} C] (D : CategoryWithDuals C) : SemistrictWithDuals 1 0
  | monoidal (C : Type u) [Category.{u} C] [MonoidalCategory C] [TensorCat.IsStrictMonoidal C]
      (D : MonoidalCategoryWithDuals C) : SemistrictWithDuals 1 1
  | braided (C : Type u) [Category.{u} C] [MonoidalCategory C] [TensorCat.IsStrictMonoidal C]
      [BraidedCategory C] (D : MonoidalCategoryWithDuals C) (h : D.IsBraidedWithDuals) :
      SemistrictWithDuals 1 2
  | symmetric (k : ℕ) (C : Type u) [Category.{u} C] [MonoidalCategory C]
      [TensorCat.IsStrictMonoidal C] [SymmetricCategory C] (D : MonoidalCategoryWithDuals C)
      (h : D.IsBraidedWithDuals) : SemistrictWithDuals 1 (k + 3)

/-- A map of categories with duals: a functor that commutes with both dualities. -/
structure CategoryWithDuals.Hom {C C' : Type u} [Category.{u} C] [Category.{u} C']
    (D : CategoryWithDuals C) (D' : CategoryWithDuals C') extends C ⥤ C' where
  map_star (x : C) : obj (D.star x) = D'.star (obj x)
  map_dagger {x y : C} (f : x ⟶ y) : map (D.dagger f) = D'.dagger (map f)

/-- A map of strict monoidal categories with duals: a functor that preserves the tensor product,
the unit object, both dualities and the units and counits, all on the nose. -/
structure MonoidalCategoryWithDuals.Hom {C C' : Type u} [Category.{u} C] [MonoidalCategory C]
    [TensorCat.IsStrictMonoidal C] [Category.{u} C'] [MonoidalCategory C']
    [TensorCat.IsStrictMonoidal C'] (D : MonoidalCategoryWithDuals C)
    (D' : MonoidalCategoryWithDuals C')
    extends CategoryWithDuals.Hom D.toCategoryWithDuals D'.toCategoryWithDuals where
  obj_one : obj (𝟙_ C) = 𝟙_ C'
  obj_tensor (x y : C) : obj (x ⊗ y) = obj x ⊗ obj y
  map_tensor {x y x' y' : C} (f : x ⟶ y) (g : x' ⟶ y') :
    map (f ⊗ₘ g) = eqToHom (obj_tensor x x') ≫ (map f ⊗ₘ map g) ≫
      eqToHom (obj_tensor y y').symm
  map_unit (x : C) :
    map (D.unit x) = eqToHom obj_one ≫ D'.unit (obj x) ≫
      eqToHom (by rw [obj_tensor, map_star])
  map_counit (x : C) :
    map (D.counit x) = eqToHom (by rw [obj_tensor, map_star]) ≫ D'.counit (obj x) ≫
      eqToHom obj_one.symm

/-- A map of braided strict monoidal categories with duals: a map of monoidal categories with
duals that preserves the braiding.

See more: standard textbooks
Convention: maps here are strict and between strict monoidal categories with duals: they preserve the tensor product, both dualities, units and counits on the nose, as the freely generated such category on an object needs; so the isomorphisms of a monoidal functor are identities. -/
structure MonoidalCategoryWithDuals.BraidedHom {C C' : Type u} [Category.{u} C]
    [MonoidalCategory C] [TensorCat.IsStrictMonoidal C] [BraidedCategory C] [Category.{u} C']
    [MonoidalCategory C'] [TensorCat.IsStrictMonoidal C'] [BraidedCategory C'] (D : MonoidalCategoryWithDuals C) (D' : MonoidalCategoryWithDuals C')
    extends toMonoidalHom : MonoidalCategoryWithDuals.Hom D D' where
  map_braiding (x y : C) :
    map (β_ x y).hom = eqToHom (obj_tensor x y) ≫ (β_ (obj x) (obj y)).hom ≫
      eqToHom (obj_tensor y x).symm

namespace SemistrictWithDuals

variable {n : Fin 2} {k : ℕ}

/-- The objects: the elements for `n = 0`, the objects of the category for `n = 1`. -/
def Obj : {n : Fin 2} → {k : ℕ} → SemistrictWithDuals.{u} n k → Type u
  | _, _, @SemistrictWithDuals.set α _ => α
  | _, _, @SemistrictWithDuals.monoid M _ _ => M
  | _, _, @SemistrictWithDuals.commMonoid _ M _ _ => M
  | _, _, @SemistrictWithDuals.category C _ _ => C
  | _, _, @SemistrictWithDuals.monoidal C _ _ _ _ => C
  | _, _, @SemistrictWithDuals.braided C _ _ _ _ _ _ => C
  | _, _, @SemistrictWithDuals.symmetric _ C _ _ _ _ _ _ => C

/-- A morphism of semistrict k-tuply monoidal n-categories with duals: a map preserving all
the structure strictly. For `n = 0` it is a map or homomorphism of monoids that commutes with
the involutions; for `n = 1` it is a functor that commutes with both dualities and, as far as
they are there, preserves tensor product, units, counits and braiding. -/
def Hom : {n : Fin 2} → {k : ℕ} → SemistrictWithDuals.{u} n k → SemistrictWithDuals.{u} n k → Type u
  | _, _, @SemistrictWithDuals.set α iα, @SemistrictWithDuals.set β iβ =>
    { f : α → β // ∀ a, f (iα.star a) = iβ.star (f a) }
  | _, _, @SemistrictWithDuals.monoid M _ _, @SemistrictWithDuals.monoid N _ _ => M →⋆* N
  | _, _, @SemistrictWithDuals.commMonoid _ M _ _, @SemistrictWithDuals.commMonoid _ N _ _ =>
    M →⋆* N
  | _, _, @SemistrictWithDuals.category _ _ D, @SemistrictWithDuals.category _ _ D' =>
    CategoryWithDuals.Hom D D'
  | _, _, @SemistrictWithDuals.monoidal _ _ _ _ D, @SemistrictWithDuals.monoidal _ _ _ _ D' =>
    MonoidalCategoryWithDuals.Hom D D'
  | _, _, @SemistrictWithDuals.braided _ _ _ _ _ D _,
      @SemistrictWithDuals.braided _ _ _ _ _ D' _ =>
    MonoidalCategoryWithDuals.BraidedHom D D'
  | _, _, @SemistrictWithDuals.symmetric _ _ _ _ _ _ D _,
      @SemistrictWithDuals.symmetric _ _ _ _ _ _ D' _ =>
    MonoidalCategoryWithDuals.BraidedHom D D'

/-- The map on objects of a morphism. -/
def Hom.onObj : {n : Fin 2} → {k : ℕ} → {X Y : SemistrictWithDuals.{u} n k} → Hom X Y → X.Obj → Y.Obj
  | _, _, @SemistrictWithDuals.set _ _, @SemistrictWithDuals.set _ _, f => f.1
  | _, _, @SemistrictWithDuals.monoid _ _ _, @SemistrictWithDuals.monoid _ _ _, f => f.toFun
  | _, _, @SemistrictWithDuals.commMonoid _ _ _ _, @SemistrictWithDuals.commMonoid _ _ _ _, f =>
    f.toFun
  | _, _, @SemistrictWithDuals.category _ _ _, @SemistrictWithDuals.category _ _ _, F => F.obj
  | _, _, @SemistrictWithDuals.monoidal _ _ _ _ _, @SemistrictWithDuals.monoidal _ _ _ _ _, F =>
    F.obj
  | _, _, @SemistrictWithDuals.braided _ _ _ _ _ _ _,
      @SemistrictWithDuals.braided _ _ _ _ _ _ _, F => F.obj
  | _, _, @SemistrictWithDuals.symmetric _ _ _ _ _ _ _ _,
      @SemistrictWithDuals.symmetric _ _ _ _ _ _ _ _, F => F.obj

/-- `X` is `C_{n,k}` with generating object `x`: the semistrict k-tuply monoidal n-category with
duals that is freely generated by the one object `x`. For every semistrict k-tuply monoidal
n-category with duals `Y` and every object `y` of it there is exactly one morphism from `X` to
`Y` that sends `x` to `y`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.25
Convention: the axioms count as known for n = 0 and n = 1, as the source works out, so the index n is 0 or 1; freeness is strict, morphisms preserving everything on the nose and being unique; semistrict monoidal categories are strict ones; naturality of units is their compatibility with the tensor product. -/
def IsFreeOnObject (X : SemistrictWithDuals.{u} n k) (x : X.Obj) : Prop :=
  ∀ (Y : SemistrictWithDuals.{u} n k) (y : Y.Obj), ∃! F : Hom X Y, F.onObj x = y

end SemistrictWithDuals

end CategoryTheory
