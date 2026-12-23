/-
Linear representations of linear bicategories in categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Linear representations of linear bicategories

Let `A` be a `k`-linear bicategory: its categories of 1-morphisms are `k`-linear and whiskering
is `k`-linear. A `k`-linear representation of `A` is a `k`-linear 2-functor from `A` to the
2-category of `k`-linear categories, `k`-linear functors and natural transformations:
`Bicategory.LinearRepresentation k A`.

The 2-categories of a categorified quantum group are instances of such an `A`: the shifted
1-morphisms of a graded linear bicategory with the 2-morphisms of degree zero, and their formal
finite direct sums.

The 2-functor is a pseudofunctor, so that identities and composites of 1-morphisms are
preserved up to given invertible 2-morphisms, as they are by the representable 2-functors
`Hom(a, -)`.

* `CategoryTheory.Bicategory.LinearRepresentation k A`
-/

universe w v u v' u' uk

open CategoryTheory

namespace CategoryTheory.Bicategory

set_option linter.checkUnivs false in
/-- A `k`-linear representation of a `k`-linear bicategory `A` on `k`-linear categories: a
`k`-linear 2-functor `Φ` from `A` to the 2-category of `k`-linear categories, `k`-linear
functors and natural transformations. Each category `Φ a` is `k`-linear, each functor `Φ f` is
`k`-linear, and for 1-morphisms `f`, `g` from `a` to `b` the map from the 2-morphisms `f ⟶ g`
to the natural transformations from `Φ f` to `Φ g` is `k`-linear. The isomorphisms between
`Φ (𝟙 a)` and the identity functor of `Φ a` and between `Φ (f ≫ g)` and the composite of `Φ f`
and `Φ g` are those of a pseudofunctor.

See more: rouquier-2-kac-moody p.10
See more: rouquier-2-kac-moody p.13
Convention: the 2-representations are those in the 2-category of `k`-linear categories of a given pair of universes; `f ≫ g` is first `f`, so it acts as `Φ f` followed by `Φ g`. -/
structure LinearRepresentation (k : Type uk) [CommRing k] (A : Type u) [Bicategory.{w, v} A]
    [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] [BicategoryLinear k A]
    extends Pseudofunctor A Cat.{v', u'} where
  /-- The additive structure of the category `Φ a`. -/
  [preadditive (a : A) : Preadditive (obj a)]
  /-- The `k`-linear structure of the category `Φ a`. -/
  [linear (a : A) : Linear k (obj a)]
  /-- The functor `Φ f` is additive. -/
  [map_additive {a b : A} (f : a ⟶ b) : (map f).toFunctor.Additive]
  /-- The functor `Φ f` is `k`-linear. -/
  [map_linear {a b : A} (f : a ⟶ b) : (map f).toFunctor.Linear k]
  /-- The transformation of a sum of 2-morphisms is the sum of their transformations. -/
  map₂_add {a b : A} {f g : a ⟶ b} (x y : f ⟶ g) :
    (map₂ (x + y)).toNatTrans = (map₂ x).toNatTrans + (map₂ y).toNatTrans
  /-- The transformation of the multiple `r • x` of a 2-morphism is `r` times that of `x`. -/
  map₂_smul {a b : A} {f g : a ⟶ b} (r : k) (x : f ⟶ g) :
    (map₂ (r • x)).toNatTrans = r • (map₂ x).toNatTrans

namespace LinearRepresentation

variable {k : Type uk} [CommRing k] {A : Type u} [Bicategory.{w, v} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] [BicategoryLinear k A]
  (Φ : LinearRepresentation.{w, v, u, v', u'} k A)

instance (a : A) : Preadditive (Φ.obj a) :=
  Φ.preadditive a

instance (a : A) : Linear k (Φ.obj a) :=
  Φ.linear a

instance {a b : A} (f : a ⟶ b) : (Φ.map f).toFunctor.Additive :=
  Φ.map_additive f

instance {a b : A} (f : a ⟶ b) : (Φ.map f).toFunctor.Linear k :=
  Φ.map_linear f

end LinearRepresentation

end CategoryTheory.Bicategory
