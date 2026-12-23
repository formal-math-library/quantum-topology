import Canon.CategoryTheory.Products.ProductCategory
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Tests for the product category

The generators of the source's presentation are `genFst f y`, written `f × y` there, and
`genSnd x g`, written `x × g`.

* The objects are the ordered pairs, a morphism is a pair of morphisms, and identities and
  composition are coordinatewise.
* The four families of relations of the presentation hold, in particular the squares commute.
* Every morphism is a composite of one generator of each kind, in a unique way, so that the
  relations generate all relations between the generators.
* A functor out of the product is determined by its values on the generators, and functors out
  of the product are the functors of two variables.
* In the product of the two ordered sets `{0 < 1}` there is exactly one morphism from `(0, 0)` to
  `(1, 1)`, so the two ways round the square agree, and there is none from `(1, 0)` to `(0, 1)`.
-/

namespace CategoryTheory.ProductCategorySanity

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The product category is the category structure that Mathlib puts on `C × D`, so that the
usual notation for morphisms of `C × D` refers to it. -/
theorem productCategory_eq : productCategory C D = prod' C D :=
  rfl

/-- A morphism of the product category from `X` to `Y` is a pair of a morphism between the first
coordinates and a morphism between the second coordinates. -/
theorem productCategory_hom (X Y : C × D) :
    (productCategory C D).Hom X Y = ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) :=
  rfl

/-- The identity of an object of the product category is the pair of the identities. -/
theorem productCategory_id (X : C × D) : (productCategory C D).id X = (𝟙 X.1, 𝟙 X.2) :=
  rfl

/-- Composition in the product category is coordinatewise. -/
theorem productCategory_comp {X Y Z : C × D} (φ : (productCategory C D).Hom X Y)
    (ψ : (productCategory C D).Hom Y Z) :
    (productCategory C D).comp φ ψ = (φ.1 ≫ ψ.1, φ.2 ≫ ψ.2) :=
  rfl

/-- The generator `f × y` of the presentation of the product category: the morphism `f` in the
first coordinate and the identity of `y` in the second. -/
def genFst {x x' : C} (f : x ⟶ x') (y : D) : (productCategory C D).Hom (x, y) (x', y) :=
  (f, 𝟙 y)

/-- The generator `x × g` of the presentation of the product category: the identity of `x` in the
first coordinate and the morphism `g` in the second. -/
def genSnd (x : C) {y y' : D} (g : y ⟶ y') : (productCategory C D).Hom (x, y) (x, y') :=
  (𝟙 x, g)

/-- Relation (i): the generators `f × y` compose as the morphisms `f` do. -/
theorem comp_genFst_genFst {x x' x'' : C} (f' : x ⟶ x') (f : x' ⟶ x'') (y : D) :
    (productCategory C D).comp (genFst f' y) (genFst f y) = genFst (f' ≫ f) y :=
  Prod.ext rfl (Category.comp_id _)

/-- Relation (ii): the generators `x × g` compose as the morphisms `g` do. -/
theorem comp_genSnd_genSnd (x : C) {y y' y'' : D} (g' : y ⟶ y') (g : y' ⟶ y'') :
    (productCategory C D).comp (genSnd x g') (genSnd x g) = genSnd x (g' ≫ g) :=
  Prod.ext (Category.comp_id _) rfl

/-- Relation (iii): the square of a morphism of `C` and a morphism of `D` commutes. -/
theorem comp_genFst_genSnd {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    (productCategory C D).comp (genFst f y) (genSnd x' g) =
      (productCategory C D).comp (genSnd x g) (genFst f y') :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Relation (iv): the generators at identities are the identities of the product category. -/
theorem genFst_id (x : C) (y : D) :
    genFst (𝟙 x) y = (productCategory C D).id (x, y) ∧
      genSnd x (𝟙 y) = (productCategory C D).id (x, y) :=
  ⟨rfl, rfl⟩

/-- Every morphism of the product category is a generator of the first kind followed by a
generator of the second kind, for exactly one pair of a morphism of `C` and a morphism of `D`.
So the morphisms from `(x, y)` to `(x', y')` are the pairs of morphisms, and the four families of
relations generate all relations between the generators. -/
theorem existsUnique_comp_genFst_genSnd {x x' : C} {y y' : D}
    (φ : (productCategory C D).Hom (x, y) (x', y')) :
    ∃! p : (x ⟶ x') × (y ⟶ y'),
      φ = (productCategory C D).comp (genFst p.1 y) (genSnd x' p.2) := by
  have key : ∀ p : (x ⟶ x') × (y ⟶ y'),
      (productCategory C D).comp (genFst p.1 y) (genSnd x' p.2) = (p.1, p.2) := fun p =>
    Prod.ext (Category.comp_id _) (Category.id_comp _)
  refine ⟨(φ.1, φ.2), (key _).symm, fun p hp => ?_⟩
  rw [hp, key]

/-- A functor out of the product category is determined by its values on the objects and on the
two kinds of generators. -/
theorem functor_ext_generators {E : Type u₃} [Category.{v₃} E]
    (F G : @Functor (C × D) (productCategory C D) E _) (hobj : ∀ X, F.obj X = G.obj X)
    (h₁ : ∀ {x x' : C} (f : x ⟶ x') (y : D),
      F.map (genFst f y) = eqToHom (hobj _) ≫ G.map (genFst f y) ≫ eqToHom (hobj _).symm)
    (h₂ : ∀ (x : C) {y y' : D} (g : y ⟶ y'),
      F.map (genSnd x g) = eqToHom (hobj _) ≫ G.map (genSnd x g) ≫ eqToHom (hobj _).symm) :
    F = G := by
  refine Functor.ext hobj fun X Y φ => ?_
  have hφ : φ = (productCategory C D).comp (genFst φ.1 X.2) (genSnd Y.1 φ.2) :=
    Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
  rw [hφ]
  change F.map (genFst φ.1 X.2 ≫ genSnd Y.1 φ.2) =
    eqToHom (hobj X) ≫ G.map (genFst φ.1 X.2 ≫ genSnd Y.1 φ.2) ≫ eqToHom (hobj Y).symm
  rw [F.map_comp, G.map_comp, h₁, h₂]
  simp

/-- Functors out of the product category are the functors of two variables. -/
theorem nonempty_currying (E : Type u₃) [Category.{v₃} E] :
    Nonempty ((C ⥤ D ⥤ E) ≌ @Functor (C × D) (productCategory C D) E _) :=
  ⟨Functor.currying⟩

/-- In the product of two copies of the ordered set `{0 < 1}` there is exactly one morphism from
`(0, 0)` to `(1, 1)`. -/
theorem nonempty_unique_hom_fin_two :
    Nonempty (Unique ((productCategory (Fin 2) (Fin 2)).Hom (0, 0) (1, 1))) :=
  ⟨{ default := (homOfLE (by decide), homOfLE (by decide))
     uniq := fun φ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }⟩

/-- In the product of two copies of the ordered set `{0 < 1}` there is no morphism from `(1, 0)`
to `(0, 1)`. -/
theorem isEmpty_hom_fin_two : IsEmpty ((productCategory (Fin 2) (Fin 2)).Hom (1, 0) (0, 1)) :=
  ⟨fun φ => absurd (leOfHom φ.1) (by decide)⟩

end CategoryTheory.ProductCategorySanity
