import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Semistrict monoidal 2-categories (Gray monoids)

A semistrict monoidal 2-category, or Gray monoid, is a strict 2-category with an identity
object, strict 2-functors of left and right tensor product by every object, and an invertible
interchange 2-morphism for every pair of 1-morphisms.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal B`: the structure of a Gray monoid on a strict
  bicategory `B`.
-/

namespace CategoryTheory.Bicategory

universe w v u

/-- A *semistrict monoidal 2-category* (a *Gray monoid*) on a strict 2-category `B`: an identity
object `tensorUnit`; for every object `A` the strict 2-functors `L_A` and `R_A` of left and right
tensor product by `A`, whose common value `L_A(X) = R_X(A)` on objects is `tensorObj A X` and
whose values on the 1- and 2-morphisms from `X` to `Y` are the functors `tensorLeft A` and
`tensorRight A`; and for 1-morphisms `f : A ⟶ A'` and `g : X ⟶ X'` the interchange
2-isomorphism `interchange f g` from `(f ⊗ X') ∘ (A ⊗ g)` to `(A' ⊗ g) ∘ (f ⊗ X)`.  Tensoring
with the identity object is the identity 2-functor, `L_A ∘ L_{A'} = L_{A ⊗ A'}`,
`R_{A'} ∘ R_A = R_{A ⊗ A'}` and `L_A ∘ R_{A'} = R_{A'} ∘ L_A`; the interchange 2-isomorphism of an
identity 1-morphism with any 1-morphism is an identity, it is compatible with composition and
natural in each argument, and `φ_{A ⊗ g, h} = A ⊗ φ_{g, h}`, `φ_{f ⊗ X, h} = φ_{f, X ⊗ h}`,
`φ_{f, g ⊗ C} = φ_{f, g} ⊗ C`.  On the 2-category with one object of a strict monoidal category it
is the same as a braiding of that category
(`CategoryTheory.Bicategory.SemistrictMonoidal.exists_equiv_braidedCategory`).

See more: standard textbooks
Convention: `≫` composes in diagrammatic order, so the source's `(f ⊗ X') ∘ (A ⊗ g)` is `(tensorLeft A).obj g ≫ (tensorRight X').obj f`. Equalities of 2-functors are stated for the functors on the categories of 1-morphisms, as heterogeneous equalities over the equalities of objects. -/
structure SemistrictMonoidal (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] where
  /-- The tensor product `A ⊗ X` of two objects, the value of `L_A` at `X` and of `R_X` at
  `A`. -/
  tensorObj : B → B → B
  /-- The identity object `I`. -/
  tensorUnit : B
  /-- The left tensor product `L_A` by an object `A` on 1- and 2-morphisms. -/
  tensorLeft (A : B) {X Y : B} : (X ⟶ Y) ⥤ (tensorObj A X ⟶ tensorObj A Y)
  /-- The right tensor product `R_A` by an object `A` on 1- and 2-morphisms. -/
  tensorRight (A : B) {X Y : B} : (X ⟶ Y) ⥤ (tensorObj X A ⟶ tensorObj Y A)
  tensorLeft_id (A X : B) : (tensorLeft A).obj (𝟙 X) = 𝟙 (tensorObj A X)
  tensorLeft_comp (A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorLeft A).obj (f ≫ g) = (tensorLeft A).obj f ≫ (tensorLeft A).obj g
  tensorLeft_whiskerLeft (A : B) {X Y Z : B} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    (tensorLeft A).map (f ◁ β) = eqToHom (tensorLeft_comp A f g) ≫
      ((tensorLeft A).obj f ◁ (tensorLeft A).map β) ≫ eqToHom (tensorLeft_comp A f g').symm
  tensorLeft_whiskerRight (A : B) {X Y Z : B} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    (tensorLeft A).map (α ▷ g) = eqToHom (tensorLeft_comp A f g) ≫
      ((tensorLeft A).map α ▷ (tensorLeft A).obj g) ≫ eqToHom (tensorLeft_comp A f' g).symm
  tensorRight_id (A X : B) : (tensorRight A).obj (𝟙 X) = 𝟙 (tensorObj X A)
  tensorRight_comp (A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorRight A).obj (f ≫ g) = (tensorRight A).obj f ≫ (tensorRight A).obj g
  tensorRight_whiskerLeft (A : B) {X Y Z : B} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    (tensorRight A).map (f ◁ β) = eqToHom (tensorRight_comp A f g) ≫
      ((tensorRight A).obj f ◁ (tensorRight A).map β) ≫ eqToHom (tensorRight_comp A f g').symm
  tensorRight_whiskerRight (A : B) {X Y Z : B} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    (tensorRight A).map (α ▷ g) = eqToHom (tensorRight_comp A f g) ≫
      ((tensorRight A).map α ▷ (tensorRight A).obj g) ≫ eqToHom (tensorRight_comp A f' g).symm
  tensorObj_unit_left (A : B) : tensorObj tensorUnit A = A
  tensorObj_unit_right (A : B) : tensorObj A tensorUnit = A
  tensorObj_assoc (A X Y : B) : tensorObj (tensorObj A X) Y = tensorObj A (tensorObj X Y)
  tensorLeft_unit (X Y : B) : HEq (tensorLeft tensorUnit (X := X) (Y := Y)) (𝟭 (X ⟶ Y))
  tensorRight_unit (X Y : B) : HEq (tensorRight tensorUnit (X := X) (Y := Y)) (𝟭 (X ⟶ Y))
  tensorLeft_tensorLeft (A A' X Y : B) :
    HEq (tensorLeft A' (X := X) (Y := Y) ⋙ tensorLeft A)
      (tensorLeft (tensorObj A A') (X := X) (Y := Y))
  tensorRight_tensorRight (A A' X Y : B) :
    HEq (tensorRight A (X := X) (Y := Y) ⋙ tensorRight A')
      (tensorRight (tensorObj A A') (X := X) (Y := Y))
  tensorLeft_tensorRight (A A' X Y : B) :
    HEq (tensorRight A' (X := X) (Y := Y) ⋙ tensorLeft A)
      (tensorLeft A (X := X) (Y := Y) ⋙ tensorRight A')
  /-- The interchange 2-isomorphism `φ_{f, g}` from `(f ⊗ X') ∘ (A ⊗ g)` to
  `(A' ⊗ g) ∘ (f ⊗ X)`. -/
  interchange {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    (tensorLeft A).obj g ≫ (tensorRight X').obj f ≅ (tensorRight X).obj f ≫ (tensorLeft A').obj g
  interchange_id_left (A : B) {X X' : B} (g : X ⟶ X') :
    (interchange (𝟙 A) g).hom = eqToHom (by
      rw [tensorRight_id, tensorRight_id, Strict.comp_id, Strict.id_comp])
  interchange_id_right {A A' : B} (f : A ⟶ A') (X : B) :
    (interchange f (𝟙 X)).hom = eqToHom (by
      rw [tensorLeft_id, tensorLeft_id, Strict.comp_id, Strict.id_comp])
  interchange_comp_left {A A' A'' X X' : B} (f : A ⟶ A') (f' : A' ⟶ A'') (g : X ⟶ X') :
    (interchange (f ≫ f') g).hom = eqToHom (by rw [tensorRight_comp]) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (tensorRight X').obj f') ≫ (α_ _ _ _).hom ≫
      ((tensorRight X).obj f ◁ (interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [tensorRight_comp])
  interchange_comp_right {A A' X X' X'' : B} (f : A ⟶ A') (g : X ⟶ X') (g' : X' ⟶ X'') :
    (interchange f (g ≫ g')).hom = eqToHom (by rw [tensorLeft_comp]) ≫ (α_ _ _ _).hom ≫
      ((tensorLeft A).obj g ◁ (interchange f g').hom) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (tensorLeft A').obj g') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [tensorLeft_comp])
  interchange_naturality_left {A A' X X' : B} {f f' : A ⟶ A'} (α : f ⟶ f') (g : X ⟶ X') :
    ((tensorLeft A).obj g ◁ (tensorRight X').map α) ≫ (interchange f' g).hom =
      (interchange f g).hom ≫ ((tensorRight X).map α ▷ (tensorLeft A').obj g)
  interchange_naturality_right {A A' X X' : B} (f : A ⟶ A') {g g' : X ⟶ X'} (β : g ⟶ g') :
    ((tensorLeft A).map β ▷ (tensorRight X').obj f) ≫ (interchange f g').hom =
      (interchange f g).hom ≫ ((tensorRight X).obj f ◁ (tensorLeft A').map β)
  interchange_tensorLeft (A : B) {X X' Y Y' : B} (g : X ⟶ X') (h : Y ⟶ Y') :
    HEq (interchange ((tensorLeft A).obj g) h).hom ((tensorLeft A).map (interchange g h).hom)
  interchange_tensorRight_tensorLeft (X : B) {A A' Y Y' : B} (f : A ⟶ A') (h : Y ⟶ Y') :
    HEq (interchange ((tensorRight X).obj f) h).hom (interchange f ((tensorLeft X).obj h)).hom
  interchange_tensorRight (C : B) {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    HEq (interchange f ((tensorRight C).obj g)).hom ((tensorRight C).map (interchange f g).hom)

end CategoryTheory.Bicategory
