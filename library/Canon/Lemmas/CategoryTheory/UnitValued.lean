/-
Functors with all values the unit object.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Functors whose values are the unit object

Let `D` be a monoidal category.  An assignment `φ` of an endomorphism of the unit object of `D`
to every morphism of a category `C`, which takes identities to the identity and composites to
composites, is a functor `C ⥤ D` with all values the unit object.  When `C` is monoidal, `φ`
takes tensor products to composites and the associators and unitors of `C` to the identity, this
functor is monoidal: its unit comparison is the identity and its tensor comparisons are the
unitor `𝟙_ D ⊗ 𝟙_ D ≅ 𝟙_ D`.  When moreover `C` and `D` are braided and `φ` takes the braidings
of `C` to the identity, the functor is braided.

## Main definitions

* `CategoryTheory.Functor.unitValued φ hid hcomp`: the functor.
* `CategoryTheory.Functor.unitValuedCore`: its monoidal structure.
* `CategoryTheory.Functor.unitValuedBraided`: its braided monoidal structure.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The functor `C ⥤ D` with all values the unit object of `D` which sends a morphism `f` to the
endomorphism `φ f` of the unit object: here `φ` takes identities to the identity and composites
to composites. -/
def unitValued (φ : ∀ {X Y : C}, (X ⟶ Y) → (𝟙_ D ⟶ 𝟙_ D)) (hid : ∀ X : C, φ (𝟙 X) = 𝟙 (𝟙_ D))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), φ (f ≫ g) = φ f ≫ φ g) : C ⥤ D where
  obj _ := 𝟙_ D
  map f := φ f
  map_id := hid
  map_comp := hcomp

variable [MonoidalCategory C] (φ : ∀ {X Y : C}, (X ⟶ Y) → (𝟙_ D ⟶ 𝟙_ D))
  (hid : ∀ X : C, φ (𝟙 X) = 𝟙 (𝟙_ D))
  (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), φ (f ≫ g) = φ f ≫ φ g)

/-- The monoidal structure of a functor with all values the unit object, for an assignment `φ`
which takes tensor products to composites and the associators and unitors to the identity: the
unit comparison is the identity and every tensor comparison is the unitor
`𝟙_ D ⊗ 𝟙_ D ≅ 𝟙_ D`. -/
def unitValuedCore
    (htensor : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), φ (f ⊗ₘ g) = φ f ≫ φ g)
    (hassoc : ∀ X Y Z : C, φ (α_ X Y Z).hom = 𝟙 (𝟙_ D))
    (hleft : ∀ X : C, φ (λ_ X).hom = 𝟙 (𝟙_ D)) (hright : ∀ X : C, φ (ρ_ X).hom = 𝟙 (𝟙_ D)) :
    (unitValued φ hid hcomp).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ (𝟙_ D)
  μIso_hom_natural_left {X Y} f X' := by
    have e : φ (f ▷ X') = φ f := by rw [← tensorHom_id, htensor, hid, Category.comp_id]
    change φ f ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ φ (f ▷ X')
    rw [e, unitors_equal, rightUnitor_naturality]
  μIso_hom_natural_right {X Y} X' f := by
    have e : φ (X' ◁ f) = φ f := by rw [← id_tensorHom, htensor, hid, Category.id_comp]
    change 𝟙_ D ◁ φ f ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ φ (X' ◁ f)
    rw [e, leftUnitor_naturality]
  associativity X Y Z := by
    change (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ φ (α_ X Y Z).hom =
      (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [hassoc, Category.comp_id]
    monoidal
  left_unitality X := by
    change (λ_ (𝟙_ D)).hom = 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ φ (λ_ X).hom
    rw [hleft, Category.comp_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  right_unitality X := by
    change (ρ_ (𝟙_ D)).hom = 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ φ (ρ_ X).hom
    rw [hright, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, unitors_equal]

/-- The braided monoidal structure of a functor with all values the unit object, for an
assignment `φ` which takes tensor products to composites and the associators, unitors and
braidings to the identity. -/
@[reducible]
def unitValuedBraided [BraidedCategory C] [BraidedCategory D]
    (htensor : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), φ (f ⊗ₘ g) = φ f ≫ φ g)
    (hassoc : ∀ X Y Z : C, φ (α_ X Y Z).hom = 𝟙 (𝟙_ D))
    (hleft : ∀ X : C, φ (λ_ X).hom = 𝟙 (𝟙_ D)) (hright : ∀ X : C, φ (ρ_ X).hom = 𝟙 (𝟙_ D))
    (hbraid : ∀ X Y : C, φ (β_ X Y).hom = 𝟙 (𝟙_ D)) : (unitValued φ hid hcomp).Braided where
  toMonoidal := (unitValuedCore φ hid hcomp htensor hassoc hleft hright).toMonoidal
  braided X Y := by
    change (λ_ (𝟙_ D)).hom ≫ φ (β_ X Y).hom = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [hbraid, Category.comp_id, braiding_leftUnitor, unitors_equal]

end CategoryTheory.Functor
