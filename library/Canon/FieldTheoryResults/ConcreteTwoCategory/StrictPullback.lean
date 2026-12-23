/-
The strict fibre product of two functors.
-/
import Mathlib.CategoryTheory.EqToHom

/-!
# The strict fibre product of two functors

Its objects are the pairs of objects with one image, its morphisms the pairs of morphisms with one
image. It is the pullback in the category of categories.

## Main definitions

* `FieldTheoryResults.StrictPullback`: the strict fibre product of categories.
-/

namespace FieldTheoryResults

open CategoryTheory

/-- An object of the strict fibre product of two functors: two objects with one image.

See more: standard textbooks -/
@[ext]
structure StrictPullback {A B C : Type*} [Category A] [Category B] [Category C] (F : A ⥤ B)
    (G : C ⥤ B) where
  /-- The first object. -/
  fst : A
  /-- The second object. -/
  snd : C
  /-- Their images are equal. -/
  eq : F.obj fst = G.obj snd

namespace StrictPullback

variable {A B C : Type*} [Category A] [Category B] [Category C] {F : A ⥤ B} {G : C ⥤ B}

/-- A morphism of the strict fibre product: two morphisms with one image.

See more: standard textbooks -/
@[ext]
structure Hom (x y : StrictPullback F G) where
  /-- The first morphism. -/
  fst : x.fst ⟶ y.fst
  /-- The second morphism. -/
  snd : x.snd ⟶ y.snd
  /-- Their images are equal. -/
  w : F.map fst ≫ eqToHom y.eq = eqToHom x.eq ≫ G.map snd := by cat_disch

attribute [reassoc (attr := simp)] Hom.w

/-- The strict fibre product is a category, componentwise. -/
@[simps]
instance : Category (StrictPullback F G) where
  Hom := Hom
  id x := { fst := 𝟙 x.fst, snd := 𝟙 x.snd }
  comp f g := { fst := f.fst ≫ g.fst, snd := f.snd ≫ g.snd }

/-- Morphisms with equal components are equal. -/
@[ext]
theorem hom_ext {x y : StrictPullback F G} {f g : x ⟶ y} (h₁ : f.fst = g.fst)
    (h₂ : f.snd = g.snd) : f = g :=
  Hom.ext h₁ h₂

variable (F G)

/-- The first projection. -/
@[simps]
def π₁ : StrictPullback F G ⥤ A where
  obj x := x.fst
  map f := f.fst

/-- The second projection. -/
@[simps]
def π₂ : StrictPullback F G ⥤ C where
  obj x := x.snd
  map f := f.snd

end StrictPullback

end FieldTheoryResults
