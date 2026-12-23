import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

universe v u

namespace CategoryTheory.Endofunctor.Coalgebra

open Limits

variable {A : Type u} [Category.{v} A] [Preadditive A] {T : A ⥤ A}

/-- A homotopy between two morphisms `f g : (X, d) ⟶ (X', d')` of differential objects in an
additive category with translation `(A, T)`: an `A`-morphism `s : T X ⟶ X'` with
`d' s + (T s)(T d) = T f - T g` as morphisms `T X ⟶ T X'`. The translation `T` is additive, as
the source requires; for a non-additive `T` (a constant one) even the identity need not be
homotopic to itself.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (Additive categories with translation).
Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
structure Homotopy [T.Additive] {X Y : Coalgebra T} (f g : X ⟶ Y) where
  /-- The homotopy `s : T X ⟶ X'`. -/
  hom : T.obj X.V ⟶ Y.V
  /-- The homotopy identity `d' s + (T s)(T d) = T f - T g`. -/
  comm : hom ≫ Y.str + T.map X.str ≫ T.map hom = T.map f.f - T.map g.f

/-- Two morphisms of differential objects are homotopic if there is a homotopy between them.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (Additive categories with translation).
Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
def Homotopic [T.Additive] {X Y : Coalgebra T} (f g : X ⟶ Y) : Prop :=
  Nonempty (Homotopy f g)

/-- A morphism `f` of differential objects is called a homotopy equivalence when some morphism `g`
of differential objects in the other direction has both `g ∘ f` and `f ∘ g` homotopic to the
identities.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (Additive categories with translation).
Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
def IsHomotopyEquivalence [T.Additive] {X Y : Coalgebra T} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Homotopic (f ≫ g) (𝟙 X) ∧ Homotopic (g ≫ f) (𝟙 Y)

/-- A morphism `f` of differential objects is a cofibration if its underlying `A`-morphism
has a complement: there are an object `C` and an `A`-morphism `g : C ⟶ X'` such that
`(f, g) : X ⊞ C ⟶ X'` is an isomorphism.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (Additive categories with translation).
Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
def IsCofibration [HasBinaryBiproducts A] {X Y : Coalgebra T} (f : X ⟶ Y) : Prop :=
  ∃ (C : A) (g : C ⟶ Y.V), IsIso (biprod.desc f.f g)

variable (T) in
/-- The shift functor on differential objects: `(X, d)[1] = (T X, -T d)` on objects and
`f[1] = T f` on morphisms.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (3)-(4).
Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
def shift : Coalgebra T ⥤ Coalgebra T where
  obj X := ⟨T.obj X.V, -T.map X.str⟩
  map f :=
    { f := T.map f.f
      h := by simp only [Preadditive.neg_comp, Preadditive.comp_neg, ← T.map_comp, f.h] }
  map_id X := by ext; exact T.map_id X.V
  map_comp f g := by ext; exact T.map_comp f.f g.f

/-- The mapping cone of a morphism `f` of differential objects: the differential object
`X' ⊞ T X` with differential `(x', x) ↦ (d' x' + (T f) x, -(T d) x)`.

See more: Schwede, Symmetric spectra, Exercise E.IV.10 (3)-(4).
Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
noncomputable def mappingCone [HasBinaryBiproducts A] {X Y : Coalgebra T} (f : X ⟶ Y) :
    Coalgebra T where
  V := Y.V ⊞ T.obj X.V
  str := biprod.desc (Y.str ≫ T.map biprod.inl)
    (T.map f.f ≫ T.map biprod.inl - T.map X.str ≫ T.map biprod.inr)

/-- The underlying object of the shift. -/
@[simp]
lemma shift_obj_V (X : Coalgebra T) : ((shift T).obj X).V = T.obj X.V := rfl

/-- The differential of the shift. -/
@[simp]
lemma shift_obj_str (X : Coalgebra T) : ((shift T).obj X).str = -T.map X.str := rfl

/-- The underlying morphism of the shift of a morphism. -/
@[simp]
lemma shift_map_f {X Y : Coalgebra T} (f : X ⟶ Y) : ((shift T).map f).f = T.map f.f := rfl

/-- The underlying object of the mapping cone. -/
@[simp]
lemma mappingCone_V [HasBinaryBiproducts A] {X Y : Coalgebra T} (f : X ⟶ Y) :
    (mappingCone f).V = (Y.V ⊞ T.obj X.V) := rfl

end CategoryTheory.Endofunctor.Coalgebra
