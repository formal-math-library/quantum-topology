/-
Simple self-dual objects with a trivalent vertex, and the monoidal subcategory that they generate.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Trivalent objects

A trivalent object of a linear monoidal category is a simple object `X`, not the unit, that is its
own dual and occurs once in `X ⊗ X`.  The example is the vector representation of `SO(3)`.

* `CategoryTheory.TrivalentObject k C`: the trivalent objects of `C`.
* `CategoryTheory.TrivalentObject.IsObj`, `CategoryTheory.TrivalentObject.IsHom`: the objects and
  the morphisms of the monoidal subcategory that a trivalent object generates.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A **trivalent object** of a `k`-linear monoidal category: a simple object `X` with no morphism
from the unit but zero, a duality of `X` with itself, and nonzero morphisms `X ⟶ X ⊗ X` and
`X ⊗ X ⟶ X`, the second unique up to a scalar.

In the source the category is semisimple and pivotal with the Grothendieck ring of `SO(3)`, and `X`
has the class of the vector representation; here nothing is asked of the other objects.
See more: Etingof–Ostrik, On semisimplification of tensor categories, proof of Theorem A.1, p. 31.
Catalogue: rt-con-monoidal-subcategory-generated-self-dual-trivalent-object. -/
structure TrivalentObject (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] where
  /-- The object `X`. -/
  X : C
  /-- It is simple. -/
  [simple : Simple X]
  /-- It is its own dual, through morphisms `𝟙 ⟶ X ⊗ X` and `X ⊗ X ⟶ 𝟙`. -/
  [pairing : ExactPairing X X]
  /-- The morphism `X ⟶ X ⊗ X`. -/
  comul : X ⟶ X ⊗ X
  /-- The morphism `X ⊗ X ⟶ X`. -/
  mul : X ⊗ X ⟶ X
  /-- `comul` is nonzero. -/
  comul_ne : comul ≠ 0
  /-- `mul` is nonzero. -/
  mul_ne : mul ≠ 0
  /-- `X` is not the unit. -/
  unit_hom (f : 𝟙_ C ⟶ X) : f = 0
  /-- `X` occurs once in `X ⊗ X`. -/
  exists_smul_mul (f : X ⊗ X ⟶ X) : ∃ a : k, f = a • mul

namespace TrivalentObject

attribute [local instance] pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] (T : TrivalentObject k C)

/-- The morphism `𝟙 ⟶ X ⊗ X` of the duality. -/
abbrev coev : 𝟙_ C ⟶ T.X ⊗ T.X := η_ T.X T.X

/-- The morphism `X ⊗ X ⟶ 𝟙` of the duality. -/
abbrev ev : T.X ⊗ T.X ⟶ 𝟙_ C := ε_ T.X T.X

/-- The objects `X^{⊗n}` of `C₀`, in every bracketing.
See more: Etingof–Ostrik, On semisimplification of tensor categories, proof of Theorem A.1, p. 31.
Catalogue: rt-con-monoidal-subcategory-generated-self-dual-trivalent-object. -/
inductive IsObj : C → Prop
  | unit : IsObj (𝟙_ C)
  | self : IsObj T.X
  | tensor {Y Z : C} : IsObj Y → IsObj Z → IsObj (Y ⊗ Z)

/-- The morphisms of `C₀`: `k`-linear combinations of composites and tensor products of the
structure morphisms, identities and coherence isomorphisms of the `X^{⊗n}`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, proof of Theorem A.1, p. 31.
Catalogue: rt-con-monoidal-subcategory-generated-self-dual-trivalent-object. -/
inductive IsHom : ∀ {Y Z : C}, (Y ⟶ Z) → Prop
  | coev : IsHom T.coev
  | ev : IsHom T.ev
  | comul : IsHom T.comul
  | mul : IsHom T.mul
  | id {Y : C} : T.IsObj Y → IsHom (𝟙 Y)
  | assoc {Y Z W : C} : T.IsObj Y → T.IsObj Z → T.IsObj W → IsHom (α_ Y Z W).hom
  | assocInv {Y Z W : C} : T.IsObj Y → T.IsObj Z → T.IsObj W → IsHom (α_ Y Z W).inv
  | leftUnitor {Y : C} : T.IsObj Y → IsHom (λ_ Y).hom
  | leftUnitorInv {Y : C} : T.IsObj Y → IsHom (λ_ Y).inv
  | rightUnitor {Y : C} : T.IsObj Y → IsHom (ρ_ Y).hom
  | rightUnitorInv {Y : C} : T.IsObj Y → IsHom (ρ_ Y).inv
  | comp {Y Z W : C} {f : Y ⟶ Z} {g : Z ⟶ W} : IsHom f → IsHom g → IsHom (f ≫ g)
  | tensor {Y Y' Z Z' : C} {f : Y ⟶ Y'} {g : Z ⟶ Z'} : IsHom f → IsHom g → IsHom (f ⊗ₘ g)
  | zero {Y Z : C} : T.IsObj Y → T.IsObj Z → IsHom (0 : Y ⟶ Z)
  | add {Y Z : C} {f g : Y ⟶ Z} : IsHom f → IsHom g → IsHom (f + g)
  | smul {Y Z : C} (c : k) {f : Y ⟶ Z} : IsHom f → IsHom (c • f)

end TrivalentObject

end CategoryTheory
