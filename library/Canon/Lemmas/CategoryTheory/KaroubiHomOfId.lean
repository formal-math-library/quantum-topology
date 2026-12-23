/-
Morphisms of the Karoubi envelope between objects whose idempotents are identities.
-/
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Morphisms of the Karoubi envelope between objects with identity idempotents

An object `(X, 𝟙)` of the Karoubi envelope of a category `C` is the image of the object `X` of
`C`.  Between two such objects, every morphism of `C` is a morphism of the Karoubi envelope.

* `CategoryTheory.Idempotents.Karoubi.homOfId`: the morphism of the Karoubi envelope given by a
  morphism of `C` between two objects whose idempotents are identities.
-/

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type*} [Category C]

/-- The morphism of the Karoubi envelope given by a morphism `η` of `C` between the underlying
objects of two objects whose idempotents are identities. -/
def homOfId {P Q : Karoubi C} (hP : P.p = 𝟙 P.X) (hQ : Q.p = 𝟙 Q.X) (η : P.X ⟶ Q.X) : P ⟶ Q :=
  ⟨η, by rw [hP, hQ, Category.id_comp, Category.comp_id]⟩

/-- The underlying morphism of `homOfId`. -/
@[simp]
theorem homOfId_f {P Q : Karoubi C} (hP : P.p = 𝟙 P.X) (hQ : Q.p = 𝟙 Q.X) (η : P.X ⟶ Q.X) :
    (homOfId hP hQ η).f = η :=
  rfl

end CategoryTheory.Idempotents.Karoubi
