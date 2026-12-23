import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

/-!
# A symmetric monoidal category inside its category of operators

The objects and morphisms of a symmetric monoidal category are the sequences with one member and the
morphisms between them over the identity.
-/

universe v w

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- An object of a symmetric monoidal category, as a sequence with one member. -/
def single (X : C) : SymmetricOperators C := ⟨1, fun _ => X⟩

/-- A morphism of a symmetric monoidal category, between sequences with one member. -/
noncomputable def singleMap {X Y : C} (f : X ⟶ Y) : single X ⟶ single Y :=
  ⟨𝟙 _, fun j => fibreTensorIdHom (fun _ => X) j ≫ f⟩

end ComplementaryLemmas.SymmetricCoherence
