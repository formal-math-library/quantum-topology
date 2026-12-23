import Canon.AlgebraicGeometry.Perverse.Mixed
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Inverse images along a commutative square

## Main definitions

* `ComplementaryLemmas.inverseImageSquare`: the two inverse images along a commutative square agree.
-/

universe v₁ u₁ v u

open CategoryTheory

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] (D : PullbackTensorFormalism.{v₁, u₁} C)

/-- For a morphism `f : Y ⟶ X` and endomorphisms `a` of `X` and `b` of `Y` with `b ≫ f = f ≫ a`, the
comparison of `f^* a^*` with `b^* f^*`: both are inverse images along the same composite. -/
noncomputable def inverseImageSquare {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {f : Y ⟶ X}
    (h : b ≫ f = f ≫ a) :
    D.inverseImage a ⋙ D.inverseImage f ≅ D.inverseImage f ⋙ D.inverseImage b :=
  Cat.Hom.toNatIso (D.sheaves.isoMapOfCommSq ⟨congrArg (fun g => g.op.toLoc) h.symm⟩)

end ComplementaryLemmas
