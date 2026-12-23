import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Functors with a universal element

A functor to groups is corepresentable if it has an element of which every other one is the image
under a unique map.
-/

open CategoryTheory

namespace ComplementaryLemmas

/-- An element of `F(R)` of which every other one is a unique image represents `F`. -/
theorem isCorepresentable_of_bijective {C : Type*} [Category* C] (F : C ⥤ GrpCat) {R : C}
    (u : F.obj R) (h : ∀ A, Function.Bijective fun f : R ⟶ A => (F.map f).hom u) :
    (F ⋙ forget GrpCat).IsCorepresentable :=
  ⟨R, ⟨{ homEquiv {A} := Equiv.ofBijective _ (h A), homEquiv_comp g f := by simp }⟩⟩

end ComplementaryLemmas
