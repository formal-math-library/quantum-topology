/-
Tensor automorphisms of the identity functor as characters of a grading group.
-/
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor automorphisms of the identity functor as characters

A tensor automorphism of the identity functor of a fusion category is a scalar on the objects of
each degree of the universal grading, and these scalars are the values of a character of the
universal grading group.

## Main definition

* `FurtherTheorems.InvertiblePairing.IsCharacterIdentification γ e`: the isomorphism `e` is the
  canonical identification of the tensor automorphisms of the identity functor with the characters
  of the group of the grading `γ`.
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory TensorCat

universe w w₁ v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type w₁} [Group U]

/-- An isomorphism `e` from the group of tensor automorphisms of the identity functor of `C` to the
group of characters of `U` is the canonical identification for a grading `γ` of `C` by `U` when every
tensor automorphism `ψ` is multiplication by the scalar `e ψ u` on the objects of degree `u`.

See more: dgno-braided-fusion-i p.7
See more: dgno-braided-fusion-i p.28
Convention: the grading is any one; if it is the universal grading of a fusion category over an algebraically closed field, exactly one isomorphism is the canonical identification. -/
def IsCharacterIdentification (γ : Grading U C)
    (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ)) : Prop :=
  ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : U) (Y : C), γ.component u Y →
    ψ.hom.hom.app Y = ((e ψ u : kˣ) : k) • 𝟙 Y

end FurtherTheorems.InvertiblePairing
