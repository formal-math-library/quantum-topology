/-
Invertible objects of a braided fusion category as tensor automorphisms of the identity functor.
-/
import Canon.FurtherTheorems.InvertiblePairing
import Canon.FurtherTheorems.InvertiblePairing.CharacterIdentification
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.UniversalGrading
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement: invertible objects pair with the universal grading group

The invertible objects of a braided fusion category act by tensor automorphisms of the identity
functor. So they pair with the universal grading group, perfectly if the braiding is
non-degenerate.
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory MonoidalCategory TensorCat

universe w w₁ v u

/-- Let `C` be a braided fusion category over an algebraically closed field `k` of characteristic
zero. An invertible object `X` has a dual `X'` with invertible coevaluation, and they define the
automorphism `α(X)` of the identity functor. It is a tensor automorphism, and `a : X ↦ α(X)` is a
homomorphism from the group of isomorphism classes of invertible objects to the group of tensor
automorphisms of the identity functor. If `C` is non-degenerate, `a` is an isomorphism.

Through the canonical identification of the tensor automorphisms of the identity functor with the
characters of the universal grading group `U`, which act on the objects of degree `u` by the value of
the character at `u`, the homomorphism `a` is a pairing of the group of invertible objects with `U`.
If `C` is non-degenerate, it is perfect.

Catalogue: qt-thm-w-part-gelaki-nikshych-universal-grading-1 -/
theorem exists_monoidHom_aut_id (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    [BraidedCategory C] :
    ∃ a : InvertibleClasses C →* Aut (LaxMonoidalFunctor.of (𝟭 C)),
      (∀ (x : InvertibleClasses C) (X X' : C) [ExactPairing X X'] [IsIso (η_ X X')],
        toSkeleton X = x → (a x).hom.hom = (identityAut X X').hom) ∧
      (HasTrivialMugerCenter C → Function.Bijective a) ∧
      (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
      ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
        ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ), IsCharacterIdentification γ e ∧
          (HasTrivialMugerCenter C → IsPerfect (e.toMonoidHom.comp a)) := sorry

end FurtherTheorems.InvertiblePairing
