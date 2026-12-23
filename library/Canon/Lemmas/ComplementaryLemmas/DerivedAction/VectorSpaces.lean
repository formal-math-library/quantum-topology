/-
The action of vector spaces on the derived category of vector spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.DerivedAction.Exact
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Vector spaces act on complexes of vector spaces

Vector spaces over a field act on the derived category of vector spaces by the tensor product.

## Main definitions

* `ComplementaryLemmas.DerivedAction.vectorSpaceAction`: the action.

## Main results

* `ComplementaryLemmas.DerivedAction.preservesCoproducts_vectorSpaces`,
  `ComplementaryLemmas.DerivedAction.exists_distinguished_vectorSpaces`: the action keeps coproducts and
  turns short exact sequences into distinguished triangles.
-/

noncomputable section

universe t u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction DerivedCategory Pretriangulated

namespace ComplementaryLemmas.DerivedAction

variable (k : Type u) [Field k] [HasDerivedCategory.{t} (ModuleCat.{u} k)]

instance (V : ModuleCat.{u} k) :
    ((curriedAction (ModuleCat.{u} k) (ModuleCat.{u} k)).obj V).Additive :=
  inferInstanceAs (tensorLeft V).Additive

instance (V : ModuleCat.{u} k) :
    PreservesFiniteLimits ((curriedAction (ModuleCat.{u} k) (ModuleCat.{u} k)).obj V) :=
  inferInstanceAs (PreservesFiniteLimits (tensorLeft V))

instance (V : ModuleCat.{u} k) :
    PreservesFiniteColimits ((curriedAction (ModuleCat.{u} k) (ModuleCat.{u} k)).obj V) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft V))

instance (V : ModuleCat.{u} k) :
    ((curriedAction (ModuleCat.{u} k) (ModuleCat.{u} k)).flip.obj V).Additive :=
  inferInstanceAs (tensorRight V).Additive

/-- **Vector spaces act on the derived category of vector spaces.** -/
@[instance_reducible]
def vectorSpaceAction :
    MonoidalLeftAction (ModuleCat.{u} k) (DerivedCategory (ModuleCat.{u} k)) :=
  derivedAction (ModuleCat.{u} k) (ModuleCat.{u} k)

variable {k}

/-- The action keeps coproducts of vector spaces. -/
theorem preservesCoproducts_vectorSpaces (J : Type u) (X : DerivedCategory (ModuleCat.{u} k)) :
    letI := vectorSpaceAction k
    PreservesColimitsOfShape (Discrete J)
      ((curriedAction (ModuleCat.{u} k) (DerivedCategory (ModuleCat.{u} k))).flip.obj X) :=
  have (V : ModuleCat.{u} k) : PreservesColimitsOfShape (Discrete J)
      ((curriedAction (ModuleCat.{u} k) (ModuleCat.{u} k)).flip.obj V) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (tensorRight V))
  preservesCoproducts J X

/-- Short exact sequences of vector spaces act as distinguished triangles. -/
theorem exists_distinguished_vectorSpaces {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact)
    (X : DerivedCategory (ModuleCat.{u} k)) :
    letI := vectorSpaceAction k
    ∃ δ : S.X₃ ⊙ₗ X ⟶ (S.X₁ ⊙ₗ X)⟦(1 : ℤ)⟧,
      Triangle.mk (S.f ⊵ₗ X) (S.g ⊵ₗ X) δ ∈ distTriang (DerivedCategory (ModuleCat.{u} k)) :=
  exists_distinguished (fun V => hS.map_of_exact (tensorRight V)) X

end ComplementaryLemmas.DerivedAction
