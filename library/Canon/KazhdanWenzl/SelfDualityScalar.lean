import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The self-duality scalar of an object of a linear monoidal category

Tuba and Wenzl attach to a self-dual object `X` of a tensor category, with rigidity morphisms
`i : 𝟙 ⟶ X ⊗ X` and `d : X ⊗ X ⟶ 𝟙`, the quantity `d(X) = d ∘ i`, an endomorphism of the unit
object and hence a scalar. Up to a sign it is the categorical dimension of `X`.

* `TubaWenzl.IsSelfDualityScalar k X d`: the scalar `d` is the quantity `d(X)` of `X`.
-/

open CategoryTheory MonoidalCategory

namespace TubaWenzl

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The scalar `d` is the quantity `d(X) = d ∘ i` of the self-dual object `X`: the object `X`
has an exact pairing with itself, and for every such pairing, with coevaluation
`i : 𝟙 ⟶ X ⊗ X` and evaluation `d : X ⊗ X ⟶ 𝟙`, the composite of `i` followed by `d` is the
scalar `d` times the identity of the unit object.

When the tensor product is bilinear and all endomorphisms of `X` are scalar, as for a simple
object of a tensor category over an algebraically closed field, all pairings of `X` with itself
give the same composite, so one pairing computes the scalar: it is `N` for the vector
representation of the orthogonal group of `N × N` complex matrices, and `-2N` for that of the
symplectic group of `2N × 2N` complex matrices.

Convention: a relation between `X` and the scalar, asked of every choice of `i` and `d`, so that `X` has one such scalar at most when the unit object is not zero; for the simple `X` of the source all choices give the same composite; `i` and `d` form an `ExactPairing X X` of Mathlib.

See more: tuba-wenzl-braided p.16 -/
def IsSelfDualityScalar (X : C) (d : k) : Prop :=
  Nonempty (ExactPairing X X) ∧
    ∀ p : ExactPairing X X, p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)

end TubaWenzl
