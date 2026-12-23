/-
The simple object labelled by the diagram `[2, 1]` in a category of orthogonal or symplectic type.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple

/-!
# The object of the diagram `[2, 1]`

In the categories of orthogonal and symplectic type of Tuba and Wenzl the simple objects are
labelled by Young diagrams, and the tensor product with the object `V` of the one-box diagram adds
or removes a box. `TubaWenzl.IsHookObject V W` says that the object `W` has the label `[2, 1]`.
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TubaWenzl

/-- Let `V` be the simple object of the diagram with one box. The object `W` is **labelled by the
diagram `[2, 1]`** if it is simple, is not isomorphic to `V`, and occurs in the tensor products with
`V` of two simple objects `Y` and `Z` that are not isomorphic and occur in `V ⊗ V`.

The tensor product with `V` adds or removes one box. So `Y` and `Z` have the labels `[2]` and
`[1, 1]`, as the unit object has only `V` in its product with `V`, and the diagrams one box away
from both are `[1]` and `[2, 1]`. In particular `W` occurs in the third tensor power of `V`.

Convention: the label is read off from the tensor products with the vector object, so that it applies to quantum groups of type B and D as well, whose simple objects are labelled by weights: for `𝔰𝔬_N` with `5 ≤ N` that of `W` is `2ε₁ + ε₂`.

See more: tuba-wenzl-braided p.14
See more: tuba-wenzl-braided p.15 -/
def IsHookObject {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    (V W : C) : Prop :=
  Simple W ∧ IsEmpty (W ≅ V) ∧ ∃ Y Z : C, Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧
    Nontrivial (Y ⟶ V ⊗ V) ∧ Nontrivial (Z ⟶ V ⊗ V) ∧
    Nontrivial (W ⟶ Y ⊗ V) ∧ Nontrivial (W ⟶ Z ⊗ V)

end TubaWenzl
