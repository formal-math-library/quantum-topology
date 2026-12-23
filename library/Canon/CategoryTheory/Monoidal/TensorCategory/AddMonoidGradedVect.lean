import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.GradedObject

universe u w

namespace CategoryTheory

/-- Vector spaces graded by a type of degrees `A` written additively: the families
`V = (V_a)_{a ∈ A}` of vector spaces over the field `k`, a morphism `V ⟶ W` being a family of
`k`-linear maps `V_a → W_a`, one for each degree (the linear maps that preserve the grading).
Spaces of every dimension are allowed, in every degree, and any number of degrees may be non-zero.

Universes: `u` is the universe of the field `k` and of the vector spaces `V_a`; `w` is the
universe of the type of degrees `A`; the definition lives in `Type (max w (u + 1))`.

The definition reads no structure on `A`. The degrees are written additively because the tensor
product of graded objects in Mathlib (`GradedObject.monoidalCategory`, for an additive monoid
`A`) adds degrees: `(V ⊗ W)_a = ⊕_{x + y = a} V_x ⊗ W_y`, with unit `k` in degree `0`. The source
writes the monoid multiplicatively, `(V ⊗ W)_g = ⊕_{xy = g} V_x ⊗ W_y`; writing the degrees
additively is a convention of this library; no sentence of the sources quoted settles it.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Example 2.3.6, p. 27, where the
category of vector spaces graded by a monoid is introduced.
Not claimed: no tensor product, braiding, additive or `k`-linear structure is declared here.
Catalogue: qt-def-category-of-vector-spaces-graded-by-a-monoid; its cases are
qt-con-group-monoid-graded-one-object-per-element-categories-and-gr (`MonoidGradedVect`) and
qt-def-category-of-super-vector-spaces (`SuperVect`). -/
abbrev AddMonoidGradedVect (k : Type u) [Field k] (A : Type w) : Type (max w (u + 1)) :=
  GradedObject A (ModuleCat.{u} k)

end CategoryTheory
