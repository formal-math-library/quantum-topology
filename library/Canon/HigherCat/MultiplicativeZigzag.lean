/-
The multiplicative zigzag of a Γ-object.
-/
import Canon.HigherCat.Gamma
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The multiplicative zigzag of a Γ-object

A `Γ`-object is a functor `X` from the category of the finite pointed sets `⟨m⟩` to simplicial
sets. For every `ℓ` two maps start at `X⟨ℓ⟩`: the map to the `ℓ`-fold product of `X⟨1⟩` whose
components come from the maps `⟨ℓ⟩ → ⟨1⟩` that single out one element, and the map to `X⟨1⟩`
that comes from the fold map `⟨ℓ⟩ → ⟨1⟩`. When the first map is a weak homotopy equivalence,
the two maps present the `ℓ`-fold multiplication of the symmetric monoidal structure that `X`
encodes: the first extracts the entries of an `ℓ`-tuple that can be multiplied, the second
multiplies them.

## Main definitions

* `HigherCat.SegalGamma.foldMorphism ℓ`: the fold map `φ_⟨ℓ⟩ : ⟨ℓ⟩ ⟶ ⟨1⟩`.
* `HigherCat.multiplicativeZigzag X ℓ`: the diagram `X⟨1⟩^ℓ ⟵ X⟨ℓ⟩ ⟶ X⟨1⟩`.
-/

universe u

open CategoryTheory Limits

namespace HigherCat

/-- The fold map `φ_⟨ℓ⟩ : ⟨ℓ⟩ ⟶ ⟨1⟩` of finite pointed sets: it sends every element other than
the base point to `1`, and the base point `0` to the base point. -/
def SegalGamma.foldMorphism (ℓ : ℕ) : @Quiver.Hom SegalGamma _ ℓ (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => if j = 0 then 0 else 1
      map_point := if_pos rfl }

/-- The multiplicative zigzag in arity `ℓ` of a `Γ`-object `X`, a functor from the category of
the finite pointed sets `⟨m⟩ = {0, …, m}` to simplicial sets: the diagram
`X⟨1⟩^ℓ ⟵ X⟨ℓ⟩ ⟶ X⟨1⟩` of simplicial sets. Its left leg is the map `δ_⟨ℓ⟩` to the `ℓ`-fold
product of `X⟨1⟩` whose components are the maps `X(δ_i)`, where `δ_i : ⟨ℓ⟩ → ⟨1⟩` sends `i` to
`1` and every other element to the base point. Its right leg is the map `X(φ_⟨ℓ⟩)`, where
`φ_⟨ℓ⟩ : ⟨ℓ⟩ → ⟨1⟩` sends every element other than the base point to `1`.

When the left leg is a weak homotopy equivalence it can be inverted in the homotopy category,
and the composite from `X⟨1⟩^ℓ` to `X⟨1⟩` is the `ℓ`-fold multiplication of the symmetric
monoidal structure that `X` encodes.

See more: grady-pavlov-extended-field-theories-local p.7
Convention: the diagram is defined for every functor `X`; that the left leg is a weak equivalence is not asked. The category of the pointed sets `⟨m⟩` is `SegalGamma`, with base point `0`, the source's `Γ^op`; the element `i` of `Fin ℓ` stands for the element `i + 1` of `⟨ℓ⟩`. -/
noncomputable def multiplicativeZigzag (X : SegalGamma ⥤ SSet.{u}) (ℓ : ℕ) : WalkingSpan ⥤ SSet.{u} :=
  span (Pi.lift fun i : Fin ℓ => X.map (SegalGamma.segalMorphism ℓ i))
    (X.map (SegalGamma.foldMorphism ℓ))

end HigherCat
