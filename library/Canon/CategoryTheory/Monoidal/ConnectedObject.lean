import Mathlib.CategoryTheory.Monoidal.Category

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `X` of a monoidal category `(C, ⊗, 𝟙)`, read as a bordism category (`⊗ = ⊔`,
`𝟙 = ∅`), is connected: `X` is not isomorphic to the unit (it is not the empty object), and
whenever `X ≅ A ⊗ B`, one of `A`, `B` is isomorphic to the unit (it is not a disjoint union of
two non-empty objects).
See more: no sentence of a printed source defines this clause; the abstract clause is a convention
of this library. The sources use the word for manifolds. Carqueville–Runkel, Introductory
lectures on topological quantum field theory, Definition 2.11, pp. 16–17, defines another
notion, when two sets of data 𝒴 and 𝒴′ of a field theory are equivalent, by the condition
(2.37). Of connectedness that page prints only the word, for E ∈ Bord_n; the equivalence it
defines is not declared in this module. See also Sawin, Direct sum decompositions and
indecomposable TQFTs, §2, p. 3.
Catalogue: qt-def-equivalence-of-tqfts. -/
def IsConnectedObject (X : C) : Prop :=
  IsEmpty (X ≅ 𝟙_ C) ∧
    ∀ A B : C, Nonempty (X ≅ A ⊗ B) → Nonempty (A ≅ 𝟙_ C) ∨ Nonempty (B ≅ 𝟙_ C)

end CategoryTheory.MonoidalCategory
