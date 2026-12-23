import Canon.CategoryTheory.Coherence.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Small.Defs

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.Cat.WideningProbe

/-- The category of types `Type 0` as an object of `Cat.{0, 1}`: its hom-sets lie in `Type 0`,
its type of objects is `Type 0` itself, which lies in `Type 1`.


See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-cat-the-category-of-small-categories-as-a-monoidal-category. -/
abbrev typesCat : Cat.{0, 1} := Cat.of (Type 0)

/-- Mathlib's monoidal structure on `Cat` at a category that is not small in the source's sense.
(1) In `Cat.{0, 1}` the unit `Cat.chosenTerminal` is terminal, `Cat.prodCone` at the category of
types `Type 0` and itself is a limit cone with apex `Type 0 × Type 0` and first projection
`(Bool, ℕ) ↦ Bool`, and the left unitor `𝟙_ Cat ⊗ Type 0 ≅ Type 0` sends `(⋆, Bool)` to `Bool`.
(2) The source's assumption fails there: the objects of `Type 0` do not form a `0`-small type,
although each of its hom-sets is one.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-cat-the-category-of-small-categories-as-a-monoidal-category. -/
theorem cat_monoidal_types_not_small :
    Nonempty (IsTerminal Cat.chosenTerminal.{0, 1}) ∧
      Nonempty (IsLimit (Cat.prodCone typesCat typesCat)) ∧
      (Cat.prodCone typesCat typesCat).pt = Cat.of (Type 0 × Type 0) ∧
      (Cat.prodCone typesCat typesCat).fst.toFunctor.obj ((Bool, ℕ) : Type 0 × Type 0) = Bool ∧
      (λ_ typesCat).hom.toFunctor.obj
        ((⟨⟨⟨⟩⟩⟩, Bool) : (Cat.chosenTerminal.{0, 1} : Type 1) × Type 0) = Bool ∧
      Nonempty (𝟙_ Cat.{0, 1} ⊗ typesCat ≅ typesCat) ∧
      ¬ Small.{0} (typesCat : Type 1) ∧
      ∀ X Y : (typesCat : Type 1), Small.{0} (X ⟶ Y) :=
  ⟨⟨Cat.chosenTerminalIsTerminal⟩, ⟨Cat.isLimitProdCone _ _⟩, rfl, rfl, rfl, ⟨λ_ _⟩,
    not_small_type.{0, 0}, fun _ _ => inferInstance⟩

/-- The printed case back: in `Cat.{0, 0}` the discrete category on `Bool` has a `0`-small type
of objects, and tensoring it with the unit gives a category isomorphic to it.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-cat-the-category-of-small-categories-as-a-monoidal-category. -/
theorem cat_monoidal_printed_case :
    Small.{0} (Cat.of (Discrete Bool) : Type 0) ∧
      Nonempty (𝟙_ Cat.{0, 0} ⊗ Cat.of (Discrete Bool) ≅ Cat.of (Discrete Bool)) :=
  ⟨inferInstance, ⟨λ_ _⟩⟩

end CategoryTheory.Cat.WideningProbe
