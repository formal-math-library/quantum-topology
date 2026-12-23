import Canon.CategoryTheory.Monoidal.Braided.Centered
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace CategoryTheory.MonoidalCategory.ShuffleWidening

/-- The iterated tensor functor at the cartesian category of types, `k + 1 = 2` factors, sends
`(Bool, Fin 3)` to their product, a type with six elements.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 23, prose,
formula (3.1).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem iteratedTensor_types_card :
    Nat.card ((iteratedTensor (Type) 1).obj ![Bool, Fin 3]) = 6 := by
  change Nat.card (Bool × Fin 3) = 6
  simp

/-- The module's instance `iteratedTensorMonoidal` is inhabited at `A = Type`, three factors: the
iterated tensor functor of the cartesian category of types carries a monoidal structure. The
statement is existence only; it does not test that the structure is the shuffle braiding.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 23, prose,
formula (3.1).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem iteratedTensorMonoidal_types : Nonempty (iteratedTensor (Type) 2).Monoidal :=
  ⟨iteratedTensorMonoidal (Type) 2⟩

/-- The source's standing assumption fails at `A = Type`: the
category of types admits no preadditive structure (a zero morphism `PUnit ⟶ PEmpty` would give
an element of `PEmpty`), so it is not `k`-linear over any ring and is no object of `Pr^c`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 23,
formula (3.1).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem not_preadditive_types : ¬ Nonempty (Preadditive (Type)) := by
  rintro ⟨h⟩
  exact ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit).elim

end CategoryTheory.MonoidalCategory.ShuffleWidening
