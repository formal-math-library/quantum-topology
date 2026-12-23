import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The infinite cyclic group is free

The multiplicative group of the integers is the free group on one generator.
-/

namespace CharacterVariety

/-- The infinite cyclic group is a free group, on one generator. -/
theorem isFreeGroup_multiplicative_int : IsFreeGroup (Multiplicative ℤ) :=
  IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))

end CharacterVariety
