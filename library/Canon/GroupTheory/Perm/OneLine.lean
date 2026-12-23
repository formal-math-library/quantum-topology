import Mathlib.Data.Fintype.EquivFin

/-!
# One-line notation of a permutation

A tuple of `n` letters of `{0, …, n - 1}` is a function `Fin n → Fin n`.  The tuples with no
repeated letter are the one-line notations of the permutations of the letters:
`Equiv.Perm.oneLineEquiv` is the bijection between the two.
-/

namespace Equiv.Perm

/-- One-line notation.  An `n`-tuple of letters of `{0, …, n - 1}` is a function
`I : Fin n → Fin n`, whose `j`-th entry is `I j`; the tuples that belong to the symmetric group
are those with no repeated entry, which is to say the injective ones.  This is the bijection
from the permutations of the letters onto those tuples: a permutation `π` is written as the tuple
of its values `π 0, …, π (n - 1)`, and backwards a tuple `I` without repetition stands for the
permutation that takes `j` to the entry `I j`.  A tuple with a repeated entry is the notation of
no permutation.  Letters and places are counted from `0`, and `n = 0` is allowed.

See more: lauve-taft-left-quantum-groups p.1 -/
noncomputable def oneLineEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {I : Fin n → Fin n // Function.Injective I} where
  toFun π := ⟨π, π.injective⟩
  invFun I := Equiv.ofBijective I.1 (Finite.injective_iff_bijective.1 I.2)
  left_inv _ := Equiv.ext fun _ => rfl
  right_inv _ := Subtype.ext rfl

end Equiv.Perm
