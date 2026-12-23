/-
Tensor products of lists of representations of a bialgebra.
-/
import Canon.Hopf.FDRep.Tensor

/-!
# The tensor product of a list of representations

`Hopf.FDRep.tensorList l` is `M₁ ⊗ (M₂ ⊗ (⋯ ⊗ 1))` for `l = [M₁, M₂, …]`.
-/

namespace Hopf

namespace FDRep

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor product of the representations in a list, in the order of the list: the bialgebra
acts through its iterated coproduct, and the empty product is the trivial representation.

See more: standard textbooks
Convention: bracketed to the right and closed by the trivial representation; the other bracketings differ by the associativity and unit isomorphisms. -/
noncomputable def tensorList (l : List (FDRep k A)) : FDRep k A :=
  l.foldr tensor (trivial k A)

end FDRep

end Hopf
