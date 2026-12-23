import Mathlib.Algebra.Lie.Rank
import Mathlib.LinearAlgebra.Semisimple

universe u v

namespace LieAlgebra

variable (K : Type u) {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- An element `x` of a Lie algebra `L` over a field `K` is *semisimple* if its adjoint
endomorphism `ad x = ⁅x, ·⁆ : L → L` is semisimple (Mathlib's `Module.End.IsSemisimple`: every
`ad x`-invariant subspace has an invariant complement). Over an algebraically closed field and for
finite-dimensional `L` this says that `ad x` is diagonalizable.

See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose, p. 59.
Catalogue: rt-def-semisimple-element-lie-algebra. -/
def IsSemisimpleElement (x : L) : Prop :=
  (ad K L x).IsSemisimple

/-- An element `x` of a Lie algebra `L` over a field `K` is *nilpotent* if its adjoint
endomorphism `ad x = ⁅x, ·⁆ : L → L` is nilpotent, i.e. `(ad x) ^ n = 0` for some `n`.

See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose, p. 59.
Catalogue: rt-def-nilpotent-element-lie-algebra. -/
def IsNilpotentElement (x : L) : Prop :=
  _root_.IsNilpotent (ad K L x)

/-- Unfolding `IsSemisimpleElement`: `x` is semisimple iff `ad x` is a semisimple endomorphism.

See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose, p. 59.
Catalogue: rt-def-semisimple-element-lie-algebra. -/
@[simp]
lemma isSemisimpleElement_iff (x : L) : IsSemisimpleElement K x ↔ (ad K L x).IsSemisimple :=
  Iff.rfl

/-- Unfolding `IsNilpotentElement`: `x` is nilpotent iff `ad x` is a nilpotent endomorphism.

See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose, p. 59.
Catalogue: rt-def-nilpotent-element-lie-algebra. -/
@[simp]
lemma isNilpotentElement_iff (x : L) : IsNilpotentElement K x ↔ _root_.IsNilpotent (ad K L x) :=
  Iff.rfl

variable [Module.Finite K L]

/-- A nilpotent element `u` of a finite-dimensional Lie algebra `𝔤` is *subprincipal*
(*subregular*) if its centraliser `𝔷(u) = ker (ad u)` has dimension `rank 𝔤 + 2`, where
`rank 𝔤` is Mathlib's `LieAlgebra.rank` (the dimension of a Cartan subalgebra). For `𝔤`
semisimple, under the hypotheses of the source, this says that the adjoint orbit of `u` has
codimension `2` in the nilpotent cone of `𝔤`, the source's definition.

See more: Frenkel, *Langlands correspondence for loop groups*, footnote 8, p. 339.
Catalogue: rt-def-subprincipal-nilpotent-orbit. -/
def IsSubprincipalNilpotent (u : L) : Prop :=
  IsNilpotentElement K u ∧ Module.finrank K (LinearMap.ker (ad K L u)) = rank K L + 2

end LieAlgebra
