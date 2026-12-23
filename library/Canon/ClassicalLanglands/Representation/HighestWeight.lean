/-
Dominant characters and highest weights.
-/
import Canon.ClassicalLanglands.BorelTorus
import Canon.ClassicalLanglands.Representation.StableSubspace
import Canon.ClassicalLanglands.Representation.Weight

/-!
# Dominant characters and highest weights

Let `P = (B, T, N)` be a Borel subgroup with a maximal torus in an affine algebraic group
`G = Spec H`, the roots of `T` in `Lie B` being the positive ones. A character of `T` is dominant
if it pairs non-negatively with the positive coroots. A representation has highest weight `μ` if
`B` fixes a line in it on which `T` acts through `μ`.

## Main definitions

* `HopfAlgebra.BorelTorus.IsDominantWeight`: dominant characters.
* `HopfAlgebra.BorelTorus.IsHighestWeight`: the character of `T` on a `B`-stable line.
-/

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- A character of the maximal torus is dominant if its pairing with every positive coroot is
non-negative. The group may be any affine group scheme, where one usually takes a connected
reductive group.

See more: standard textbooks
Convention: dominance is defined in characteristic zero, the setting in use, as the coroots are. -/
def IsDominantWeight [CharZero k] (μ : X) : Prop :=
  ∀ l ∈ P.positiveCoroots, 0 ≤ l μ

/-- The character `μ` is a highest weight of the representation `V`: some line of `V` is stable
under the Borel subgroup and the torus acts on it through `μ`. For an irreducible representation
of a connected reductive group there is one such line.

See more: standard textbooks -/
def IsHighestWeight (V : FDComod k H) (μ : X) : Prop :=
  ∃ L : Submodule k V, FDComod.IsStableLine P.borel L ∧ L ≤ FDComod.weightSpace P.torus V μ

end HopfAlgebra.BorelTorus
