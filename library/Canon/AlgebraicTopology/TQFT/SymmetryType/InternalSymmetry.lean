/-
The internal symmetry group of a symmetry type.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs

/-!
# The internal symmetry group

The internal symmetry group of a symmetry type `(H, ρ)` is the kernel of `ρ : H → O(n)`.

## Main definitions

* `SymmetryType.internalSymmetryGroup S`: the kernel of `ρ`.
-/

open Matrix

/-- The **internal symmetry group** `K` of a symmetry type `(H, ρ)`: the kernel of
`ρ : H → O(n)`, the subgroup of the elements of `H` that act trivially on spacetime.  Every
Lorentzian real form of `ρ` carries it isomorphically onto the kernel of its Lorentz group.

See more: freed-hopkins-reflection-positivity-invertible-phases p.10
See more: freed-hopkins-reflection-positivity-invertible-phases p.9
See more: freed-hopkins-reflection-positivity-invertible-phases p.10 -/
def SymmetryType.internalSymmetryGroup {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) : Subgroup H := S.ρ.ker
