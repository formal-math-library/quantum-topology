/-
Functions on the trivialised cotangent bundle of an algebraic group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Functions on `G × 𝔤*`

The coordinate ring `ℂ[G] ⊗ Sym 𝔤` of `G × 𝔤*`, the pull-back of a function on the group, an
element of `𝔤` as a function linear along the fibres, and restriction to a fibre.

## Main definitions

* `ComplexAlgebraicGroup.CotangentFunctions`: the coordinate ring.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplexAlgebraicGroup

variable (G : ComplexAlgebraicGroup)

/-- The coordinate ring of `G × 𝔤*`. -/
abbrev CotangentFunctions : Type := G.functions ⊗[ℂ] SymmetricAlgebra ℂ G.LieAlg

variable {G}

/-- A function on the group, pulled back to `G × 𝔤*`. -/
abbrev baseFunction (f : G.functions) : G.CotangentFunctions := f ⊗ₜ 1

/-- An element of the Lie algebra, as a function on `G × 𝔤*` linear along the fibres. -/
abbrev fibreFunction (ξ : G.LieAlg) : G.CotangentFunctions :=
  1 ⊗ₜ SymmetricAlgebra.ι ℂ G.LieAlg ξ

/-- The restriction of a function on `G × 𝔤*` to the fibre over a point of `G`. -/
def restrictFibre (g : G.Point) : G.CotangentFunctions →ₐ[ℂ] SymmetricAlgebra ℂ G.LieAlg :=
  (Algebra.TensorProduct.lid ℂ _).toAlgHom.comp
    (Algebra.TensorProduct.map g (AlgHom.id ℂ _))

end ComplexAlgebraicGroup
