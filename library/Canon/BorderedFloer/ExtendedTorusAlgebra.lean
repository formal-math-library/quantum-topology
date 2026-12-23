/-
The extended torus algebra over the field with two elements.
-/
import Canon.BorderedFloer.TorusAlgebra
import Mathlib.Algebra.DualNumber

/-!
# The extended torus algebra

The torus algebra consists of matrices over the field with two elements.  Its extension allows
one passage of the base point, that is one further letter `ρ₀`.  Over the dual numbers
`F₂[U]/U²` it consists of the matrices that lie in the torus algebra after `U` is set to zero.

## Main definitions

* `BorderedFloer.extendedTorusSubalgebra`: the extended torus algebra.
-/

namespace BorderedFloer

/-- The extended torus algebra `Ã` over `F₂`: the quotient of the path algebra on the cyclic
arrows `ρ₀, ρ₁, ρ₂, ρ₃` by `ρᵢ ρᵢ₋₁` and `ρ₀ρ₁ρ₂ρ₃ρ₀`, here the `4 × 4` matrices over
`F₂[U]/U²` that lie in the torus algebra modulo `U`.  The path along `i + 1, …, j` is the matrix
unit `Eᵢⱼ` for `i < j ≤ 3` and `U Eᵢ,ⱼ₋₄` for `i ≤ 3 < j ≤ 7`.

See more: hrw-bordered-floer-homology p.23 ; hrw-bordered-floer-homology p.29
Convention: presented by matrices over the dual numbers, U being ε; thus ρ₀ = ε E₃₀, the Reeb elements of A keep their matrix units, and U = ρ₁₂₃₀ + ρ₂₃₀₁ + ρ₃₀₁₂ + ρ₀₁₂₃ is the scalar ε. -/
def extendedTorusSubalgebra :
    Subalgebra (ZMod 2) (Matrix (Fin 4) (Fin 4) (DualNumber (ZMod 2))) :=
  torusSubalgebra.comap (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).mapMatrix

end BorderedFloer
