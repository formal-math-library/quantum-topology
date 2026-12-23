import Canon.Quantum.ProductOperator
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Products of one-spin rotations on the links of the square lattice

Kitaev reduces the effective Hamiltonian of the honeycomb model with dominant `J_z` to the toric
code by a unitary transformation `U` of the effective spins, which sit on the links of a square
lattice `Λ′`: a spin rotation `X` is applied to the spin on every horizontal link and a spin
rotation `Y` to the spin on every vertical link (formula (38) of the paper). This file defines `U`
for given `X` and `Y` on a periodic lattice.

The links of the `L × L` square lattice on the torus are indexed as in the toric code, by
`ZMod L × ZMod L × Fin 2`: the link `(x, y, 0)` is horizontal and joins the vertex `(x, y)` to
`(x + 1, y)`, the link `(x, y, 1)` is vertical and joins `(x, y)` to `(x, y + 1)`.
-/

namespace Honeycomb

/-- Kitaev's unitary transformation `U = ∏_{horizontal links} X_j ∏_{vertical links} Y_k`, formula
(38), of the spins on the links of the `L × L` square lattice on the torus, for two spin rotations
`X` and `Y`, elements of `SU(2)`: the product of the one-spin operators `X_j`, acting by `X` on the
horizontal link `j` and as the identity on the other links, and `Y_k`, acting by `Y` on the
vertical link `k`. These operators commute, and `U` applies `X` to the spin on every horizontal
link and `Y` to the spin on every vertical link at once.

See more: kitaev-anyons p.21
Convention: the lattice `Λ′` is taken on the torus with `L × L` vertices, so the product is finite; its links are indexed as in the toric code: `(x, y, 0)` is the horizontal link from the vertex `(x, y)` to `(x + 1, y)`, `(x, y, 1)` the vertical link from `(x, y)` to `(x, y + 1)`. -/
noncomputable def linkRotation (L : ℕ) [NeZero L] (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  Quantum.tensorOp fun e => if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y

end Honeycomb
