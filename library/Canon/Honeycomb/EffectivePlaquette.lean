/-
The effective plaquette operator of the Kitaev honeycomb model, on the lattice of `z`-links.
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The effective plaquette operator `Q_p` of the honeycomb model

In the Kitaev honeycomb model with `|J_z|` much larger than `|J_x|` and `|J_y|`, every `z`-link
carries one effective spin.  With the `z`-links drawn vertically, a hexagon `p` has two `z`-links
among its sides, on the left and on the right, and its top and bottom vertices carry one more
`z`-link each, going up and down.  The effective plaquette operator is
`Q_p = σʸ_left(p) σʸ_right(p) σᶻ_up(p) σᶻ_down(p)`.

## Coordinates

The centres of the `z`-links form a lattice with basis `n₁`, `n₂`, pointing up and to the right,
and up and to the left.  Put `m₁ = n₁ - n₂`, which is horizontal.  The effective spin `(a, c)`
stands at `a m₁ + c n₂`, and a hexagon is named by its left `z`-link `p`: its right, upper and
lower `z`-links are `p + m₁ = p + (1, 0)`, `p + n₁ = p + (1, 1)` and `p - n₂ = p - (0, 1)`.

## The space of states

A state of a family of spins indexed by `ι` is given by its wave function
`ψ : (ι → ZMod 2) → ℂ`, the amplitude `ψ x` of each configuration `x` of the spins, where `0` is
spin up and `1` is spin down.  The Pauli operators of a spin act on wave functions, and act as the
identity on the other spins.  For finitely many spins this is the tensor product of the spaces
`ℂ²` of the spins.

## Main definitions

* `Honeycomb.waveX e`, `Honeycomb.waveY e`, `Honeycomb.waveZ e`: the Pauli operators of the
  spin `e`, on wave functions.
* `Honeycomb.effectivePlaquetteOp L M p`: the operator `Q_p` of the hexagon `p`, for the effective
  spins indexed by `ZMod L × ZMod M`; for `L = M = 0` this is the infinite lattice `ℤ × ℤ`.
-/

namespace Honeycomb

/-- The Pauli operator `σˣ` of the spin `e` of a family of spins indexed by `ι`, on wave
functions: `(σˣ ψ) x = ψ x'`, where `x'` is the configuration `x` with the spin `e` flipped. -/
def waveX {ι : Type*} [DecidableEq ι] (e : ι) : Module.End ℂ ((ι → ZMod 2) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun x => x + Pi.single e 1

/-- The Pauli operator `σᶻ` of the spin `e` of a family of spins indexed by `ι`, on wave
functions: `(σᶻ ψ) x = ψ x` if the spin `e` is up in `x`, that is `x e = 0`, and `-ψ x` if it is
down. -/
def waveZ {ι : Type*} (e : ι) : Module.End ℂ ((ι → ZMod 2) → ℂ) :=
  LinearMap.pi fun x => (if x e = 0 then (1 : ℂ) else -1) • LinearMap.proj x

/-- The Pauli operator `σʸ = i σˣ σᶻ` of the spin `e` of a family of spins indexed by `ι`, on
wave functions. -/
noncomputable def waveY {ι : Type*} [DecidableEq ι] (e : ι) : Module.End ℂ ((ι → ZMod 2) → ℂ) :=
  Complex.I • (waveX e * waveZ e)

/-- The effective plaquette operator `Q_p = σʸ_left(p) σʸ_right(p) σᶻ_up(p) σᶻ_down(p)` of the
hexagon `p` of the honeycomb lattice, in the Kitaev honeycomb model with `|J_z|` much larger than
`|J_x|` and `|J_y|`, where each `z`-link carries one effective spin: the product of `σʸ` on the
two `z`-links that are the left and right sides of `p` and of `σᶻ` on the `z`-links going up from
the top vertex of `p` and down from its bottom vertex.  It acts on the wave functions of the
effective spins, as the identity on all other spins.  The effective spins are indexed by
`ZMod L × ZMod M`: for `L = M = 0` this is `ℤ × ℤ`, the infinite honeycomb lattice.  The real
couplings `J_x`, `J_y`, `J_z` of the model fix the regime and are the coefficients of the
Hamiltonian `H_eff = -(J_x² J_y² / (16 |J_z|³)) ∑_p Q_p`; the operator `Q_p` itself does not
depend on them.

See more: kitaev-anyons p.21
See more: kitaev-anyons p.20
Convention: the couplings `J_x`, `J_y`, `J_z` fix the regime and do not enter `Q_p`, which takes none; spin `(a, c)` is at `a m₁ + c n₂`, `m₁ = n₁ - n₂`; hexagon `p` has left, right, upper, lower z-links `p`, `p + (1, 0)`, `p + (1, 1)`, `p - (0, 1)`; `L = M = 0`: infinite lattice, else periods `L m₁`, `M n₂`. -/
noncomputable def effectivePlaquetteOp (L M : ℕ) (p : ZMod L × ZMod M) :
    Module.End ℂ ((ZMod L × ZMod M → ZMod 2) → ℂ) :=
  waveY p * waveY (p + (1, 0)) * waveZ (p + (1, 1)) * waveZ (p - (0, 1))

end Honeycomb
