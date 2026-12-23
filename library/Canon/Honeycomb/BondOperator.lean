import Canon.Honeycomb.EffectivePlaquette

/-!
# The bond operators of the Kitaev honeycomb model

Each link of the honeycomb lattice joins two spins and has one of three directions, which makes
it an `x`-link, a `y`-link or a `z`-link.  The bond operator of a link is the product of the
Pauli operators of the kind of the link at its two ends.

The lattice is the infinite one, and no Hilbert space of its infinitely many spins is chosen:
the operators are given on wave functions.  A wave function assigns a complex number to each
configuration of the spins, and the Pauli operators `Honeycomb.waveX`, `Honeycomb.waveY`,
`Honeycomb.waveZ` of a spin act on it through that spin alone.  For finitely many spins the wave
functions are the vectors of the tensor product of the spins, and these operators are the Pauli
operators `Quantum.pauliX`, `Quantum.pauliY`, `Quantum.pauliZ` of a register of qubits.

## Main definitions

* `Honeycomb.bondOperator α j`: the bond operator `K = σ^α σ^α` of the link of kind `α` named
  by the `z`-link `j`.
-/

namespace Honeycomb

/-- The bond operator `K_jk = σ^α_j σ^α_k` of a link of the honeycomb lattice: the product of the
Pauli operators of the kind `α` of the link on the spins at its two ends.  The vertices of the
lattice are the two ends `(j, 0)` and `(j, 1)`, lower and upper, of the `z`-links, and the
`z`-links are the points `j` of `ℤ × ℤ`.  The kinds `x`, `y`, `z` are written `0`, `1`, `2`, and
a link is named by its kind and a `z`-link `j`: the `x`-link from the upper end of `j` to the
lower end of the `z`-link `j + n₁`, with `K = σˣσˣ`; the `y`-link from the upper end of `j` to
the lower end of the `z`-link `j + n₂`, with `K = σʸσʸ`; and the `z`-link `j` itself, from its
lower to its upper end, with `K = σᶻσᶻ`.  Every link of the lattice is named once in this way.

See more: kitaev-anyons p.10; kitaev-anyons p.10
Convention: the operator acts on the wave functions of the infinite lattice, the complex functions of its spin configurations, no Hilbert space of infinitely many spins being chosen; spins `(j, 0)`, `(j, 1)` at the lower and upper end of the z-link `j ∈ ℤ × ℤ`; `n₁ = (1, 1)`, `n₂ = (0, 1)`. -/
noncomputable def bondOperator (α : Fin 3) (j : ℤ × ℤ) :
    Module.End ℂ (((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ) :=
  match α with
  | 0 => waveX (j, (1 : Fin 2)) * waveX (j + (1, 1), (0 : Fin 2))
  | 1 => waveY (j, (1 : Fin 2)) * waveY (j + (0, 1), (0 : Fin 2))
  | 2 => waveZ (j, (0 : Fin 2)) * waveZ (j, (1 : Fin 2))

end Honeycomb
