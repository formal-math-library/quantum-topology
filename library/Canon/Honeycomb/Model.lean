import Canon.Quantum.Pauli

/-!
# The Kitaev honeycomb model on a torus, and its perturbation theory about the `z`-links

Kitaev's honeycomb model has one spin at each vertex of the honeycomb lattice and an interaction
`σˣσˣ`, `σʸσʸ` or `σᶻσᶻ` along each link, according to the direction of the link. This file defines
the Hamiltonian (formula (4) of the paper), the plaquette operators `W_p` (formula (6)), and the
data of the perturbation theory for dominant `J_z`: the embedding `Υ` of the effective spins onto
the ground states of the `σᶻσᶻ` part, the ground state energy `E₀` of that part, and its Green
function `G₀′(E)` on its excited states.

## Coordinates

With the `z`-links drawn vertically, the centres of the `z`-links form a lattice with basis `n₁`,
`n₂` (pointing up and to the right, and up and to the left); as in
`Canon.Honeycomb.EffectiveModel`, the `z`-link with coordinates `(a, c)` stands at
`a (n₁ - n₂) + c n₂`, and the lattice is periodic, so that the `z`-links are indexed by
`ZMod L × ZMod (2 * L)`. In these coordinates `n₁ = (1, 1)` and `n₂ = (0, 1)`.

The spins of the model stand at the two ends of the `z`-links: the spin `(j, 0)` at the lower end
and the spin `(j, 1)` at the upper end of the `z`-link `j`. From the upper end of the `z`-link `j`
an `x`-link goes up and to the right, to the lower end of the `z`-link `j + n₁`, and a `y`-link
goes up and to the left, to the lower end of the `z`-link `j + n₂`.
-/

namespace Honeycomb

variable (L : ℕ) [NeZero L]

/-- The Hamiltonian `H = -J_x ∑_{x-links} σˣσˣ - J_y ∑_{y-links} σʸσʸ - J_z ∑_{z-links} σᶻσᶻ` of
the honeycomb model, formula (4) of Kitaev's paper, on the periodic lattice. Its part with
`J_x = J_y = 0` is the main part `H₀` and its part with `J_z = 0` is the perturbation `V` of the
perturbation theory for dominant `J_z`. On a torus with `L ≥ 2` the three links at a spin lead to
three different spins, as in the honeycomb lattice; on the smallest torus, `L = 1`, the `x`-link
and the `y`-link at a spin join the same two spins.

See more: kitaev-anyons p.10
Convention: periodic lattice with periods `L (n₁ - n₂)` and `L (n₁ + n₂)`; the spins are the lower end `(j, 0)` and the upper end `(j, 1)` of each z-link `j`; from the upper end of `j` the x-link goes to the lower end of `j + n₁ = j + (1, 1)`, the y-link to the lower end of `j + n₂ = j + (0, 1)`. -/
noncomputable def hamiltonian (Jx Jy Jz : ℝ) :
    EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :=
  -(Jx • ∑ j : ZMod L × ZMod (2 * L),
      Quantum.pauliX (j, (1 : Fin 2)) * Quantum.pauliX (j + (1, 1), (0 : Fin 2))) -
    Jy • ∑ j : ZMod L × ZMod (2 * L),
      Quantum.pauliY (j, (1 : Fin 2)) * Quantum.pauliY (j + (0, 1), (0 : Fin 2)) -
    Jz • ∑ j : ZMod L × ZMod (2 * L),
      Quantum.pauliZ (j, (0 : Fin 2)) * Quantum.pauliZ (j, (1 : Fin 2))

/-- The plaquette operator `W_p = σˣ₁ σʸ₂ σᶻ₃ σˣ₄ σʸ₅ σᶻ₆` of the honeycomb model, formula (6) of
Kitaev's paper, for the hexagon whose left side is the `z`-link `p`. The six vertices of the
hexagon, counted clockwise from the lower left, are the lower and upper ends of the left `z`-link
`p`, the lower end of the upper `z`-link `p + (1, 1)`, the upper and lower ends of the right
`z`-link `p + (1, 0)`, and the upper end of the lower `z`-link `p - (0, 1)`; each vertex carries
the Pauli operator of the kind of the link that leaves the hexagon there. On a torus with `L ≥ 2`
the six vertices are different spins; on the smallest torus, `L = 1`, the left and right `z`-links
of a hexagon coincide and `W_p` flips no spin.

See more: kitaev-anyons p.10
Convention: the hexagon is named by its left z-link `p`; upper, right, lower z-links: `p + (1, 1)`, `p + (1, 0)`, `p - (0, 1)`; vertex 1 is the lower end of `p`, counting clockwise; lattice as in `Honeycomb.hamiltonian`; for `L = 1` vertices coincide in pairs and the factors are multiplied in the order 1 to 6. -/
noncomputable def plaquetteOp (p : ZMod L × ZMod (2 * L)) :
    EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :=
  Quantum.pauliX (p, (0 : Fin 2)) * Quantum.pauliY (p, (1 : Fin 2)) *
    Quantum.pauliZ (p + (1, 1), (0 : Fin 2)) * Quantum.pauliX (p + (1, 0), (1 : Fin 2)) *
    Quantum.pauliY (p + (1, 0), (0 : Fin 2)) * Quantum.pauliZ (p - (0, 1), (1 : Fin 2))

/-- The embedding `Υ` of the space of the effective spins onto the ground states of the main part
`H₀ = -J_z ∑ σᶻσᶻ` of the honeycomb Hamiltonian. For `J_z > 0` it doubles each spin: it sends the
basis vector of a bit string `m` to the basis vector with the bit `m j` at both ends of the
`z`-link `j`. For `J_z < 0` the two spins of a `z`-link are opposite in a ground state, and `Υ`
puts the bit `m j` at the lower end and the opposite bit at the upper end.

See more: kitaev-anyons p.19
See more: kitaev-anyons p.21
Convention: the effective spin of a z-link is its spin at the lower end, also for `J_z < 0`, where the spin at the upper end is the opposite one; for `J_z = 0`, where every state is a ground state, the map for `J_z < 0` is used; spins and periods as in `Honeycomb.hamiltonian`. -/
noncomputable def embedding (Jz : ℝ) :
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.of fun (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)
      (m : ZMod L × ZMod (2 * L) → ZMod 2) =>
        if s = (fun e => if 0 < Jz ∨ e.2 = 0 then m e.1 else m e.1 + 1) then (1 : ℂ) else 0))

/-- The energy of the basis vector of the bit string `s` in the main part
`H₀ = -J_z ∑ σᶻσᶻ` of the honeycomb Hamiltonian: each `z`-link contributes `-J_z` if its two
spins are equal and `J_z` if they are opposite. -/
noncomputable def mainEnergy (Jz : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) : ℝ :=
  -(Jz * ∑ j : ZMod L × ZMod (2 * L), if s (j, 0) = s (j, 1) then (1 : ℝ) else -1)

/-- The ground state energy `E₀ = -N |J_z|` of the main part `H₀ = -J_z ∑ σᶻσᶻ` of the honeycomb
Hamiltonian, where `N = 2 L²` is the number of unit cells of the periodic lattice, that is, the
number of `z`-links, half the number of spins. It is the least eigenvalue of `H₀`: in a ground
state the two spins of each `z`-link are equal if `J_z > 0` and opposite if `J_z < 0`.

See more: kitaev-anyons p.19
Convention: periodic lattice with `N = 2 L²` unit cells, as in `Honeycomb.hamiltonian`; the source takes `J_z > 0`, where `E₀ = -N J_z`; the absolute value makes `E₀` the least eigenvalue of `H₀` for either sign of `J_z`; for `L = 0`, where there is no lattice (`N = 0`), the value is `0`. -/
noncomputable def groundEnergy (Jz : ℝ) : ℝ :=
  -(2 * (L : ℝ) ^ 2 * |Jz|)

/-- The unperturbed Green function `G₀′(E) = (E - H₀)⁻¹′` for the excited states of the main part
`H₀` of the honeycomb Hamiltonian, as a function of the energy `E`: the operator `(E - H₀)⁻¹` on
the excited states of `H₀`, which vanishes on its ground states. The basis vectors of the bit
strings are eigenvectors of `H₀`; `G₀′(E)` multiplies the basis vector of `s` by `(E - E_s)⁻¹`,
where `E_s` is its energy, if `s` is excited, that is `E_s ≠ E₀`, and sends it to `0` if
`E_s = E₀`. The perturbation theory takes `E = E₀`, the ground state energy
`Honeycomb.groundEnergy`.

See more: kitaev-anyons p.20
Convention: the energy `E` is real; at an energy `E` equal to an excited level `E_s` of `H₀`, where `E - H₀` is not invertible on the excited states, the basis vector of `s` is sent to `0`; periodic lattice as in `Honeycomb.hamiltonian`; for `J_z = 0` every state is a ground state and `G₀′(E) = 0`. -/
noncomputable def excitedGreen (Jz E : ℝ) :
    EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun s =>
    if mainEnergy L Jz s = groundEnergy L Jz then (0 : ℂ)
    else ((E - mainEnergy L Jz s : ℝ) : ℂ)⁻¹)

end Honeycomb
