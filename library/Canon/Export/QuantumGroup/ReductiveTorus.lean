/-
The lattice data of the quantum group of a reductive group, as a notion.
-/
import Canon.QuantumGroup.ReductiveDatum

/-!
# The torus part of the quantum group of a reductive group

## Main definitions

* `Export.reductiveLatticeDatum G`: the coweights, the coweights `d_i α_i^∨` of the `K_i` and the
  pairings with the simple roots, the lattice data over which the quantum group of `G` is built.
-/

namespace Export

open QuantumGroup

/-- The lattice data of the quantized enveloping algebra of a connected reductive group given by
its root datum `G` with weight lattice `Λ`: the torus part is indexed by the coweights, additive
maps `μ : Λ → ℤ`, the element `K_i` belongs to the coweight `d_i α_i^∨`, and
`K_μ E_i = q ^ ⟨α_i, μ⟩ E_i K_μ`.

See more: ganev-jordan-safronov p.6
Convention: the source leaves the relations to Chari–Pressley, whose `K_i` belongs to `d_i α_i^∨` and whose exponent is the pairing of the coweight with the root; the coweight lattice is `Hom(Λ, ℤ)`. -/
def reductiveLatticeDatum {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) : LatticeDatum G.cartan (Λ →+ ℤ) :=
  G.latticeDatum

end Export
