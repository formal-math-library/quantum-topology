/-
The global basis and the canonical basis of the root lattice form of an integrable highest weight
module.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.Lemmas.Crystal.RootFormCrystal

/-!
# The global basis of the root lattice form of `V(λ)`

For a Cartan datum `C` and natural numbers `n i`, the root lattice form
`QuantumGroup.IntegrableModule.RootForm C n` of the integrable highest weight module `V(λ)` with
`⟨h_i, λ⟩ = n i` has its own crystal lattice, crystal, bar involution and form over `ℚ[q, q⁻¹]`.
The lemmas on global bases are proved for the sets of this file;
`Canon.Lemmas.Crystal.TorusGlobal` carries them to the global basis and the canonical basis of
`QuantumGroup.IntegrableModule W lam hlam`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.globalBasis C n`: the lower global basis.
* `QuantumGroup.IntegrableModule.RootForm.canonicalBasis C n`: the nonzero images of Lusztig's
  canonical basis of the negative part.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The lower global basis of the root lattice form of `V(λ)`: the set of the vectors `G` that
lie in the `ℚ[q, q⁻¹]`-form `U_A⁻ • v_λ` and in the crystal lattice `L(λ)`, are fixed by the bar
involution, and whose class in `L(λ) / q L(λ)` belongs to the crystal `B(λ)`. -/
def globalBasis : Set (IntegrableModule.RootForm C n) :=
  {G | G ∈ rationalForm C n ∧ G ∈ crystalLattice C n ∧ bar C n G = G ∧
    ∃ x : crystalLattice C n,
      (x : IntegrableModule.RootForm C n) = G ∧ Submodule.Quotient.mk x ∈ crystal C n}

/-- The canonical basis of the root lattice form of `V(λ)`: the set of the nonzero vectors
`b • v_λ` with `b` in Lusztig's canonical basis of the negative part. -/
def canonicalBasis : Set (IntegrableModule.RootForm C n) :=
  {x | x ≠ 0 ∧ ∃ b ∈ LusztigAlgebraB.canonicalBasis C, x = b • vector C n}

end IntegrableModule.RootForm

end QuantumGroup
