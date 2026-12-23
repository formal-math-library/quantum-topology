/-
The crystal lattice and the crystal of the root lattice form of an integrable highest weight module.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.KashiwaraModule

/-!
# The crystal lattice and the crystal of the root lattice form of `V(λ)`

For a Cartan datum `C` and natural numbers `n i`, the root lattice form
`QuantumGroup.IntegrableModule.RootForm C n` of the integrable highest weight module `V(λ)` with
`⟨h_i, λ⟩ = n i` carries Kashiwara's operators `ẽ_i`, `f̃_i`.  The lemmas on crystal bases are
proved for the lattice and the crystal of this form; `Canon.Lemmas.Crystal.TorusCrystal` carries
them to the crystal lattice and the crystal of `QuantumGroup.IntegrableModule W lam hlam`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.crystalLattice C n`: the lattice `L(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.crystal C n`: the set `B(λ)` of classes in
  `L(λ) / q L(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The crystal lattice `L(λ)` of the integrable highest weight module `V(λ)`: the submodule
over the ring `A₀` of rational functions regular at `q = 0` spanned by all the vectors
`f̃_{i₁} ⋯ f̃_{iᵣ} v_λ`, `r ≥ 0`, obtained from the highest weight vector by Kashiwara's
operators. With the set `B(λ)` of the nonzero classes of these vectors it is the only crystal basis
of `V(λ)` that has the class of `v_λ` as a member
(`QuantumGroup.IntegrableModule.RootForm.isCrystalBasis_iff_eq_crystalLattice`). For the labels
`n i = ⟨h_i, λ⟩` of a dominant weight of a weight lattice it is the crystal lattice of the module
over the quantum group with the torus of that lattice
(`QuantumGroup.IntegrableModule.crystalLattice_eq`).

See more: kashiwara-saito-geometric-crystal p.4 -/
noncomputable def crystalLattice : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n) :=
  Submodule.span Crystal.regularAtZero
    (Set.range fun l : List I => (l.map (kashiwaraF C n)).prod (vector C n))

/-- The crystal `B(λ)` of the integrable highest weight module `V(λ)`: the set of the nonzero
classes in `L(λ) / q L(λ)` of the vectors `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ`, `r ≥ 0`. With the lattice `L(λ)`
it is the only crystal basis of `V(λ)` that has the class of `v_λ` as a member
(`QuantumGroup.IntegrableModule.RootForm.isCrystalBasis_iff_eq_crystalLattice`).

See more: kashiwara-saito-geometric-crystal p.4 -/
def crystal : Set (↥(crystalLattice C n) ⧸
    Submodule.comap (crystalLattice C n).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice C n)) :=
  {b | b ≠ 0 ∧ ∃ l : List I, ∃ x : crystalLattice C n,
    (x : IntegrableModule.RootForm C n) = (l.map (kashiwaraF C n)).prod (vector C n) ∧
      Submodule.Quotient.mk x = b}

end IntegrableModule.RootForm

end QuantumGroup
