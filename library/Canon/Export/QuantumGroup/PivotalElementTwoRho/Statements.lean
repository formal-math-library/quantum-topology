/-
The pivotal element of a specialised quantum group of finite type.
-/
import Canon.Export.QuantumGroup.RestrictedHopf
import Canon.Hopf.QuantumTrace
import Canon.QuantumGroup.RootLattice
import Canon.QuantumInvariant.WeightForm

/-!
# `K_{2ρ}` is a pivotal element
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum `C` of finite type, a commutative ring `k` and an invertible element `ζ` of
`k`, let `U_ζ` be the Hopf algebra obtained from Lusztig's integral form over `ℤ[v, v⁻¹]` at
`v = ζ`, and `2ρ` the sum of the positive roots.  Then `K_{2ρ}` is a pivotal element of `U_ζ`: its
coproduct is `K_{2ρ} ⊗ K_{2ρ}`, its counit is `1`, and `S² x = K_{2ρ} x K_{2ρ}⁻¹` for every `x`.

Catalogue: qt-thm-w-export-ispivotalelement-pivotalelement
Convention: the quantum group has the root lattice as its torus, `K_μ` for `μ` in the root lattice, and the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`; the inverse of the group-like element is written with the antipode, as in the definition of a pivotal element. -/
theorem isPivotalElem_K_twoRho {I : Type*} [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)
    (k : Type*) [CommRing k] (ζ : kˣ) :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
    Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) :=
  sorry

end Export
