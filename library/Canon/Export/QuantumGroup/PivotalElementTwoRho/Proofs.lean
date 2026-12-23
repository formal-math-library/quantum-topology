/-
`K_{2ρ}` is a pivotal element of a specialised quantum group of finite type: proof.
-/
import Canon.Export.QuantumGroup.PivotalElementTwoRho.Statements
import Canon.Lemmas.Export.QuantumGroup.Pivotal

/-!
# `K_{2ρ}` is a pivotal element: proof

The square of the antipode of the generic quantum group is conjugation by every `K_μ` with
`⟨μ, α_i⟩ = 2 d_i`; this passes to the integral form and to its base changes.
-/

namespace Export

open QuantumGroup

/-- `K_{2ρ}` is a pivotal element of the quantum group of finite type at any unit of any
commutative ring.

Route: the square of the antipode on the generators, `Export.Uq.antipode_antipode_eq_conj`; its
base change, `Export.RestrictedUq.isPivotalElem_K`; the pairing of the sum of the positive roots,
`Export.pairing_twoRho`. -/
theorem isPivotalElem_K_twoRho_proved {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (k : Type*) [CommRing k] (ζ : kˣ) :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
    Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) :=
  RestrictedUq.isPivotalElem_K (RootDatum.rootLattice C) hC k ζ (pairing_twoRho hC)

end Export
