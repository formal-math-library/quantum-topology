/-
The surgeries on the key chain are the Seifert fibred spaces over the sphere.
-/
import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.FurtherProofs.SeifertSeparation.Proofs.KeyChain

/-!
# Surgeries on the key chain as Seifert fibred spaces

Bar-Natan and Lawrence write `S³(b; p₁/q₁, …, p_n/q_n)` for the Seifert fibred space with base
`S²`, bundle invariant `b` and the orbit invariants `(pᵢ, qᵢ)`, `0 < qᵢ < pᵢ`.
`Aarhus.IsSeifertSurgery` gives it by a surgery on the key chain.  Here the two are the same.

## Main statement

* `Checks.KeyChainSeifert.isSeifertSurgery_iff`: an oriented closed manifold is the surgery exactly
  when it has a Seifert fibration with these invariants.
-/

open scoped Manifold ContDiff
open Manifold3 FurtherProofs.SeifertSeparation FurtherTheory.KeyChainLens

namespace Checks.KeyChainSeifert

/-- A space with a Seifert fibration is connected when the space of its fibres is. -/
theorem connectedSpace {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)
    [ConnectedSpace (Quotient S.fibres)] : ConnectedSpace M := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Quotient S.fibres))
  obtain ⟨a, -⟩ := Quotient.exists_rep b
  have h := (isQuotientMap_quotient_mk' (s := S.fibres)).preimage_connectedComponent (fun y => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    convert S.isConnected_fibre x using 1
    ext z
    exact Quotient.eq) a
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.preimage_univ] at h
  exact connectedSpace_iff_connectedComponent.2 ⟨a, h.symm⟩

/-- **A surgery on the key chain is the Seifert fibred space with its invariants**: the oriented
manifold `M` is the surgery with the coefficient `-b` on the circle and `pᵢ / qᵢ` on the keys
exactly when it has a Seifert fibration over the 2-sphere with the invariants
`(b; (p₁, q₁), …, (p_n, q_n))`. -/
theorem isSeifertSurgery_iff {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hpq : ∀ i, 0 < q i ∧ q i < p i ∧ IsCoprime (p i : ℤ) (q i))
    (M : BordismB.ClosedOrientedManifold 3) :
    Aarhus.IsSeifertSurgery b p q M ↔
      ∃ S : SeifertFibration M.carrier, S.HasInvariants M.orientation
        ⟨b, true, 0, Finset.univ.val.map fun i => (p i, q i)⟩ := by
  have hp : ∀ i, 2 ≤ p i := fun i => by have := hpq i; omega
  constructor
  · rintro ⟨-, T, hT, hM⟩
    exact FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain hp hT hM
  · rintro ⟨S, hS⟩
    have h0 : Surface.IsOfType (Quotient S.fibres) 0 0 0 := hS.1
    have : ConnectedSpace (Quotient S.fibres) := h0.connectedSpace
    have := connectedSpace S
    obtain ⟨N, hN⟩ := exists_isChainSurgery (p := Fin.cons (-b) fun i => (p i : ℤ))
      (q := Fin.cons 1 q) (Fin.cases isCoprime_one_right fun i => (hpq i).2.2)
    obtain ⟨T, hT, hN'⟩ := id hN
    obtain ⟨S', hS'⟩ := FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain hp hT hN'
    have h0' : Surface.IsOfType (Quotient S'.fibres) 0 0 0 := hS'.1
    have : ConnectedSpace (Quotient S'.fibres) := h0'.connectedSpace
    have := connectedSpace S'
    obtain ⟨φ, hφ⟩ := diffeomorphic_of_hasInvariants hS' hS
    exact ⟨fun i => ⟨by have := hp i; omega, (hpq i).2.2⟩, hN.of_diffeomorph φ hφ⟩

end Checks.KeyChainSeifert
