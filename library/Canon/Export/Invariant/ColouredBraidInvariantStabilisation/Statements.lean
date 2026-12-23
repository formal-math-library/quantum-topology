import Canon.Export.Invariant.ColouredBraidInvariant
import Canon.Export.FiniteType.StrandInclusion
import Canon.RootSystem.Highest
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The coloured braid invariant under stabilisation
-/

namespace Export

open QuantumGroup

/-- At a parameter `ζ` at which no nonzero Laurent polynomial with integer coefficients
vanishes, stabilising a coloured braid by `σ_n ^ ε`, `ε = ±1`, the new strand having the colour
`λ` of the last one, multiplies its coloured invariant by `s ^ (ε L (λ, λ + 2ρ))`.

Catalogue: qt-thm-w-export-iscolouredinvariant-stabilisation -/
theorem isColouredBraidInvariant_stabilisation {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type} [CommRing k]
    (ζ s : kˣ) (hζ : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom k) ζ))
    (hs : s ^ C.formDenominator = ζ) {n : ℕ} (β : Braid.BraidGroup (n + 1))
    (colour : Fin (n + 1) → I → ℤ) (hcolour : ∀ p i, 0 ≤ colour p i) (x : k)
    (hx : IsColouredBraidInvariant C ζ s β colour x) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsColouredBraidInvariant C ζ s
      (strandInclusion (n + 1) β *
        Braid.BraidGroup.σ (n := n + 2) ⟨n, Nat.lt_succ_self n⟩ ^ ε)
      (Fin.snoc colour (colour (Fin.last n)))
      (x * ((s ^ (ε * pairingExponent C (colour (Fin.last n))
        (colour (Fin.last n) + 2 • C.rho)) : kˣ) : k)) :=
  sorry

end Export
