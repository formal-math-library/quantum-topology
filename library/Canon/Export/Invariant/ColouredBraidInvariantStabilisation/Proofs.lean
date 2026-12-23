import Canon.Export.Invariant.ColouredBraidInvariantStabilisation.Statements
import Canon.Lemmas.Export.Invariant.ColouredQuantumTrace

/-!
# Stabilisation of the coloured braid invariant

A stabilisation multiplies the invariant by a power of the root of the parameter.
-/

namespace Export

open QuantumGroup

/-- Stabilising a coloured braid by `σ_n ^ ε` multiplies its coloured invariant by
`s ^ (ε L (λ, λ + 2ρ))`, `λ` the colour of the last strand.

Route: the colours that occur stay the same (`Export.IsBraidQuantumTrace.congr_set`) and the
colouring stays constant on components (`Export.snoc_toPerm_stabilisation`). The partial trace
over the new strand of the crossing against `K_{2ρ}` is the twist, a scalar on a Weyl module,
computed over a field of rational functions and carried through `ℤ[T, T⁻¹]` to the parameter
(`Export.trace_weylStabilisation`, `Export.IsBraidQuantumTrace.stabilisation`). Departure: the
injectivity of the evaluation is not needed. -/
theorem isColouredBraidInvariant_stabilisation_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type} [CommRing k]
    (ζ s : kˣ) (_hζ : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom k) ζ))
    (hs : s ^ C.formDenominator = ζ) {n : ℕ} (β : Braid.BraidGroup (n + 1))
    (colour : Fin (n + 1) → I → ℤ) (hcolour : ∀ p i, 0 ≤ colour p i) (x : k)
    (hx : IsColouredBraidInvariant C ζ s β colour x) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsColouredBraidInvariant C ζ s
      (strandInclusion (n + 1) β *
        Braid.BraidGroup.σ (n := n + 2) ⟨n, Nat.lt_succ_self n⟩ ^ ε)
      (Fin.snoc colour (colour (Fin.last n)))
      (x * ((s ^ (ε * pairingExponent C (colour (Fin.last n))
        (colour (Fin.last n) + 2 • C.rho)) : kˣ) : k)) := by
  classical
  obtain ⟨_, hl, hval⟩ := hx
  have := ColouredBraid.free_weylModules hC (k := k) ζ hl
  have := ColouredBraid.finite_weylModules hC (k := k) ζ hl
  have hl' : ∀ c : Set.range (Fin.snoc colour (colour (Fin.last n))), ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, q, rfl⟩ i
    induction q using Fin.lastCases with
    | last => simpa using hcolour (Fin.last n) i
    | cast p => simpa using hcolour p i
  have := ColouredBraid.free_weylModules hC (k := k) ζ hl'
  have := ColouredBraid.finite_weylModules hC (k := k) ζ hl'
  have := Fintype.ofFinite (Set.range colour)
  obtain ⟨e, rfl⟩ : ∃ e : ℤˣ, (e : ℤ) = ε := by
    rcases hε with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  refine ⟨hC, hl', ?_⟩
  rw [show colour (Fin.last n) + 2 • C.rho = fun i => colour (Fin.last n) i + 2 from
    funext fun i => by simp [CartanDatum.rho]]
  refine IsBraidQuantumTrace.congr_set ?_ ?_
    (IsBraidQuantumTrace.stabilisation (g := fun c : Set.range colour => (c : I → ℤ)) hC hl hs
      hval e)
  · ext c
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.castSucc, by simp⟩
    · rintro ⟨q, rfl⟩
      induction q using Fin.lastCases with
      | last => exact ⟨Fin.last n, by simp⟩
      | cast p => exact ⟨p, by simp⟩
  · intro q
    induction q using Fin.lastCases with
    | last => simp [Set.rangeFactorization]
    | cast p => simp [Set.rangeFactorization]

end Export
