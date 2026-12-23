import Canon.Export.Invariant.ExistsColouredBraidInvariant.Statements
import Canon.Lemmas.Export.Invariant.ColouredQuantumTrace

/-!
# Existence of the coloured braid invariant

Every braid coloured by dominant weights, constantly on its components, has a quantum trace.
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum of finite type, a field of characteristic zero and a nonzero parameter with
an `L`-th root, every braid with a colouring by dominant weights constant on its components has a
coloured invariant.

Route: the crossing of the finitely many Weyl modules that occur is the image of a crossing over
`ℤ[T, T⁻¹]`, where it is compared with the braiding over a field. So it gives a braid action
(`Export.exists_braidHom_weylCrossing`) that is the same for all reduced words of the longest
element (`Export.weylCrossing_eq_of_isLongestWord`), and the trace exists
(`Export.exists_isBraidQuantumTrace`). Departure: the characteristic of the field is not used. -/
theorem exists_isColouredBraidInvariant_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type} [Field k] [CharZero k] (ζ s : kˣ)
    (hs : s ^ C.formDenominator = ζ) {J : Type} (l : J → I → ℤ)
    (hl : ∀ j i, 0 ≤ l j i) {n : ℕ} (β : Braid.BraidGroup n) (colour : Fin n → J)
    (hcolour : ∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) :
    ∃ x : k, IsColouredBraidInvariant C ζ s β (fun p => l (colour p)) x := by
  classical
  have := Fintype.ofFinite (Set.range fun p => l (colour p))
  have hg : ∀ c : Set.range (fun p => l (colour p)), ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩ i
    exact hl _ i
  have := ColouredBraid.free_weylModules hC (k := k) ζ hg
  have := ColouredBraid.finite_weylModules hC (k := k) ζ hg
  obtain ⟨x, hx⟩ := exists_isBraidQuantumTrace (k := k)
    (g := fun c : Set.range (fun p => l (colour p)) => (c : I → ℤ)) hC
    hg hs β (Set.rangeFactorization _)
    fun p => Subtype.ext (congrArg l (hcolour p))
  exact ⟨x, hC, hg, hx⟩

end Export
