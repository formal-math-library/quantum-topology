/-
Component-preserving mutation of links and homology over the field with two elements: proofs.
-/
import Canon.Khovanov.Mutation.Proofs
import Canon.FurtherTheorems.KhovanovMutation.Statements

/-!
# Component-preserving mutation and homology over `𝔽₂`: proofs

* `FurtherTheorems.KhovanovMutation.nonempty_homology_linearEquiv_proved`: Khovanov homology.
* `FurtherTheorems.KhovanovMutation.nonempty_leeHomology_iso_proved`: Lee homology.
-/

open scoped Manifold

namespace FurtherTheorems.KhovanovMutation

open KhovanovB

/-- **Mod 2 Khovanov homology of mutant links**, proved.

Route: a mutant is isotopic to a link that differs by a half turn of a ball
(`Knot.Link.IsMutant.exists_turnedPair`), and the two have diagrams that differ by turning a disc,
with isomorphic homologies over `𝔽₂` (`Knot.TurnedPair.nonempty_evenHomologyEquiv`).  Departure:
the source turns the bracket of the tangle in the ball; here the complexes of the two diagrams are
compared, read as odd complexes modulo 2, and the strands of the ball need not lie on the same
components. -/
theorem nonempty_homology_linearEquiv_proved {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) := by
  obtain ⟨L₁, L₁', φ, a, h₁, ⟨hm, -⟩, h₂⟩ := h
  have hmut : L.IsMutant L' := ⟨L₁, L₁', φ, a, h₁, hm, h₂⟩
  obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := hmut.exists_turnedPair
  exact T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD hD' i j

/-- **Mod 2 Lee homology of mutant links**, proved.

Route: over `𝔽₂` the dimensions of the Khovanov homology of a diagram fix its Lee homology
(`KhovanovB.nonempty_leeHomologyIso_of_finrank_homology_eq`), and these dimensions agree by
`FurtherTheorems.KhovanovMutation.nonempty_homology_linearEquiv_proved`.  Departure: the source
applies a functor to the invariant bracket; here the Lee homology is recovered from the dimensions
of the Khovanov homology. -/
theorem nonempty_leeHomology_iso_proved {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ) (hσ : IsSignAssignment D σ)
    (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ) (hσ' : IsSignAssignment D' σ')
    (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
      (rankTwoComplex (0 : ZMod 2) 1 D' o' σ' hσ').homology i) :=
  nonempty_leeHomologyIso_of_finrank_homology_eq o o'
    (fun i j => (nonempty_homology_linearEquiv_proved L L' h D D' o o' hD hD' i j).elim
      fun e => e.finrank_eq) hσ hσ' i

end FurtherTheorems.KhovanovMutation
