import Canon.Bridge.Proofs.Export.Knot.Torres
import Canon.Export.Knot.TorresPotential.Statements

/-!
# The Torres formula for the Conway potential function: proof
-/

open scoped Manifold
open Complex

namespace Export

/-- The Torres formula: for a link `L'` whose last component is deleted to give `L`, the Conway
potential of `L'` at variables `v` with `0` on that component is
`exp (∑ lᵢ vᵢ) - exp (-∑ lᵢ vᵢ)` times the potential of `L` at `v`, where `lᵢ` is the linking
number of the `i`-th component with the deleted one.

Route: Torres' relation for the state sums of closed braids, the older theorem
`apply_of_component_one`, carried to numbered diagrams by
`Export.conwayPotential_apply_of_component_one`.  Departure: the potential of a diagram is
compared with that of a closed braid through Vogel's moves. -/
theorem conwayPotential_snoc_zero_proved {n : ℕ} (hn : 0 < n)
    (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (D' : Diagram.PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin (n + 1))
    (hD' : D'.IsNumberedDiagramOfSphere o' L' e')
    (D : Diagram.PD) (o : D.Orientation) (e : D.Component ≃ Fin n)
    (hD : D.IsNumberedDiagramOfSphere o (L'.sublink Fin.castSuccEmb) e)
    (v : Fin n → ℂ) (hv : ∀ i, exp (v i) ≠ exp (-v i)) :
    LinkPoly.conwayPotential D' o'
        (fun c => Units.mk0 (exp ((Fin.snoc v 0 : Fin (n + 1) → ℂ) (e' c))) (exp_ne_zero _)) =
      (exp (∑ i, (L'.sphereLinkingNumber i.castSucc (Fin.last n) : ℂ) * v i) -
          exp (-∑ i, (L'.sphereLinkingNumber i.castSucc (Fin.last n) : ℂ) * v i)) *
        LinkPoly.conwayPotential D o (fun c => Units.mk0 (exp (v (e c))) (exp_ne_zero _)) := by
  have hk : ∀ j, j ≠ Fin.last n ↔ j ∈ Set.range (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) := by
    refine fun j => ⟨fun hj => ?_, ?_⟩
    · obtain ⟨i, hi⟩ | hl := Fin.eq_castSucc_or_eq_last j
      · exact ⟨i, hi.symm⟩
      · exact absurd hl hj
    · rintro ⟨i, rfl⟩
      exact i.castSucc_ne_last
  simpa using conwayPotential_apply_of_component_one (ι := Fin.castSuccEmb) hk hn hD' hD
    (v := (Fin.snoc v 0 : Fin (n + 1) → ℂ)) (by simp) (fun i => by simpa using hv i)

end Export
