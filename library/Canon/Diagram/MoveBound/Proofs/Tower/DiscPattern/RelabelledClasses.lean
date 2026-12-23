/-
The classes on band ends when the corners of the tetrahedra are named anew.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RelabelledFaces
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatClasses

/-!
# Classes of band ends after naming anew

Numbers in two namings of the corners with the same bands have the same faces, so the same faces
on band ends and the same classes of them, and a bound for the counts of the classes goes along.

## Main results

* `LowDimensionalTopology.Tower.endFaces_eq_of_bands`: the same faces on band ends.
* `LowDimensionalTopology.Tower.natAbs_classFaces_le_of_bands`: a bound for the classes goes along.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V V' : τ → Fin 4 → Fin N} {x x' : τ × Fin 10 → ℕ}
  (h : IsLabelledNumbers V x) (h' : IsLabelledNumbers V' x')
  (hr : ∀ t, range (V' t) = range (V t)) (hc : cutComplement V' x' = cutComplement V x)
  (hb : placedBand V' x' {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4})
include h h' hr hc hb

/-- **The faces on band ends are the same.** -/
theorem endFaces_eq_of_bands (k : Fin 3) : endFaces V' x' k = endFaces V x k := by
  ext C
  simp only [endFaces, mem_ofPred_eq, hb, exists_isFaceOf_iff h h' hr hc hb]

/-- **A bound for the counts of the classes goes along.** -/
theorem natAbs_classFaces_le_of_bands {B₀ : ℕ} (hD : ∀ C : EndClass V x,
    ((classFaces C 1).ncard - ((classFaces C 0).ncard : ℤ) -
      {D : endFaces V x 2 | Quotient.mk _ D = C}.ncard).natAbs ≤ B₀) (C : EndClass V' x') :
    ((classFaces C 1).ncard - ((classFaces C 0).ncard : ℤ) -
      {D : endFaces V' x' 2 | Quotient.mk _ D = C}.ncard).natAbs ≤ B₀ := by
  have key : ∀ F : Fin 3 → Set (Finset (Fin N → ℝ)), F = endFaces V x →
      ∀ C : Quotient (Relation.EqvGen.setoid fun C D : F 2 => ∃ E ∈ F 1, E ⊆ C.1 ∧ E ⊆ D.1),
        ({E ∈ F 1 | ∃ D : F 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard -
          ({E ∈ F 0 | ∃ D : F 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard : ℤ) -
          {D : F 2 | Quotient.mk _ D = C}.ncard).natAbs ≤ B₀ := by
    rintro F rfl
    exact hD
  exact key _ (funext (endFaces_eq_of_bands h h' hr hc hb)) C

end LowDimensionalTopology.Tower
