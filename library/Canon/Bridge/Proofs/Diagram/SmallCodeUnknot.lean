/-
Connected alternating codes with at most one crossing are diagrams of the unknot.
-/
import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot

/-!
# Diagrams with at most one crossing

A connected alternating code with at most one crossing has one component, and the knot with such a
diagram is the unknot.

## Main results

* `Diagram.PD.numComponentsB_eq_one_of_numCrossings_le_one`.
* `Diagram.PD.IsDiagramOf.exists_isUnknot_of_numCrossings_le_one`.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {P : PD}

/-- A connected alternating code with at most one crossing has one component. -/
theorem numComponentsB_eq_one_of_numCrossings_le_one (hc : P.IsConnected) (ha : P.IsAlternating)
    (h1 : P.numCrossings ≤ 1) : P.numComponentsB = 1 := by
  rcases hc with ⟨h0, hl⟩ | ⟨hl, hg⟩
  · exact P.numComponents_eq_one_iff.2 (Or.inl ⟨h0, hl⟩)
  obtain ⟨c₀⟩ := hg.nonempty
  have hone : P.numCrossings = 1 := by
    have := c₀.isLt
    omega
  have hsub : ∀ c : P.Crossing, c = c₀ := fun c => Fin.ext (by omega)
  obtain ⟨⟨c, i⟩, he⟩ := ha.exists_edge_eq_rot_of_numCrossings_eq_one hone
  obtain rfl : c = c₀ := hsub c
  have hopp : ∀ k, P.componentOf (c, k + 2) = P.componentOf (c, k) := fun k =>
    P.componentOf_opp (c, k)
  have hnext : P.componentOf (c, i + 1) = P.componentOf (c, i) := by
    have := P.componentOf_edge (c, i)
    rwa [he] at this
  have hall : ∀ x : P.Component, x = P.componentOf (c, i) := by
    intro x
    rcases P.exists_eq_componentOf_or_loopComponent x with ⟨⟨c', j⟩, rfl⟩ | ⟨k, rfl⟩
    · obtain rfl : c' = c := hsub c'
      rcases (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 1 + 2) i j with
        rfl | rfl | rfl | rfl
      · rfl
      · exact hnext
      · exact hopp i
      · exact (hopp _).trans hnext
    · exact absurd k.isLt (by omega)
  rw [← card_component, Fintype.card_eq_one_iff]
  exact ⟨_, hall⟩

/-- A link with a connected alternating diagram with at most one crossing is the unknot. -/
theorem IsDiagramOf.exists_isUnknot_of_numCrossings_le_one {n : ℕ} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : P.IsDiagramOf o L)
    (hc : P.IsConnected) (ha : P.IsAlternating) (h1 : P.numCrossings ≤ 1) :
    ∃ h : n = 1, (h ▸ L).IsUnknot := by
  obtain rfl : n = 1 :=
    hP.numComponents_eq.symm.trans (numComponentsB_eq_one_of_numCrossings_le_one hc ha h1)
  obtain ⟨hr, hk⟩ := hP.represents_and_isKnotDiagram
  exact ⟨rfl, Knot.Link.isUnknot_toPeriodOne_iff.1
    (hr.isUnknot_of_numCrossings_le_one hk h1)⟩

end PD

end Diagram
