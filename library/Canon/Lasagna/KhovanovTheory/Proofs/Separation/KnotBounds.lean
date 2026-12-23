/-
The bounds of the rows of the cables of the knot with traces that are told apart.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Bounds
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorLine
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedMirror

/-!
# The top line of `J(2, -3)` with framing minus one

In a lasagna algebra of `KhR₂` over a field of characteristic zero the cables of odd class of
`J(2, -3)` with framing `-1` have in homological degree zero nothing more than `3` above their
numbers of strands, a line there, and less than `C(n, 2)` dimensions one below the number `n` of
strands, for a single strand none; one above that number they have at most `n` dimensions.

## Main results

* `Lasagna.Theory.IsKhRTwo.cableRow_bounds_doubleTwist`: at and above the line.
* `Lasagna.Theory.IsKhRTwo.finrank_cableRow_le_cableSize_doubleTwist`: two below the line.
* `Lasagna.Theory.IsKhRTwo.finrank_cableRow_add_one_le_choose_doubleTwist`: below the line.
* `Lasagna.Theory.IsKhRTwo.cableRow_zero_eq_bot_doubleTwist`: a single strand.
-/

open scoped Manifold ContDiff DirectSum
open Metric Module Kirby.ExoticTrace

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

/-- **The line of `J(2, -3)`** is at height `3`. -/
theorem Theory.IsKhRTwo.cableRow_bounds_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    (∀ j : ℤ, cableSize k.1 + 3 < j → A.cableRow T k.1 j = ⊥) ∧
      (∀ v ∈ A.cableRow T k.1 (cableSize k.1 + 3), v ≠ 0 →
        ∀ w ∈ A.cableRow T k.1 (cableSize k.1 + 3), ∃ s : F, w = s • v) ∧
      A.cableRow T k.1 (cableSize k.1 + 3) ≠ ⊥ := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  exact hA.cableRow_bounds T ho hw1 hT hα 3
    (fun r od hneg => finrank_homology_cable_kinkedMirror_line r T ho hT hw1 hneg) k

/-- **The row two below the line of `J(2, -3)`.** -/
theorem Theory.IsKhRTwo.finrank_cableRow_le_cableSize_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 + 3 - 2)) ∧
      (finrank F (A.cableRow T k.1 (cableSize k.1 + 3 - 2)) : ℤ) ≤ cableSize k.1 := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  exact hA.finrank_cableRow_le_cableSize T ho hw1 hT hα 3
    (fun r _ hneg => finrank_homology_cable_kinkedMirror_second_le r hw1 hneg) k

/-- **The row below the line of `J(2, -3)`.** -/
theorem Theory.IsKhRTwo.finrank_cableRow_add_one_le_choose_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) (hk : 3 ≤ cableSize k.1) :
    FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 - 1)) ∧
      finrank F (A.cableRow T k.1 (cableSize k.1 - 1)) + 1 ≤ (cableSize k.1).toNat.choose 2 := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  exact hA.finrank_cableRow_add_one_le_choose T ho hw1 hT hα
    (fun r _ hneg hr => (finrank_homology_cable_kinkedMirror_add_one_le r hw1 hneg).1 hr) k hk

/-- **A single strand of `J(2, -3)`** has nothing in the bidegree `(0, 0)`. -/
theorem Theory.IsKhRTwo.cableRow_zero_eq_bot_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) (hk : cableSize k.1 = 1) :
    A.cableRow T k.1 0 = ⊥ := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  refine hA.cableRow_zero_eq_bot T ho hw1 hT hα (fun od hneg => ?_) k hk
  refine (finrank_homology_cable_kinkedMirror_add_one_le 0 hw1 (oδ := od) ?_).2 rfl
  rw [hneg]
  simp

end Lasagna

end
