/-
The projection of the group of a Montesinos row onto the polygon group.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Standard
import Canon.Bridge.Proofs.Montesinos.RowQuotient

/-!
# The projection of a Montesinos row

The orbifold quotient of a row group, for the row of `M(e; r)`.

## Main results

* `Montesinos.exists_rowProjection`
-/

noncomputable section

open Diagram (RowGroup)
open PolygonPlane (cycleCoxeter)

namespace Montesinos

/-- The row of `M(e; r)` projects onto the cycle group of its denominators. -/
theorem exists_rowProjection (e : ℤ) {r : List ℚ} [NeZero r.length] {hr : 3 ≤ r.length}
    {hden : ∀ i, 2 ≤ denominator r i} :
    ∃ π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group,
      IsRowProjection π := by
  obtain ⟨π, h₁, h₂, h₃, h₄⟩ := Diagram.RowGroup.exists_cycleQuotient (c := rowValues e r) hr
    hden (length_rowValues e r) fun j => by
      rw [← chainDenominator_eq, PolygonPlane.chainDenominator,
        Nat.mod_eq_of_lt (j.2.trans_eq (length_rowValues e r))]
      split_ifs <;> simp
  exact ⟨π, h₁, h₂, h₃, h₄.le⟩

end Montesinos

end
