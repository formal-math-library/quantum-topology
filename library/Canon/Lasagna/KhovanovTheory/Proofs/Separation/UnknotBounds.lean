/-
The bounds of the rows of the cables of the unknot with framing minus one.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Bounds
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedCircle
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.KinkedCircle
import Canon.Lemmas.Knot.SphereCable

/-!
# The top line of the unknot with framing minus one

In a lasagna algebra of `KhR₂` over a field of characteristic zero the cables of odd class of the
great circle with framing `-1` have in homological degree zero nothing more than `1` above their
numbers of strands, and a line there.

## Main results

* `Lasagna.Theory.IsKhRTwo.cableRow_bounds_unknot`: at and above the line.
-/

open scoped Manifold ContDiff DirectSum
open Metric Module Kirby.ExoticTrace

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

/-- **The line of the unknot** with framing minus one is at height `1`. -/
theorem Theory.IsKhRTwo.cableRow_bounds_unknot (hA : A.IsKhRTwo)
    (hL : L.IsotopicB Knot.unknot.toSphere) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    (∀ j : ℤ, cableSize k.1 + 1 < j → A.cableRow T k.1 j = ⊥) ∧
      (∀ v ∈ A.cableRow T k.1 (cableSize k.1 + 1), v ≠ 0 →
        ∀ w ∈ A.cableRow T k.1 (cableSize k.1 + 1), ∃ s : F, w = s • v) ∧
      A.cableRow T k.1 (cableSize k.1 + 1) ≠ ⊥ := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkCode hL
  exact hA.cableRow_bounds T ho hw hT hα 1
    (fun r od hneg => finrank_homology_cable_kinkCode T ho hw hT r od hneg) k

/-- The great circle is a trivial knot. -/
theorem isotopic_greatCircle_unknot :
    Knot.SphereTube.greatCircle.IsotopicB Knot.unknot.toSphere := by
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact Knot.Link.IsotopicB.refl _

end Lasagna

end
