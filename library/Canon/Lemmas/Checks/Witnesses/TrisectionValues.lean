/-
The trisection invariant tells the product of a circle and a 3-sphere from the 4-sphere.
-/
import Canon.Trisection.Invariant.Sanity

/-!
# Two trisection diagrams with different values

The cyclic triplet of `ℤ/N` has a positive root.  With it the 4-sphere has the value `1`, while the
diagram of `S¹ × S³` has the value `N`.  So for `N ≥ 2` the number `1` is no value of the second
diagram.

## Main result

* `Checks.TrisectionValues.exists_not_isInvariantValueAt`
-/

open Trisection Trisection.InvariantSanity HandleCalculus Hopf.TripletSanity

namespace Checks.TrisectionValues

/-- **The value of the 4-sphere is not one of the product of a circle and a 3-sphere**, for the
cyclic triplet of `ℤ/N` with `N ≥ 2` and its positive root. -/
theorem exists_not_isInvariantValueAt {N : ℕ} [NeZero N] (hN : N ≠ 1) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) :
    ∃ ξ : ℂˣ,
      IsInvariantValueAt (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) ξ DiagramModels.stabilisingReversed 1 ∧
      ¬ IsInvariantValueAt (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) ξ Stabilising.parallelDiagram 1 := by
  obtain ⟨r, hr, h⟩ := (isInvariantValue_cyclic_parallel hω N).2 rfl
  refine ⟨_, (isInvariantValueAt_stabilising h.1 h.2.1 1).2 rfl, fun h' => hN ?_⟩
  exact_mod_cast isInvariantValueAt_unique h' h

end Checks.TrisectionValues
