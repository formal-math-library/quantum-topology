import Canon.Khovanov.SliceGenus.Proofs
import Canon.Knot.CassonGordon.Statements
import Canon.Lemmas.Knot.AlgebraicallySlice.Example
import Canon.Lemmas.Knot.SeifertMatrixSurface

/-!
# The proof of `Knot.exists_isAlgebraicallySlice_not_isSlice_proved`

The witness is the closed braid of `Knot.algebraicallySliceWord`.  Its Alexander polynomial is
`1`, so every Seifert form of it is metabolic, and its Rasmussen invariant is at least `2`,
while `|s| ≤ 2 g_*` for the slice genus `g_*`.  This differs from the characters of Casson and
Gordon on branched covers and gives the smooth statement only.

## Main results

* `Knot.exists_isAlgebraicallySlice_not_isSlice_proved`
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Existence of algebraically slice knots that are not slice.**

Route: Rasmussen's bound on the slice genus
(`KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved`), the slice-Bennequin bound for braid
closures (`KhovanovB.exponent_sub_add_one_le_rasmussenS_closureDiagram`) and the metaboliser of
a trivial Alexander polynomial (`Matrix.exists_metaboliser_of_laurent_det_eq_one`), on a closed
braid with six strands and exponent sum `7`.
Departure: the survey deduces existence from the theorem of Casson and Gordon and from Litherland's
formula for their invariants of satellites (Theorem 5.1), which are not used here. -/
theorem exists_isAlgebraicallySlice_not_isSlice_proved :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsAlgebraicallySlice K ∧ ¬ IsSlice K := by
  obtain ⟨L, g, S, D, o, hS, hM, hD, hs⟩ := exists_metabolic_rasmussenS_ne_zero
  obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ := hS.exists_curves one_pos
  refine ⟨L.toSphere, ⟨g, S, ⟨L, F, ν, Link.IsotopicB.refl _, ⟨hF, hν, hunit, ho⟩, a, S, 1, hsm,
    hb, hS, by rw [Matrix.det_one]; exact isUnit_one, by simp⟩, hM⟩, fun h => hs ?_⟩
  have habs := KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved L.toSphere D o hD
  have h0 : sliceGenus L.toSphere = 0 := h
  rw [h0, Nat.cast_zero, mul_zero, abs_nonpos_iff] at habs
  exact habs

end Knot
