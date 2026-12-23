/-
Rasmussen's invariant of a slice knot: proof.
-/
import Canon.Khovanov.SliceVanishing.Statements
import Canon.Khovanov.SliceGenus.Proofs

/-!
# Rasmussen's invariant vanishes on slice knots: proof

The bound `|s| ≤ 2 g*` holds for every diagram of the knot, and a slice knot has `g* = 0`.

## Main results

* `Knot.rasmussenInvariant_eq_zero_of_isSlice_proved`.
-/

open scoped Manifold

namespace Knot

/-- Rasmussen's invariant of a slice knot is zero.

Route: the case of genus zero of Rasmussen's Theorem 1,
`KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved`, at a diagram of `K`
(`Diagram.PD.exists_isDiagramOfSphere_link`). -/
theorem rasmussenInvariant_eq_zero_of_isSlice_proved
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : IsSlice K) :
    rasmussenInvariant K = 0 := by
  have h : ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K :=
    Diagram.PD.exists_isDiagramOfSphere_link K
  have hs : rasmussenInvariant K = KhovanovB.rasmussenS h.choose h.choose_spec.choose := rfl
  have hg : sliceGenus K = 0 := hK
  have hb := KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved K h.choose h.choose_spec.choose
    h.choose_spec.choose_spec
  rw [hg, Nat.cast_zero, mul_zero, abs_nonpos_iff] at hb
  rw [hs, hb]

end Knot
