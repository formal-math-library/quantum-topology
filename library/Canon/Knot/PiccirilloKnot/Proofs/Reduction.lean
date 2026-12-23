/-
Reduction of the nonvanishing of Rasmussen's invariant of Piccirillo's knot to a colour cycle.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Lemmas.Khovanov.ColourCycle.PiccirilloPoints
import Canon.Lemmas.Knot.RasmussenInvariantSum

/-!
# Piccirillo's knot: reduction to a colour cycle

* `Knot.rasmussenInvariant_ne_zero_of_colourCycle`: values at the colourings of the points of the
  diagram that satisfy the local equations, have high degree and do not vanish at an alternating
  colouring make Rasmussen's invariant of Piccirillo's knot nonzero.
-/

open scoped Manifold

namespace Knot

open Diagram KhovanovB

/-- **A colour cycle makes the invariant nonzero.** -/
theorem rasmussenInvariant_ne_zero_of_colourCycle
    (u : piccirilloKnotDiagram.State → (Fin 110 → Bool) → ℂ)
    (heq : ∀ s κ, ColourCycle.Invariant (piccirilloPoints.perm s) κ →
      ∑ c : piccirilloKnotDiagram.Crossing,
        (if s c = true then (edgeSign (Function.update s c false) c : ℂ) *
          ColourCycle.flip (piccirilloPoints.a c) (piccirilloPoints.b c) κ *
            u (Function.update s c false) κ else 0) = 0)
    (hdeg : ∀ s, u s ∈ ColourCycle.Fil (piccirilloPoints.perm s)
      (17 - ((Finset.univ.filter fun c => s c = true).card : ℤ)))
    (hne : ∃ s κ, ColourCycle.Invariant (piccirilloPoints.perm s) κ ∧
      (∀ c, κ (piccirilloPoints.a c) ≠ κ (piccirilloPoints.b c)) ∧ u s κ ≠ 0)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsPiccirilloKnot K) : rasmussenInvariant K ≠ 0 := by
  obtain ⟨o, hD⟩ := hK
  have h := three_le_sMax_piccirilloKnotDiagram o u heq hdeg hne
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD, rasmussenS]
  omega

end Knot
