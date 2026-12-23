/-
From the closed braid to the model wound round the first axis.
-/
import Canon.Lemmas.Braid.ShortCircuitClosure.Model
import Canon.Lemmas.Braid.ShortCircuitClosure.RoundCore

/-!
# The closed braid as the model wound round an axis

The model knot of a short-circuit closure (`Braid.ShortCircuitClosure.model`) lies in the plane of
the picture outside the box.  Wound round the first axis (`Braid.ShortCircuitClosure.roundCurve`)
it is a closed braid with a horizontal axis, whose turns are the pairs of a stage down an even
strand and a stage up the next odd strand.

## Main result

* `Braid.ShortCircuitClosure.exists_isotopicB_roundCurve_of_confHomotopic`: a closed braid of a
  word, which is a knot of `k + 1` turns, is isotopic to the round curve as soon as its loop of
  configurations is homotopic to the loop of the round curve.
-/

open scoped ContDiff Manifold

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-- **From the closed braid to the round curve.** Let `K` be the closed braid of a word `w` on
`k + 1` strands, running through all the slots from the slot `0`, whose loop of configurations is
homotopic to the loop of the round curve of the braid `Γ`. Then `K` is isotopic to the knot that
runs through the round curve. -/
theorem exists_isotopicB_roundCurve_of_confHomotopic (hk : 1 ≤ k)
    {Γ : Fin (2 * k + 1) → ℝ → ℂ}
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ))
    {w : List (Fin (k + 1 - 1) × Bool)}
    (hw : Function.minimalPeriod (strandPerm w) 0 = k + 1)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosedBraidFrom w (fun _ => 0) K)
    (hloop : ConfHomotopic (strandPerm w) (fun a θ => (ClosedBraid.strandPos w a θ).1)
      (fun a θ => (ClosedBraid.strandPos w a θ).2) (loopRadius hk Γ) (loopHeight hk Γ)) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L ∧ ∀ t, L 0 t = roundCurve hk Γ ((k + 1) * t / π) := by
  have hπ := pi_pos
  obtain ⟨L, iso, hL⟩ := exists_isotopicB_round_of_confHomotopic hK hloop (R := 2)
    fun a θ => by
      have := one_le_radius hk hΓ (2 * a + θ / π)
      rw [loopHeight]
      linarith
  refine ⟨L, iso, fun t => ?_⟩
  have hθ : ((k + 1 : ℕ) : ℝ) * t = π * (((k : ℝ) + 1) * t / π) := by
    push_cast
    field_simp
  have hu : 2 * (((0 : Fin (k + 1)) : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * t / π = (k + 1) * t / π := by
    push_cast
    simp
  rw [hL, hw]
  simp only [loopRadius, loopHeight, roundCurve, hu, ← hθ]
  ext j
  fin_cases j
  · simp
    ring
  · simp
  · simp

end ShortCircuitClosure

end Braid
