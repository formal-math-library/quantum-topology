/-
The band of positive orientation that has the same core and the same waves as a given band.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# The oriented band

Turn a negative band by a half turn.  The core and the graph of `η sin (s - ψ)` stay the same, and
in the positive band the graph rises through its zero at `ψ`, whatever the band was.

## Main results

* `FloerAnalysis.HS.orientedBand`: the positive band.
-/

noncomputable section

open Set FloerAnalysis.Isotopy
open scoped Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

open Classical in
/-- The band itself if it is positive, otherwise its half turn. -/
def orientedBand (G : ℝ × ℝ → S) : ℝ × ℝ → S :=
  if IsPositiveAt G 0 then G else flipBand G

/-- The oriented band takes the values of the band, with a shift of the angle and a sign. -/
theorem exists_orientedBand_eq (G : ℝ × ℝ → S) :
    ∃ a e : ℝ, ((IsPositiveAt G 0 ∧ a = 0 ∧ e = 1) ∨ (¬IsPositiveAt G 0 ∧ a = π ∧ e = -1)) ∧
      ∀ p : ℝ × ℝ, orientedBand G p = G (p.1 + a, e * p.2) := by
  by_cases h : IsPositiveAt G 0
  · exact ⟨0, 1, Or.inl ⟨h, rfl, rfl⟩, fun p => by simp [orientedBand, h]⟩
  · exact ⟨π, -1, Or.inr ⟨h, rfl, rfl⟩, fun p => by simp [orientedBand, h, flipBand]⟩

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The oriented band is a band. -/
theorem isBand_orientedBand {G : ℝ × ℝ → S} (hG : IsBand G) : IsBand (orientedBand G) := by
  rw [orientedBand]
  split_ifs
  exacts [hG, hG.flipBand]

/-- The oriented band is positive. -/
theorem isPositive_orientedBand {G : ℝ × ℝ → S} (hG : IsBand G) :
    IsPositiveAt (orientedBand G) 0 := by
  rw [orientedBand]
  split_ifs with h
  exacts [h, hG.isPositive_flipBand.2 h]

end FloerAnalysis.HS
