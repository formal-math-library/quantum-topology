/-
First lemmas: regions between round circles.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Regions between round circles: first lemmas
-/

open Set Metric Complex

noncomputable section

namespace FloerAnalysis.HS

/-- An open bounded convex non-empty set of the plane is homeomorphic to the unit disc. -/
theorem nonempty_homeomorph_ball_of_convex {D : Set ℂ} (ho : IsOpen D) (hc : Convex ℝ D)
    (hne : D.Nonempty) (hb : Bornology.IsBounded D) : Nonempty (D ≃ₜ ball (0 : ℂ) 1) := by
  obtain ⟨h, h1, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rwa [ho.interior_eq]) hb
  rw [ho.interior_eq] at h1
  exact ⟨(h.image D).trans (Homeomorph.setCongr h1)⟩

end FloerAnalysis.HS

end
