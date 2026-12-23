/-
A pointed diagram on the Riemann sphere with two concentric circles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SphereSymmetries

/-!
# Concentric circles on the Riemann sphere

The circles of `SphereSymmetries.crossedDiagram` meet.  Pulled apart they are concentric.

## Main definition

* `FloerAnalysis.SphereSymmetries.concentricDiagram`: the diagram of two concentric circles.
-/

open Set Topology

noncomputable section

namespace FloerAnalysis.SphereSymmetries

open PlaneCircles SphereDiagrams

/-- Circles of radius `1` and `2` about `0`, basepoints `1 / 4` and `3`. -/
abbrev concentricDiagram : PointedDiagram :=
  twoPointed 0 0 1 2 (1 / 4) 3 one_pos two_pos (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Concentric circles do not meet. -/
theorem disjoint_concentricDiagram :
    Disjoint (range (concentricDiagram.lower 0)) (range (concentricDiagram.upper 0)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ hu
  have h := (coe_mem_range_planeCircle two_pos).1 hu
  simp [Circle.norm_coe] at h

/-- The circles of `crossedDiagram` meet above `1 / 4`. -/
theorem nonempty_crossedDiagram :
    (range (crossedDiagram.lower 0) ∩ range (crossedDiagram.upper 0)).Nonempty := by
  have h₀ : ‖(⟨1 / 4, √15 / 4⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    linarith
  have h₁ : ‖(⟨1 / 4, √15 / 4⟩ : ℂ) - 1 / 2‖ = 1 := by
    rw [show (⟨1 / 4, √15 / 4⟩ : ℂ) - 1 / 2 = ⟨-(1 / 4), √15 / 4⟩ by
      apply Complex.ext <;> norm_num, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    linarith
  exact ⟨((⟨1 / 4, √15 / 4⟩ : ℂ) : OnePoint ℂ),
    (coe_mem_range_planeCircle one_pos).2 (by rw [sub_zero, h₀]),
    (coe_mem_range_planeCircle one_pos).2 h₁⟩

end FloerAnalysis.SphereSymmetries
