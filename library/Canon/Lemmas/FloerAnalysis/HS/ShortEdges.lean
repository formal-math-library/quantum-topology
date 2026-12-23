/-
The edges of a non-negative triangle in the thin band between a circle and its translate are short.
-/
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# Short edges

A small translate meets its circle in two points, between which the band has two lenses, one on
either side of the circle.  A domain that vanishes outside the band and is non-negative has, on
the circle and on the translate, passages of opposite signs in the two lenses.  If the short path
from the top point to the vertex passes neither of the two sample angles, this forces the edge to
be that short path: the small triangle is the only non-negative one.

## Main results

* `FloerAnalysis.HS.crossCount_eq_of_signs`: passages of opposite signs force the short edge.
* `FloerAnalysis.HS.crossCount_eq_of_eq_zero`: so does one passage that vanishes.
-/

namespace FloerAnalysis.HS

/-- Two paths of angles with the same ends on the circle differ in every passage by one number of
turns. -/
theorem exists_crossCount_eq_add {s t s' t' : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (ht : Circle.exp t' = Circle.exp t) :
    ∃ m : ℤ, ∀ θ, crossCount θ s' t' = crossCount θ s t + m := by
  obtain ⟨i, rfl⟩ := Circle.exp_eq_exp.1 hs
  obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 ht
  refine ⟨j - i, fun θ => ?_⟩
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have e : ∀ (x : ℝ) (n : ℤ),
      (x + n * (2 * Real.pi) - θ) / (2 * Real.pi) = (x - θ) / (2 * Real.pi) + n := fun x n => by
    field_simp
    ring
  simp only [crossCount, e, Int.floor_add_intCast]
  ring

/-- A path with the ends of the short one that has no passage at an angle which the short one does
not pass has all its passages. -/
theorem crossCount_eq_of_eq_zero {s t s' t' φ : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (ht : Circle.exp t' = Circle.exp t) (h : crossCount φ s t = 0) (h' : crossCount φ s' t' = 0)
    (θ : ℝ) : crossCount θ s' t' = crossCount θ s t := by
  obtain ⟨m, hm⟩ := exists_crossCount_eq_add hs ht
  rw [hm θ]
  have := hm φ
  omega

/-- A path with the ends of the short one whose passages at two angles that the short one does not
pass have opposite signs has all its passages. -/
theorem crossCount_eq_of_signs {s t s' t' φ₁ φ₂ : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (ht : Circle.exp t' = Circle.exp t) (h₁ : crossCount φ₁ s t = 0) (h₂ : crossCount φ₂ s t = 0)
    (hnonneg : 0 ≤ crossCount φ₁ s' t') (hnonpos : crossCount φ₂ s' t' ≤ 0) (θ : ℝ) :
    crossCount θ s' t' = crossCount θ s t := by
  obtain ⟨m, hm⟩ := exists_crossCount_eq_add hs ht
  rw [hm θ]
  have := hm φ₁
  have := hm φ₂
  omega

end FloerAnalysis.HS
