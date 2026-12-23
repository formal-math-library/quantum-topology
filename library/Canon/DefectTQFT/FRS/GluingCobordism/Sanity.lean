import Canon.DefectTQFT.FRS.GluingCobordism
import Canon.Lemmas.DefectTQFT.FRS.RoundSphere

/-!
# Tests for the hemispheres of the round sphere

* The unit sphere of space is that of Euclidean space, and is the union of the two hemispheres.
* A hemisphere has its pole in it, but not the other one, and the reflection exchanges the two.
-/

namespace DefectTQFT.FRS.GluingCobordismTest

open DefectTQFT.RoundSphere

/-- The unit sphere is that of Euclidean space. -/
theorem mem_roundSphere_iff (p : ℝ × ℝ × ℝ) : p ∈ roundSphere ↔ ‖toE3 p‖ = 1 := by
  rw [norm_toE3, Real.sqrt_eq_one]
  rfl

/-- The unit sphere is the union of the hemispheres. -/
theorem hemisphere_union : hemisphere true ∪ hemisphere false = roundSphere := by
  ext p
  simp only [hemisphere, Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
  exact and_iff_left (by simpa using le_total 0 p.2.2)

/-- A hemisphere has just its own pole in it. -/
theorem pole_mem_hemisphere_iff (b c : Bool) : pole b ∈ hemisphere c ↔ b = c := by
  cases b <;> cases c <;> simp [hemisphere, roundSphere, pole]

/-- The reflection exchanges the hemispheres. -/
theorem flipZ_mem_hemisphere_iff (b : Bool) (p : ℝ × ℝ × ℝ) :
    flipZ p ∈ hemisphere b ↔ p ∈ hemisphere !b := by
  cases b <;> simp [hemisphere, roundSphere, flipZ]

end DefectTQFT.FRS.GluingCobordismTest
