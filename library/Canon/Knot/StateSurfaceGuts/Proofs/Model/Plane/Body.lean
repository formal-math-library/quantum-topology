/-
The body under the white discs of a level.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Basic

/-!
# The body under a level of the white discs

Under the white discs of the level `s` lies the body made of the space under their height and of
the tunnels between their leaves at the crossings, all inside a box that the disc of the unbounded
face bends round.  Between the levels `-1` and `1` lie the slabs; the body of the level `-1` is
made of the lower balls, and the upper ball is outside the body of the level `1`.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.underBody`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.underBody_nonpos`
-/

open Real Set

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The body under the level `s`, inside the box of size `R + s`. -/
def underBody (r R s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {P | ∃ q z, P = lift q z ∧ ‖q‖ ≤ R + s ∧ -(R + s) ≤ z ∧
    z ≤ SkeinStructure.Guts.BoxLeaf.floor (2 + s)} ∪
  ⋃ x, X.boxSpace x '' {P | ∃ p ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (-(2 + s)) (2 + s),
    ∃ l ∈ Icc (0 : ℝ) 2, P = point bandProfile r crossingWidth p t l}

/-- The body is under the plane. -/
theorem underBody_nonpos {r R s : ℝ} (hr : r ∈ Ioo 0 outer) (hs : s ∈ Icc (-1 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.underBody r R s) : P 2 ≤ 0 := by
  rcases hP with ⟨q, z, rfl, -, -, hz⟩ | hP
  · have : lift q z 2 = z := by simp [lift]
    rw [this]
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (show 0 < 2 + s by linarith [hs.1])] at hz
    linarith [hs.2]
  · obtain ⟨x, Q, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 hP
    have h := point_height_nonpos isHeight_bandProfile hr hp
      (show t ∈ Icc (-width) width from ⟨by simp only [width]; linarith [hs.2, ht.1],
        by simp only [width]; linarith [hs.2, ht.2]⟩) hl
    simpa [boxSpace, lift] using h

end SkeinStructure.StateSurface.BoxSystem

end
