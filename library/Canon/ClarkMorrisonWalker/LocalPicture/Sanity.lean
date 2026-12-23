/-
Tests for the local pictures.
-/
import Canon.ClarkMorrisonWalker.LocalPicture
import Mathlib.Tactic

/-!
# Tests for the local pictures

The sphere, the discs and the tube have their Euler characteristics, seams leave it unchanged, and
the two ways of crossing a disc by two seams join different marks.
-/

namespace ClarkMorrisonWalker.LocalPictureTest

open Sum LocalPicture

/-- Sphere, disc, tube and disc pair. -/
theorem eulerChar_unseamed :
    sphere.eulerChar = 2 ∧ disc.eulerChar = 1 ∧ tube.eulerChar = 0 ∧ discPair.eulerChar = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [DisorientedSurface.eulerChar, Nat.card_eq_zero.2 (.inl inferInstance)] <;>
    simp [sphere, disc, discPair, discs, tube, finsum_eq_sum_of_fintype]

/-- A small seam leaves the Euler characteristic of a disc unchanged. -/
theorem eulerChar_seamDisc (b : Bool) : (seamDisc b).eulerChar = 1 := by
  rw [DisorientedSurface.eulerChar, Nat.card_eq_zero.2 (.inl inferInstance)]
  simp [seamDisc, finsum_eq_sum_of_fintype]

/-- Two seam arcs cross the disc in either picture. -/
theorem eulerChar_twoSeams : facingSeams.eulerChar = 1 ∧ turnedSeams.eulerChar = 1 := by
  have h : Nat.card {m : EndMark fourMarks DisorientedSmoothing.empty // m.isEntry = true} = 2 := by
    rw [Nat.card_congr (β := Bool) ⟨fun m => match m with
        | ⟨inl (inl _), h⟩ => Bool.noConfusion h
        | ⟨inl (inr t), _⟩ => t
        | ⟨inr m, _⟩ => m.elim PEmpty.elim PEmpty.elim,
      fun t => ⟨inl (inr t), rfl⟩, ?_, fun _ => rfl⟩]
    · simp
    · rintro ⟨(m | m) | (m | m), h⟩
      · cases h
      · rfl
      · exact m.elim
      · exact m.elim
  constructor <;> rw [DisorientedSurface.eulerChar, h] <;>
    simp [facingSeams, turnedSeams, twoSeams, finsum_eq_sum_of_fintype]

/-- Upright seams join the top to the bottom, turned seams the top to the top. -/
theorem seams_join :
    (facingSeams.seamOf (inl (inl true)) = facingSeams.seamOf (inl (inr false))) ∧
      facingSeams.seamOf (inl (inl true)) ≠ facingSeams.seamOf (inl (inr true)) ∧
      turnedSeams.seamOf (inl (inl true)) = turnedSeams.seamOf (inl (inr true)) ∧
      turnedSeams.seamOf (inl (inl true)) ≠ turnedSeams.seamOf (inl (inr false)) :=
  ⟨rfl, Bool.noConfusion, rfl, Bool.noConfusion⟩

/-- The fringes face each other on the upright seams and look apart on the turned ones. -/
theorem fringe_sides :
    facingSeams.regionOf (inr (inr (true, true))) = facingSeams.regionOf (inr (inr (false, true))) ∧
      facingSeams.regionOf (inr (inr (true, false))) ≠
        facingSeams.regionOf (inr (inr (false, false))) ∧
      turnedSeams.regionOf (inr (inr (true, false))) =
        turnedSeams.regionOf (inr (inr (false, false))) ∧
      turnedSeams.regionOf (inr (inr (true, true))) ≠
        turnedSeams.regionOf (inr (inr (false, true))) :=
  ⟨rfl, fun h => Bool.noConfusion (Option.some.inj h), rfl,
    fun h => Bool.noConfusion (Option.some.inj h)⟩

/-- The seam disc points into the small disc when `inward` holds. -/
theorem seamDisc_fringe :
    (seamDisc true).regionOf (inr (inr ((), true))) = true ∧
      (seamDisc false).regionOf (inr (inr ((), true))) = false ∧
      (seamDisc true).euler true = 1 := ⟨rfl, rfl, rfl⟩

end ClarkMorrisonWalker.LocalPictureTest
