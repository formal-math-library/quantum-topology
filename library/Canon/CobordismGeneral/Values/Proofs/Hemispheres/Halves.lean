import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Tilt
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers

/-!
# The two halves of the last times and their overlap

The last times off one of the two rays of the axis of heights form two open sets which cover the
nonzero vectors and meet in the vectors off the axis.  The tilt at a height sends all framed
bordisms into one half and the bordisms without critical points of their last time into the
overlap, compatibly with the inclusion.

## Main definitions

* `CobordismGeneral.Values.halfTimes n ε`, `offAxis n`: the sets.
* `CobordismGeneral.Values.halfSub n ε`, `overlapSub n`: the bordisms with sliced values in them.
* `CobordismGeneral.Values.regularFrames n`: the framed bordisms without critical points of the
  last time.
* `CobordismGeneral.Values.halfTilt`, `overlapTilt`: the tilt into them.

## Main results

* `CobordismGeneral.Values.halfTimes_inter`, `halfTimes_union`: the two sets and the overlap.
* `CobordismGeneral.Values.overlapTilt_ι`: the square of the two tilts.
-/

open CategoryTheory Opposite Set HigherCat Canon.Bordism
open CobordismLow.Opens (fieldBord valueSub value)
open CobordismLow.Slices (regularSub)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

/-- The last times off the ray of the axis opposite to a height. -/
def halfTimes (n : ℕ) (ε : ℝ) : Set (LastTimes (n + 1)) :=
  {b | 0 < ε * b.1 (Fin.last (n + 1)) ∨ ∃ j : Fin (n + 1), b.1 j.castSucc ≠ 0}

/-- The last times off the axis of heights. -/
def offAxis (n : ℕ) : Set (LastTimes (n + 1)) :=
  {b | ∃ j : Fin (n + 1), b.1 j.castSucc ≠ 0}

variable {n : ℕ} {ε : ℝ}

/-- Off the axis is in each half. -/
theorem offAxis_subset_halfTimes : offAxis n ⊆ halfTimes n ε :=
  fun _ ↦ Or.inr

/-- Off the axis is open. -/
theorem isOpen_offAxis : IsOpen (offAxis n) := by
  rw [show offAxis n = ⋃ j : Fin (n + 1), {b | b.1 j.castSucc ≠ 0} by ext; simp [offAxis]]
  exact isOpen_iUnion fun j ↦
    isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

/-- A half is open. -/
theorem isOpen_halfTimes : IsOpen (halfTimes n ε) :=
  (isOpen_lt continuous_const (continuous_const.mul
    ((continuous_apply _).comp continuous_subtype_val))).union
    isOpen_offAxis

/-- **The two halves meet in the vectors off the axis.** -/
theorem halfTimes_inter : halfTimes n (-1) ∩ halfTimes n 1 = offAxis n := by
  refine Subset.antisymm ?_ fun b hb ↦ ⟨offAxis_subset_halfTimes hb, offAxis_subset_halfTimes hb⟩
  rintro b ⟨h₁ | h₁, h₂ | h₂⟩
  · linarith
  all_goals assumption

/-- **The two halves cover the nonzero vectors.** -/
theorem halfTimes_union : halfTimes n (-1) ∪ halfTimes n 1 = univ := by
  refine eq_univ_of_forall fun b ↦ ?_
  by_cases hb : b ∈ offAxis n
  · exact Or.inl (offAxis_subset_halfTimes hb)
  · have hl : b.1 (Fin.last (n + 1)) ≠ 0 := fun hl ↦ b.2 (funext fun j ↦ by
      induction j using Fin.lastCases with
      | last => exact hl
      | cast a => exact not_not.1 fun ha ↦ hb ⟨a, ha⟩)
    rcases hl.lt_or_gt with hl | hl
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))

/-- The bordisms with sliced values in one half. -/
abbrev halfSub (n : ℕ) (ε : ℝ) : CobordismLow.Local.Sub (fieldBord (slicedType (n + 1))) :=
  valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ halfTimes n ε

/-- The bordisms with sliced values off the axis. -/
abbrev overlapSub (n : ℕ) : CobordismLow.Local.Sub (fieldBord (slicedType (n + 1))) :=
  valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ offAxis n

/-- The framed bordisms without critical points of their last time. -/
abbrev regularFrames (n : ℕ) :
    CobordismLow.Local.Sub (fieldBord (frameType (n + 1) (n + 1))) :=
  regularSub (fieldStructure (frameType (n + 1) (n + 1)))

/-- The overlap lies in each half. -/
theorem overlapSub_le : overlapSub n ≤ halfSub n ε :=
  fun _ _ _ hσ p ↦ offAxis_subset_halfTimes (hσ p)

variable (h : ε ≠ 0)

/-- **The tilt into a half.** -/
def halfTilt : fieldBord (frameType (n + 1) (n + 1)) ⟶ (halfSub n ε).toDiagram :=
  CobordismLow.Local.Sub.lift (tilt n ε h) (halfSub n ε) fun {_ _} σ p ↦
    Or.inl ((mul_self_pos.2 h).trans_eq (congrArg (ε * ·) (tiltValue_last ε h
      (value (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _) p)).symm))

/-- **The tilt into the overlap.** -/
def overlapTilt : (regularFrames n).toDiagram ⟶ (overlapSub n).toDiagram :=
  CobordismLow.Local.Sub.restrictMap (tilt n ε h) (regularFrames n) (overlapSub n)
    fun {_ _} _ hσ p ↦ exists_tiltValue_ne_zero ε h hσ p

/-- The tilts commute with the inclusions. -/
theorem overlapTilt_ι :
    overlapTilt h ≫ CobordismLow.Local.Sub.homOfLE (overlapSub_le (n := n) (ε := ε)) =
      (regularFrames n).ι ≫ halfTilt h :=
  rfl

end CobordismGeneral.Values
