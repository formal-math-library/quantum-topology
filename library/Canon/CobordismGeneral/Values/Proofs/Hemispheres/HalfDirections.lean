import Canon.CobordismGeneral.Slices.Proofs.DirectionsSphere
import Canon.CobordismGeneral.Slices.Proofs.SphereBundle
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves

/-!
# The directions in a half

The halves and the overlap of the last times are cones, so they are given by their directions.
The directions in a half are all but one, the pole opposite to its height: they form a
contractible space over which the stable frames have a continuous section.

## Main definitions

* `CobordismGeneral.Values.halfDirections n ε`: the directions in a half.

## Main results

* `CobordismGeneral.Values.toDirections_mem_halfTimes_iff`,
  `toDirections_mem_offAxis_iff`: the halves and the overlap are cones.
* `CobordismGeneral.Values.contractibleSpace_halfDirections`,
  `exists_section_halfDirections`: contractible, with a section.
-/

open Matrix Set
open CobordismGeneral.Slices (Directions LastTimes StableFrames)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {ε : ℝ}

/-- The directions of last times in a half. -/
def halfDirections (n : ℕ) (ε : ℝ) : Set (Directions (n + 1)) :=
  {b | b.toLastTimes ∈ halfTimes n ε}

/-- Being off the axis is read on the direction. -/
theorem toDirections_mem_offAxis_iff (v : LastTimes (n + 1)) :
    (LastTimes.toDirections v).toLastTimes ∈ offAxis n ↔ v ∈ offAxis n := by
  have hr := (Real.sqrt_pos.2 (Slices.dotProduct_self_pos_of_ne_zero v.2)).ne'
  refine exists_congr fun j ↦ ?_
  change (Real.sqrt (v.1 ⬝ᵥ v.1))⁻¹ * v.1 j.castSucc ≠ 0 ↔ v.1 j.castSucc ≠ 0
  simp [hr]

/-- Being in a half is read on the direction. -/
theorem toDirections_mem_halfTimes_iff (v : LastTimes (n + 1)) :
    LastTimes.toDirections v ∈ halfDirections n ε ↔ v ∈ halfTimes n ε := by
  have hr := inv_pos.2 (Real.sqrt_pos.2 (Slices.dotProduct_self_pos_of_ne_zero v.2))
  refine or_congr ?_ (toDirections_mem_offAxis_iff v)
  change 0 < ε * ((Real.sqrt (v.1 ⬝ᵥ v.1))⁻¹ * v.1 (Fin.last (n + 1))) ↔
    0 < ε * v.1 (Fin.last (n + 1))
  rw [← mul_assoc, mul_comm ε, mul_assoc]
  exact mul_pos_iff_of_pos_left hr

/-- **The directions in a half are all but one.** -/
theorem exists_halfDirections_eq (h : ε ≠ 0) :
    ∃ b₀ : Directions (n + 1), halfDirections n ε = {b | b ≠ b₀} := by
  let e : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) (-ε)
  let p : LastTimes (n + 1) :=
    ⟨e, fun he ↦ h (neg_eq_zero.1 ((Pi.single_eq_same _ _).symm.trans (congrFun he _)))⟩
  refine ⟨LastTimes.toDirections p, Set.ext fun b ↦ ⟨?_, fun hb ↦ ?_⟩⟩
  · rintro hb rfl
    rcases (toDirections_mem_halfTimes_iff p).1 hb with hp | ⟨j, hj⟩
    · exact (mul_self_nonneg ε).not_gt (by simpa [p, e] using hp)
    · exact hj (Pi.single_eq_of_ne (Fin.castSucc_ne_last j) _)
  · by_contra hn
    obtain ⟨hpos, hoff⟩ := not_or.1 (show ¬(0 < ε * b.1 (Fin.last (n + 1)) ∨
      ∃ j : Fin (n + 1), b.1 j.castSucc ≠ 0) from hn)
    push Not at hpos hoff
    refine hb (Subtype.ext ?_)
    have hb1 : b.1 (Fin.last (n + 1)) * b.1 (Fin.last (n + 1)) = 1 := by
      simpa [dotProduct, Fin.sum_univ_castSucc, hoff] using b.2
    funext i
    change b.1 i = (Real.sqrt (e ⬝ᵥ e))⁻¹ * e i
    induction i using Fin.lastCases with
    | cast j => simp [e, hoff j, Fin.castSucc_ne_last]
    | last =>
      rw [show e ⬝ᵥ e = -ε * -ε by simp [e], Real.sqrt_mul_self_eq_abs,
        show e (Fin.last (n + 1)) = -ε from Pi.single_eq_same _ _]
      rcases mul_self_eq_one_iff.1 hb1 with h1 | h1 <;> rw [h1] at hpos ⊢
      · have : ε < 0 := lt_of_le_of_ne (by linarith) h
        rw [abs_of_pos (neg_pos.2 this), inv_mul_cancel₀ (neg_ne_zero.2 h)]
      · have : 0 < ε := lt_of_le_of_ne (by linarith) (Ne.symm h)
        rw [abs_of_neg (neg_neg_iff_pos.2 this), neg_neg, mul_neg, inv_mul_cancel₀ h]

/-- **The directions in a half form a contractible space.** -/
theorem contractibleSpace_halfDirections (h : ε ≠ 0) :
    ContractibleSpace (halfDirections n ε) := by
  obtain ⟨b₀, hb₀⟩ := exists_halfDirections_eq (n := n) h
  rw [hb₀]
  exact Slices.contractibleSpace_directions_ne b₀

/-- **Stable frames have a continuous section over the directions in a half.** -/
theorem exists_section_halfDirections (h : ε ≠ 0) :
    ∃ s : halfDirections n ε → StableFrames (n + 1),
      Continuous s ∧ ∀ b, StableFrames.direction (s b) = b.1 := by
  obtain ⟨b₀, hb₀⟩ := exists_halfDirections_eq (n := n) h
  rw [hb₀]
  exact Slices.exists_section_ne b₀

end CobordismGeneral.Values
