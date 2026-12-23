/-
The orientation of the frames of refined polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.RefinedFrames

/-!
# The orientation of refined frames

A section is a vector across a direction and its quarter turn, so the first two offsets of its
triangle make a positive triple with the direction.

## Main results

* `LowDimensionalTopology.Tower.Tube.IsSection.inner_cross_sectionOffset_pos`.
* `LowDimensionalTopology.Tower.Tube.inner_cross_refinedOffset_pos`: refined frames are positive.

This file contains auxiliary lemmas only.
-/

open Set Reidemeister
open Knot (cross)
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

/-- **The offsets of a section are positively turned about its direction.** -/
theorem IsSection.inner_cross_sectionOffset_pos {d b c : EuclideanSpace ℝ (Fin 3)}
    {n : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (h : IsSection d n b c) :
    0 < ⟪d, cross (sectionOffset b c 0) (sectionOffset b c 1)⟫ := by
  obtain ⟨l, hl⟩ := h.snd_eq
  obtain ⟨-, heb⟩ := h.norm_dir
  have hd : d ≠ 0 := fun h0 => by simpa [h0] using h.pos
  set e := ‖d‖⁻¹ • d
  have hneg : cross b e = -cross e b := by
    rw [Knot.cross_eq_crossProduct, Knot.cross_eq_crossProduct, ← cross_anticomm e.ofLp b.ofLp,
      WithLp.toLp_neg]
  have hbb : cross b (cross e b) = e := by
    rw [show cross e b = (-1 : ℝ) • cross b e by rw [hneg, neg_one_smul, neg_neg], cross_smul,
      cross_cross h.norm_eq (by rw [real_inner_comm]; exact heb), neg_one_smul, neg_neg]
  have hself : cross b b = 0 := Knot.cross_self b
  rw [show sectionOffset b c 0 = b by simp [sectionOffset, refTriangle],
    show sectionOffset b c 1 = (-1 : ℝ) • b + c by simp [sectionOffset, refTriangle],
    cross_add, cross_smul, hself, smul_zero, zero_add, hl, cross_add, cross_smul, hbb,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_cross_right, mul_zero,
    add_zero, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hd
  positivity

variable {k m r : ℕ} [NeZero m] [NeZero r] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {n : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
  {b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {t : Fin k → ℤ}

/-- **Refined frames are positive.** -/
theorem inner_cross_refinedOffset_pos
    (hout : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n a) (b a) (c a))
    (x : Fin k × ZMod (m * r)) :
    0 < ⟪poly v (fun _ => uniformPlaces r) (cyclicNext (Fin k) (m * r) x) -
        poly v (fun _ => uniformPlaces r) x,
      cross (refinedOffset v b c t r x 0) (refinedOffset v b c t r x 1)⟫ := by
  obtain ⟨j, l, hl, hx⟩ := exists_refinedIndex x
  have hnext : cyclicNext (Fin k) (m * r) (x.1, ((j * r + l : ℕ) : ZMod (m * r))) =
      (x.1, ((j * r + (l + 1) : ℕ) : ZMod (m * r))) := by simp [cyclicNext, add_assoc]
  rw [hx, hnext, refinedOffset, refinedIndex_natCast x.1 j hl,
    poly_uniform_natCast x.1 j (show l + 1 ≤ r from hl), poly_uniform_natCast x.1 j hl.le,
    add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, one_div, real_inner_smul_left]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos r)))
    (isSection_step (t := t) (r := r) hout _ l).inner_cross_sectionOffset_pos

end LowDimensionalTopology.Tower.Tube
