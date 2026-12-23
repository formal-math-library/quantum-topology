import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Turning the outside of a small ball into a ball

In a real normed space the outside of the closed ball of radius `r` about `c`, with a point at
infinity, becomes the unit ball by `x ↦ r (x - c) / ‖x - c‖ ^ 2`. The outside of an open convex
set containing `c` becomes a star shaped set about the image `0` of infinity.
-/

open Set Metric Topology

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From the outside of the ball about `c` into the unit ball. -/
noncomputable def inwards (c : E) (r : ℝ) (x : E) : E := (r / ‖x - c‖ ^ 2) • (x - c)

/-- From the punctured unit ball to the outside of the ball about `c`. -/
noncomputable def outwards (c : E) (r : ℝ) (y : E) : E := c + (r / ‖y‖ ^ 2) • y

variable {c : E} {r : ℝ}

theorem norm_inwards (hr : 0 < r) (x : E) : ‖inwards c r x‖ = r / ‖x - c‖ := by
  rcases eq_or_ne x c with rfl | hx
  · simp [inwards]
  · have h : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    rw [inwards, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem norm_outwards_sub (hr : 0 < r) (y : E) : ‖outwards c r y - c‖ = r / ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [outwards]
  · have h : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [outwards, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem inwards_ne_zero (hr : 0 < r) {x : E} (hx : x ≠ c) : inwards c r x ≠ 0 := by
  rw [← norm_pos_iff, norm_inwards hr]
  exact div_pos hr (norm_pos_iff.2 (sub_ne_zero.2 hx))

theorem outwards_inwards (hr : 0 < r) {x : E} (hx : x ≠ c) :
    outwards c r (inwards c r x) = x := by
  have h : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [outwards, norm_inwards hr, inwards, smul_smul]
  have : r / (r / ‖x - c‖) ^ 2 * (r / ‖x - c‖ ^ 2) = 1 := by field_simp
  rw [this, one_smul, add_sub_cancel]

theorem inwards_outwards (hr : 0 < r) {y : E} (hy : y ≠ 0) :
    inwards c r (outwards c r y) = y := by
  have h : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [inwards, norm_outwards_sub hr, outwards, add_sub_cancel_left, smul_smul]
  have : r / (r / ‖y‖) ^ 2 * (r / ‖y‖ ^ 2) = 1 := by field_simp
  rw [this, one_smul]

theorem continuousOn_inwards : ContinuousOn (inwards c r) {c}ᶜ := by
  refine ContinuousOn.smul (continuousOn_const.div
    ((continuousOn_id.sub continuousOn_const).norm.pow 2) fun x hx => ?_)
    (continuousOn_id.sub continuousOn_const)
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))

theorem continuousOn_outwards : ContinuousOn (outwards c r) {0}ᶜ := by
  refine continuousOn_const.add ((continuousOn_const.div (continuousOn_id.norm.pow 2)
    fun x hx => ?_).smul continuousOn_id)
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)

/-- A point outside the ball goes into the closed unit ball. -/
theorem inwards_mem_closedBall (hr : 0 < r) {x : E} (hx : r ≤ ‖x - c‖) :
    inwards c r x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_inwards hr, div_le_one (hr.trans_le hx)]
  exact hx

/-- A point of the punctured closed unit ball goes outside the ball. -/
theorem le_norm_outwards_sub (hr : 0 < r) {y : E} (hy : y ∈ closedBall (0 : E) 1) (hy0 : y ≠ 0) :
    r ≤ ‖outwards c r y - c‖ := by
  rw [norm_outwards_sub hr, le_div_iff₀ (norm_pos_iff.2 hy0)]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hy)

theorem norm_outwards_sub_eq_iff (hr : 0 < r) {y : E} (hy0 : y ≠ 0) :
    ‖outwards c r y - c‖ = r ↔ ‖y‖ = 1 := by
  rw [norm_outwards_sub hr, div_eq_iff (norm_ne_zero_iff.2 hy0)]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h, mul_one]

/-- What the unit ball shows of the outside of a set, the centre standing for infinity. -/
def outsideImage (c : E) (r : ℝ) (A : Set E) : Set (closedBall (0 : E) 1) :=
  {y | (y : E) = 0 ∨ outwards c r y ∈ A}

/-- A closed set with compact complement shows a closed set. -/
theorem isClosed_outsideImage {A : Set E} (hA : IsClosed A) :
    IsClosed (outsideImage c r A) := by
  rw [← isOpen_compl_iff]
  have heq : (outsideImage c r A)ᶜ =
      Subtype.val ⁻¹' ({(0 : E)}ᶜ ∩ outwards c r ⁻¹' Aᶜ) := by
    ext y
    simp only [outsideImage, mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_inter_iff,
      mem_singleton_iff, not_or]
  rw [heq]
  exact (continuousOn_outwards.isOpen_inter_preimage isOpen_compl_singleton
    hA.isOpen_compl).preimage continuous_subtype_val

/-- The outside of a convex set containing the centre shows a star shaped set. -/
theorem starConvex_outsideImage {A : Set E} (hA : Convex ℝ Aᶜ) (hc : c ∉ A) :
    StarConvex ℝ (0 : E) (Subtype.val '' outsideImage c r A) := by
  rw [starConvex_zero_iff]
  rintro _ ⟨y, hy, rfl⟩ t ht0 ht1
  refine ⟨⟨t • (y : E), ?_⟩, ?_, rfl⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_one₀ ht1 (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2)
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl (zero_smul ℝ (y : E))
  rcases hy with hy | hy
  · exact Or.inl (by simp [hy])
  refine Or.inr (by_contra fun hn => ?_)
  rcases eq_or_ne (y : E) 0 with hy0 | hy0
  · exact hc (by simpa [outwards, hy0] using hy)
  have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have hconv := hA (show outwards c r (t • (y : E)) ∈ Aᶜ from hn) (show c ∈ Aᶜ from hc) ht0
    (show 0 ≤ 1 - t by linarith) (by ring)
  refine hconv ?_
  convert hy using 1
  have hyn : ‖(y : E)‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  have hs : t * (r / ‖t • (y : E)‖ ^ 2 * t) = r / ‖(y : E)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    field_simp
  calc t • outwards c r (t • (y : E)) + (1 - t) • c
      = t • c + (t * (r / ‖t • (y : E)‖ ^ 2 * t)) • (y : E) + (1 - t) • c := by
        rw [outwards, smul_add, smul_smul, smul_smul]
        ring_nf
    _ = outwards c r y := by
        rw [outwards, hs, sub_smul, one_smul]
        abel

/-- Off the centre and the boundary sphere the passage to the outside is an open partial
homeomorphism of the closed unit ball. -/
noncomputable def outwardsPartial (hr : 0 < r) :
    OpenPartialHomeomorph (closedBall (0 : E) 1) E where
  toFun y := outwards c r y
  invFun x := ⟨inwards c r (if r ≤ ‖x - c‖ then x else c), by
    split_ifs with h
    · exact inwards_mem_closedBall hr h
    · simp [inwards]⟩
  source := Subtype.val ⁻¹' (ball (0 : E) 1 \ {0})
  target := {x | r < ‖x - c‖}
  map_source' y hy := by
    obtain ⟨hy1, hy0⟩ := hy
    show r < ‖outwards c r y - c‖
    rw [norm_outwards_sub hr, lt_div_iff₀ (norm_pos_iff.2 hy0)]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hy1)
  map_target' x hx := by
    have hx' : r ≤ ‖x - c‖ := (show r < ‖x - c‖ from hx).le
    have hxc : x ≠ c := fun h => by simp [h] at hx'; linarith
    simp only [if_pos hx', mem_preimage]
    refine ⟨mem_ball_zero_iff.2 ?_, inwards_ne_zero hr hxc⟩
    rw [norm_inwards hr, div_lt_one (hr.trans_le hx')]
    exact hx
  left_inv' y hy := by
    have h := le_norm_outwards_sub hr (c := c) y.2 hy.2
    simp only [if_pos h, inwards_outwards hr hy.2]
  right_inv' x hx := by
    have hx' : r ≤ ‖x - c‖ := (show r < ‖x - c‖ from hx).le
    have hxc : x ≠ c := fun h => by simp [h] at hx'; linarith
    simp only [if_pos hx', outwards_inwards hr hxc]
  open_source := (isOpen_ball.sdiff isClosed_singleton).preimage continuous_subtype_val
  open_target := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  continuousOn_toFun := continuousOn_outwards.comp continuous_subtype_val.continuousOn
    fun _ h => h.2
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((continuousOn_inwards (c := c) (r := r)).mono fun x hx => ?_).congr fun x hx => ?_
    · simp only [mem_compl_iff, mem_singleton_iff]
      rintro rfl
      simp only [mem_ofPred_eq, sub_self, norm_zero] at hx
      linarith
    · show inwards c r _ = inwards c r x
      rw [if_pos (show r < ‖x - c‖ from hx).le]

end DiscEmbedding
