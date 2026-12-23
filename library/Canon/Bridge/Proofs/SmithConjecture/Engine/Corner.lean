/-
What corners cost when their arms change.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Crossing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Corners

The distance in a face is a multiple of the distance of coordinate vectors.  So the cost of a
corner grows with its arms and is proportional to them, a corner between opposite arms costs
nothing, and a crossing of parallel chords saves nothing.

## Main results

* `SmithConjecture.Engine.mul_cornerCost_le`: shorter arms cost proportionally.
* `SmithConjecture.Engine.dist_faceVec`: the distance in a face as that of a metric space.
-/

noncomputable section

namespace SmithConjecture.Engine

/-- A corner with shorter arms costs at least in proportion. -/
theorem mul_norm_corner_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A B : E)
    {α β d : ℝ} (hd : 0 ≤ d) (hα : d ≤ α) (hβ : d ≤ β) :
    d * (‖A‖ + ‖B‖ - ‖A - B‖) ≤ α * ‖A‖ + β * ‖B‖ - ‖α • A - β • B‖ := by
  have e : α • A - β • B = d • (A - B) + ((α - d) • A - (β - d) • B) := by module
  have h := (norm_add_le (d • (A - B)) ((α - d) • A - (β - d) • B)).trans
    (add_le_add_right (norm_sub_le ((α - d) • A) ((β - d) • B)) _)
  rw [← e, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hd,
    Real.norm_of_nonneg (sub_nonneg.2 hα), Real.norm_of_nonneg (sub_nonneg.2 hβ)] at h
  nlinarith

variable {V : Type*} {F : Finset V} {X X' Z Z' p q a b : V → ℝ}

/-- The coordinates on a face as a vector. -/
def faceVec (F : Finset V) (p : V → ℝ) : EuclideanSpace ℝ F :=
  WithLp.toLp 2 fun v => p v

/-- The distance in a face as a norm. -/
theorem chordLength_eq_norm (F : Finset V) (p q : V → ℝ) :
    chordLength F p q = ‖faceVec F p - faceVec F q‖ / √2 := by
  rw [chordLength, EuclideanSpace.norm_eq, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Finset.sum_coe_sort F]
  simp [faceVec, Real.norm_eq_abs, sq_abs]

/-- The scaled coordinate vectors are at the distance of the points. -/
theorem dist_faceVec (F : Finset V) (p q : V → ℝ) :
    dist ((√2)⁻¹ • faceVec F p) ((√2)⁻¹ • faceVec F q) = chordLength F p q := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, chordLength_eq_norm,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)), inv_mul_eq_div]

/-- Vectors of a share of the way to a point. -/
theorem faceVec_sub_of_share {α : ℝ} (h : ∀ v ∈ F, a v = p v + α * (X v - p v)) :
    faceVec F a - faceVec F p = α • (faceVec F X - faceVec F p) := by
  ext ⟨v, hv⟩
  simp [faceVec, h v hv]

/-- A multiple of a segment has the multiple of its length. -/
theorem chordLength_of_eq_mul {c : ℝ} (h : ∀ v ∈ F, a v - b v = c * (p v - q v)) :
    chordLength F a b = |c| * chordLength F p q := by
  rw [chordLength, chordLength, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c),
    ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (fun r => √(r / 2)) (Finset.sum_congr rfl fun v hv => by rw [h v hv]; ring)

/-- **A corner with shorter arms costs at least in proportion.** -/
theorem mul_cornerCost_le {α β d : ℝ} (hd : 0 ≤ d) (hα : d ≤ α) (hβ : d ≤ β)
    (ha : ∀ v ∈ F, a v = p v + α * (X v - p v)) (hb : ∀ v ∈ F, b v = p v + β * (Z v - p v)) :
    d * cornerCost F X p Z ≤ cornerCost F a p b := by
  have h := mul_norm_corner_le (faceVec F X - faceVec F p) (faceVec F Z - faceVec F p) hd hα hβ
  rw [sub_sub_sub_cancel_right, ← faceVec_sub_of_share ha, ← faceVec_sub_of_share hb,
    sub_sub_sub_cancel_right] at h
  have e₁ : chordLength F a p = α * (‖faceVec F X - faceVec F p‖ / √2) := by
    rw [chordLength_eq_norm, faceVec_sub_of_share ha, norm_smul,
      Real.norm_of_nonneg (hd.trans hα), mul_div_assoc]
  have e₂ : chordLength F p b = β * (‖faceVec F Z - faceVec F p‖ / √2) := by
    rw [chordLength_comm, chordLength_eq_norm, faceVec_sub_of_share hb, norm_smul,
      Real.norm_of_nonneg (hd.trans hβ), mul_div_assoc]
  have h' := div_le_div_of_nonneg_right h (Real.sqrt_nonneg 2)
  rw [cornerCost, cornerCost, e₁, e₂, chordLength_comm F p Z]
  simp only [chordLength_eq_norm]
  linarith [h', mul_div_assoc d (‖faceVec F X - faceVec F p‖ + ‖faceVec F Z - faceVec F p‖ -
    ‖faceVec F X - faceVec F Z‖) √2,
    show (α * ‖faceVec F X - faceVec F p‖ + β * ‖faceVec F Z - faceVec F p‖ -
      ‖faceVec F a - faceVec F b‖) / √2 = α * (‖faceVec F X - faceVec F p‖ / √2) +
        β * (‖faceVec F Z - faceVec F p‖ / √2) - ‖faceVec F a - faceVec F b‖ / √2 by ring,
    show d * ((‖faceVec F X - faceVec F p‖ + ‖faceVec F Z - faceVec F p‖ -
      ‖faceVec F X - faceVec F Z‖) / √2) = d * (‖faceVec F X - faceVec F p‖ / √2 +
        ‖faceVec F Z - faceVec F p‖ / √2 - ‖faceVec F X - faceVec F Z‖ / √2) by ring]

/-- A corner can be passed in either direction. -/
theorem cornerCost_comm (F : Finset V) (A p B : V → ℝ) :
    cornerCost F A p B = cornerCost F B p A := by
  rw [cornerCost, cornerCost, chordLength_comm F A B, chordLength_comm F A p,
    chordLength_comm F p B, add_comm (chordLength F p A)]

/-- A corner between opposite arms costs nothing. -/
theorem cornerCost_eq_zero_of_opposite {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ v ∈ F, Z v - p v = -(k * (X v - p v))) : cornerCost F X p Z = 0 := by
  have e : faceVec F Z - faceVec F p = (-k) • (faceVec F X - faceVec F p) :=
    faceVec_sub_of_share fun v hv => by linarith [h v hv]
  have e' : faceVec F X - faceVec F Z = (1 + k) • (faceVec F X - faceVec F p) := by
    rw [← sub_sub_sub_cancel_right (faceVec F X) (faceVec F Z) (faceVec F p), e]
    module
  rw [cornerCost, chordLength_comm F p Z, chordLength_eq_norm, chordLength_eq_norm,
    chordLength_eq_norm, e, e', norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hk,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + k)]
  ring

/-- At a crossing of parallel chords nothing is saved. -/
theorem saving_nonpos_of_parallel (h : IsCrossing F X X' Z Z' p) {c : ℝ}
    (hc : ∀ v ∈ F, Z' v - Z v = c * (X' v - X v)) : saving F X X' Z Z' p ≤ 0 := by
  obtain ⟨⟨α, α₀, α₁, eX⟩, β, β₀, β₁, eZ⟩ := h
  rcases le_or_gt 0 c with h0 | h0
  · refine ((min_le_left _ _).trans (min_le_right _ _)).trans_eq
      (cornerCost_eq_zero_of_opposite (k := (1 - β) * c / α)
        (div_nonneg (mul_nonneg (sub_nonneg.2 β₁.le) h0) α₀.le) fun v hv => ?_)
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff α₀.ne']
    linear_combination α * (1 - β) * hc v hv - α * eZ v hv - (1 - β) * c * eX v hv
  · refine ((min_le_left _ _).trans (min_le_left _ _)).trans_eq
      (cornerCost_eq_zero_of_opposite (k := -(β * c) / α)
        (div_nonneg (by nlinarith) α₀.le) fun v hv => ?_)
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff α₀.ne']
    linear_combination (-α * β) * hc v hv - α * eZ v hv + β * c * eX v hv

/-- The saving does not depend on the order of the chords. -/
theorem saving_swap : saving F Z Z' X X' p = saving F X X' Z Z' p := by
  unfold saving
  rw [cornerCost_comm F Z p X, cornerCost_comm F Z p X', cornerCost_comm F Z' p X,
    cornerCost_comm F Z' p X', min_min_min_comm]

/-- The distance of two points of a simplex is at most one. -/
theorem chordLength_le_one (hp : ∀ v ∈ F, 0 ≤ p v) (hq : ∀ v ∈ F, 0 ≤ q v)
    (hp₁ : ∑ v ∈ F, p v = 1) (hq₁ : ∑ v ∈ F, q v = 1) : chordLength F p q ≤ 1 := by
  refine Real.sqrt_le_one.2 ((div_le_one two_pos).2 ?_)
  calc ∑ v ∈ F, (p v - q v) ^ 2 ≤ ∑ v ∈ F, (p v + q v) := Finset.sum_le_sum fun v hv => by
        have := Finset.single_le_sum hp hv
        have := Finset.single_le_sum hq hv
        nlinarith [hp v hv, hq v hv]
    _ = 2 := by rw [Finset.sum_add_distrib, hp₁, hq₁]; norm_num

end SmithConjecture.Engine

end
