import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The open ball is the open cylinder on the ball one dimension lower

A height `s` between `-1` and `1` and a vector of length less than one give a vector of length less
than one in one dimension more, with last coordinate `s` and the vector scaled by `√(1 - s²)`
before it. On the open ball this has a continuous inverse.

## Main results

* `CobordismProgram.exists_ballCylinder_homeomorph`: the homeomorphism, with its formula.
-/

open Metric Set

namespace CobordismProgram

/-- The square length of a vector scaled below a height. -/
theorem norm_snoc_scaled_sq {n : ℕ} {s : ℝ} (hs : s ^ 2 ≤ 1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ √(1 - s ^ 2) * v i) s) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = (1 - s ^ 2) * ‖v‖ ^ 2 + s ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, mul_pow,
    Real.sq_sqrt (sub_nonneg.2 hs), Finset.mul_sum]

/-- The first coordinates and the last one share the square length. -/
theorem norm_sq_init_add_last {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(WithLp.toLp 2 (fun i ↦ w i.castSucc) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
      w (Fin.last n) ^ 2 = ‖w‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

/-- **Suspending the open ball.** The map `(t, v) ↦ (√(1 - s²) v, s)`, with `s = 2t - 1`, is a
homeomorphism of the open cylinder on the open ball onto the open ball one dimension higher. -/
theorem exists_ballCylinder_homeomorph (n : ℕ) :
    ∃ e : Ioo (0 : ℝ) 1 × ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
        ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ p, (e p : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i ↦ √(1 - (2 * (p.1 : ℝ) - 1) ^ 2) * (p.2 : EuclideanSpace ℝ (Fin n)) i)
        (2 * (p.1 : ℝ) - 1)) := by
  have hdir : ∀ p : Ioo (0 : ℝ) 1 × ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i ↦ √(1 - (2 * (p.1 : ℝ) - 1) ^ 2) * (p.2 : EuclideanSpace ℝ (Fin n)) i)
        (2 * (p.1 : ℝ) - 1)) : EuclideanSpace ℝ (Fin (n + 1))) ∈ ball 0 1 := fun p ↦ by
    obtain ⟨⟨t, ht₀, ht₁⟩, v, hv⟩ := p
    rw [mem_ball_zero_iff] at hv ⊢
    have hs : (2 * t - 1) ^ 2 < 1 := by nlinarith
    have h := norm_snoc_scaled_sq hs.le v
    have hv' : ‖v‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by nlinarith)
  have hlast : ∀ w : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (w.1 (Fin.last n)) ^ 2 + ‖(WithLp.toLp 2 (fun i ↦ w.1 i.castSucc) :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 < 1 := fun w ↦ by
    exact ((add_comm _ _).trans (norm_sq_init_add_last w.1)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 w.2) two_ne_zero)
  have hinv : ∀ w : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (w.1 (Fin.last n) + 1) / 2 ∈ Ioo (0 : ℝ) 1 ∧
        (WithLp.toLp 2 (fun i ↦ w.1 i.castSucc / √(1 - w.1 (Fin.last n) ^ 2)) :
          EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := fun w ↦ by
    have h := hlast w
    have hs : w.1 (Fin.last n) ^ 2 < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h
    refine ⟨⟨by nlinarith, by nlinarith⟩,
      mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg _)).1 ?_)⟩
    simp only [EuclideanSpace.real_norm_sq_eq, div_pow, Real.sq_sqrt (sub_pos.2 hs).le,
      ← Finset.sum_div] at h ⊢
    rw [div_lt_one (sub_pos.2 hs)]
    linarith
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, √(1 - (2 * t - 1) ^ 2) ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])).ne'
  refine ⟨
    { toFun := fun p ↦ ⟨_, hdir p⟩
      invFun := fun w ↦ (⟨_, (hinv w).1⟩, ⟨_, (hinv w).2⟩)
      left_inv := fun p ↦ ?_
      right_inv := fun w ↦ ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ ↦ rfl⟩
  · obtain ⟨⟨t, ht⟩, v, hv⟩ := p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    · simp
    · simp [mul_div_cancel_left₀ _ (hpos t ht)]
  · refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    have hs : w.1 (Fin.last n) ^ 2 < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (hlast w)
    induction i using Fin.lastCases with
    | last => simp; ring
    | cast i =>
      simp [show 2 * ((w.1 (Fin.last n) + 1) / 2) - 1 = w.1 (Fin.last n) by ring,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 (sub_pos.2 hs)).ne']
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      fun_prop
    | cast i =>
      simp only [Fin.snoc_castSucc]
      fun_prop
  · refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _)
    refine Continuous.div (by fun_prop) (by fun_prop) fun w ↦ (Real.sqrt_pos.2 (sub_pos.2 ?_)).ne'
    exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (hlast w)

end CobordismProgram
