/-
The Borromean rings as the closure of a braid on three strands.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Knot.BorromeanGraph

/-!
# The Borromean rings are the closure of `(σ₀⁻¹ σ₁)³`

The three graphs `Knot.borromeanGraph` over the angle cross twelve times in a full turn and read
`(σ₀⁻¹ σ₁ σ₀ σ₁⁻¹)³`, a conjugate of `(σ₀⁻¹ σ₁)³`: the radii of two strands differ by a cosine of
twice the angle, and at a crossing the heights have opposite signs.

## Main results

* `Braid.ClosedBraid.readsOn_borromeanGraph`: the word that the graphs read.
* `Braid.ClosedBraid.isClosure_borromeanGraph`: the graphs are a closure of `(σ₀⁻¹ σ₁)³`.
-/

open scoped Manifold ContDiff
open Real

namespace Braid

namespace ClosedBraid

open Knot (graphRadius graphHeight)

/-- The cosine is positive near an even multiple of `π`. -/
theorem cos_pos_of_int (k : ℤ) {x : ℝ} (h1 : (k : ℝ) * (2 * π) - π / 2 < x)
    (h2 : x < (k : ℝ) * (2 * π) + π / 2) : 0 < cos x := by
  rw [← cos_sub_int_mul_two_pi x k]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The cosine is negative near an odd multiple of `π`. -/
theorem cos_neg_of_int (k : ℤ) {x : ℝ} (h1 : (k : ℝ) * (2 * π) + π / 2 < x)
    (h2 : x < (k : ℝ) * (2 * π) + 3 * π / 2) : cos x < 0 := by
  rw [← cos_sub_int_mul_two_pi x k]
  exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

theorem sin_cos_four_pi_div_three :
    sin (4 * π / 3) = -(√3 / 2) ∧ cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, cos_add_pi, sin_pi_div_three,
    cos_pi_div_three]
  exact ⟨rfl, rfl⟩

theorem sin_cos_two_pi_div_three :
    sin (2 * π / 3) = √3 / 2 ∧ cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_three,
    cos_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- The differences of the radii. -/
theorem graphRadius_sub (θ : ℝ) :
    graphRadius 0 θ - graphRadius 1 θ = 4 * cos (2 * θ - 2 * π / 3) ∧
      graphRadius 1 θ - graphRadius 2 θ = 4 * cos (2 * θ) ∧
      graphRadius 0 θ - graphRadius 2 θ = -4 * cos (2 * θ - 4 * π / 3) := by
  obtain ⟨s2, c2⟩ := sin_cos_two_pi_div_three
  obtain ⟨s4, c4⟩ := sin_cos_four_pi_div_three
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e0 : graphRadius 0 θ = 4 + 4 * √3 / 3 * sin (2 * θ) := by simp [graphRadius]
  have e1 : graphRadius 1 θ = 4 + 4 * √3 / 3 * sin (2 * θ - 4 * π / 3) := by
    simp [graphRadius]; ring_nf
  have e2 : graphRadius 2 θ = 4 + 4 * √3 / 3 * sin (2 * θ - 2 * π / 3) := by
    rw [← sin_sub_two_pi (2 * θ - 2 * π / 3), graphRadius, Fin.val_two]
    push_cast
    ring_nf
  rw [e0, e1, e2]
  simp only [sin_sub, cos_sub, s2, c2, s4, c4]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(2 / 3) * cos (2 * θ)) * h3
  · linear_combination (4 / 3 * cos (2 * θ)) * h3
  · linear_combination (2 / 3 * cos (2 * θ)) * h3

theorem graphRadius_1_lt_0 {θ : ℝ} (h : 0 < cos (2 * θ - 2 * π / 3)) :
    graphRadius 1 θ < graphRadius 0 θ := by linarith [(graphRadius_sub θ).1]

theorem graphRadius_0_lt_1 {θ : ℝ} (h : cos (2 * θ - 2 * π / 3) < 0) :
    graphRadius 0 θ < graphRadius 1 θ := by linarith [(graphRadius_sub θ).1]

theorem graphRadius_2_lt_1 {θ : ℝ} (h : 0 < cos (2 * θ)) :
    graphRadius 2 θ < graphRadius 1 θ := by linarith [(graphRadius_sub θ).2.1]

theorem graphRadius_1_lt_2 {θ : ℝ} (h : cos (2 * θ) < 0) :
    graphRadius 1 θ < graphRadius 2 θ := by linarith [(graphRadius_sub θ).2.1]

theorem graphRadius_2_lt_0 {θ : ℝ} (h : cos (2 * θ - 4 * π / 3) < 0) :
    graphRadius 2 θ < graphRadius 0 θ := by linarith [(graphRadius_sub θ).2.2]

theorem graphRadius_0_lt_2 {θ : ℝ} (h : 0 < cos (2 * θ - 4 * π / 3)) :
    graphRadius 0 θ < graphRadius 2 θ := by linarith [(graphRadius_sub θ).2.2]

/-- The radii are positive. -/
theorem graphRadius_pos (a : Fin 3) (θ : ℝ) : 0 < graphRadius a θ := by
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h := mul_le_mul_of_nonneg_left (neg_one_le_sin (2 * (θ - 2 * π * ((a : ℕ) : ℝ) / 3)))
    (show 0 ≤ 4 * √3 / 3 by positivity)
  rw [graphRadius]
  linarith

/-- A strand on the near side of the axis is below one on the far side. -/
theorem graphHeight_lt (a b : Fin 3) {θ : ℝ}
    (ha : 0 < cos (θ - 2 * π * ((a : ℕ) : ℝ) / 3))
    (hb : cos (θ - 2 * π * ((b : ℕ) : ℝ) / 3) < 0) : graphHeight a θ < graphHeight b θ := by
  rw [graphHeight, graphHeight, neg_lt_neg_iff]
  exact (mul_neg_of_pos_of_neg (graphRadius_pos b θ) hb).trans (mul_pos (graphRadius_pos a θ) ha)

/-- Over a full turn the graphs read `(σ₀⁻¹ σ₁ σ₀ σ₁⁻¹)³`. -/
theorem readsOn_borromeanGraph :
    ReadsOn graphRadius graphHeight
      ([(0, false), (1, true), (0, true), (1, false), (0, false), (1, true),
        (0, true), (1, false), (0, false), (1, true), (0, true), (1, false)] :
        List (Fin (3 - 1) × Bool))
      (Equiv.swap (0 : Fin 3) 1) 0 (2 * π) := by
  have hπ := pi_pos
  refine ⟨(1 * π / 24), (3 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 1 0 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int (-1)
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int (-1)
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three false 1 0 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int (-1)
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 0 1
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int (-1)
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(5 * π / 24), (7 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 0 1 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three true 0 1 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int (-1)
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 1 2
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int (-1)
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(9 * π / 24), (11 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 0 2 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int (-1)
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three true 0 2 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 0 2
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int (-1)
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(13 * π / 24), (15 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 2 0 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three false 2 0 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 1 0
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(17 * π / 24), (19 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 2 1 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three false 2 1 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 1 2
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int (-1)
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(21 * π / 24), (23 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 1 2 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three true 1 2 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 2 0
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(25 * π / 24), (27 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 1 0 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three true 1 0 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 1 0
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(29 * π / 24), (31 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 0 1 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three false 0 1 2 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 2 1
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(33 * π / 24), (35 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 0 2 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int 0
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three false 0 2 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 2 0
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(37 * π / 24), (39 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 2 0 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_0 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three true 2 0 1 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 0 1
        (cos_pos_of_int 1
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(41 * π / 24), (43 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 2 1 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_1_lt_2 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_zero_of_three true 2 1 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 2 1
        (cos_pos_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨(45 * π / 24), (47 * π / 24), by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact idleOn_of_three 1 2 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 2
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_2 (cos_pos_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
  · exact crossOn_one_of_three false 1 2 0 (by decide) (by decide)
      (by decide)
      (fun θ hθ => graphRadius_2_lt_1 (cos_pos_of_int 2
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
      (fun θ hθ => graphHeight_lt 0 2
        (cos_pos_of_int 1
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2]))
        (cos_neg_of_int 0
          (by norm_num; linarith [hθ.1, hθ.2])
          (by norm_num; linarith [hθ.1, hθ.2])))
  refine ⟨by linarith, ?_⟩
  exact idleOn_of_three 1 0 2 (by decide) (by decide)
      (by decide)
    (fun θ hθ => graphRadius_0_lt_1 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))
    (fun θ hθ => graphRadius_2_lt_0 (cos_neg_of_int 1
        (by push_cast; linarith [hθ.1, hθ.2])
        (by push_cast; linarith [hθ.1, hθ.2])))

/-- The graphs form a loop of configurations; each strand returns to itself. -/
theorem isConfLoop_borromeanGraph : IsConfLoop 1 graphRadius graphHeight where
  contDiff_r a := by unfold graphRadius; fun_prop
  contDiff_z a := by unfold graphHeight graphRadius; fun_prop
  pos := graphRadius_pos
  inj θ a b hr hz := by
    have h : Knot.borromeanGraph a θ = Knot.borromeanGraph b θ := by
      ext k
      rw [Knot.borromeanGraph_apply, Knot.borromeanGraph_apply, hr, hz]
    exact (Knot.borromeanGraph.injective h).1
  shift_r a θ := by
    rw [Equiv.Perm.one_apply, graphRadius, graphRadius]
    rw [show 2 * (θ + 2 * π - 2 * π * ((a : ℕ) : ℝ) / 3) =
      2 * (θ - 2 * π * ((a : ℕ) : ℝ) / 3) + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]
  shift_z a θ := by
    rw [Equiv.Perm.one_apply, graphHeight, graphHeight, graphRadius, graphRadius]
    rw [show 2 * (θ + 2 * π - 2 * π * ((a : ℕ) : ℝ) / 3) =
      2 * (θ - 2 * π * ((a : ℕ) : ℝ) / 3) + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi, show θ + 2 * π - 2 * π * ((a : ℕ) : ℝ) / 3 =
      θ - 2 * π * ((a : ℕ) : ℝ) / 3 + 2 * π by ring, cos_add_two_pi]

/-- A braid relation makes the word that is read a conjugate of `(σ₀⁻¹ σ₁)³`. -/
theorem exists_conj_eq {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    ∃ g, g * ((a⁻¹ * b * a * b⁻¹) * (a⁻¹ * b * a * b⁻¹) * (a⁻¹ * b * a * b⁻¹)) * g⁻¹ =
      a⁻¹ * b * (a⁻¹ * b) * (a⁻¹ * b) := by
  have h1 : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, ← h]
  have h2 : SemiconjBy (a * b * a) a b := by
    rw [SemiconjBy]
    calc a * b * a * a = b * a * b * a := by rw [h]
      _ = b * (a * b * a) := by group
  have h3 : SemiconjBy (a * b * a) b a := by
    rw [SemiconjBy]
    calc a * b * a * b = a * (b * a * b) := by group
      _ = a * (a * b * a) := by rw [← h]
  refine ⟨b⁻¹ * (a * b * a) * b⁻¹, ?_⟩
  have hX : b⁻¹ * (b * a * b⁻¹ * b⁻¹ * (b * a * b⁻¹ * b⁻¹) * (b * a * b⁻¹ * b⁻¹)) * b =
      a * b⁻¹ * (a * b⁻¹) * (a * b⁻¹) := by group
  have hu := ((h2.mul_right h3.inv_right).mul_right (h2.mul_right h3.inv_right)).mul_right
    (h2.mul_right h3.inv_right)
  rw [h1]
  set Δ := a * b * a
  set X := b * a * b⁻¹ * b⁻¹ * (b * a * b⁻¹ * b⁻¹) * (b * a * b⁻¹ * b⁻¹)
  calc b⁻¹ * Δ * b⁻¹ * X * (b⁻¹ * Δ * b⁻¹)⁻¹ = b⁻¹ * (Δ * (b⁻¹ * X * b)) * Δ⁻¹ * b := by group
    _ = _ := by rw [hX, hu.eq]; group

/-- **The Borromean rings are a closure of `(σ₀⁻¹ σ₁)³`.** -/
theorem isClosure_borromeanGraph :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk
      [(0, false), (1, true), (0, false), (1, true), (0, false), (1, true)]))
      Knot.borromeanGraph := by
  have hhom := ConfHomotopic.comp_reparam isConfLoop_borromeanGraph (φ := fun θ => θ)
    contDiff_id (fun θ => rfl)
  have h := isClosure_of_confHomotopic_readsOn hhom readsOn_borromeanGraph id
    (fun k => ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => (Equiv.Perm.sameCycle_one.1 hc)⟩)
    Knot.borromeanGraph (fun c t => by
      have hp : Function.minimalPeriod ((1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) c = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.2 rfl
      rw [id, hp, Nat.cast_one, one_mul]
      ext k
      rw [Knot.borromeanGraph_apply]
      fin_cases k <;> rfl)
  obtain ⟨g, hg⟩ := exists_conj_eq (a := BraidGroup.σ (0 : Fin (3 - 1)))
    (b := BraidGroup.σ (1 : Fin (3 - 1))) (BraidGroup.σ_braid (by decide))
  have h' := h.conj g
  have e1 : (FreeGroup.mk [(0, false), (1, true), (0, true), (1, false), (0, false), (1, true),
        (0, true), (1, false), (0, false), (1, true), (0, true), (1, false)] :
        FreeGroup (Fin (3 - 1))) =
      ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) *
      ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) *
      ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := rfl
  have e2 : (FreeGroup.mk [(0, false), (1, true), (0, false), (1, true), (0, false), (1, true)] :
      FreeGroup (Fin (3 - 1))) =
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) *
        ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) := rfl
  rw [e1] at h'
  simp only [map_mul, map_inv, BraidGroup.mk_of] at h'
  rw [hg] at h'
  rw [e2]
  simpa only [map_mul, map_inv, BraidGroup.mk_of] using h'

end ClosedBraid

end Braid
