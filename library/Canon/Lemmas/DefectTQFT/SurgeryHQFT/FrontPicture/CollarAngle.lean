/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedFraming

/-!
# The angle of a framing where a line turns upright

Where a velocity passes from that of a line to a vertical one with a fixed framing, the place
across is horizontal only where the framing has the same place across as a multiple of the
velocity, and then its real part has the sign of the depth of what is left.  Scaling, and adding
multiples of the velocity to the framing, does not change the rules.

## Main definitions

* `DefectTQFT.FRS.uprightTurn`: the velocity on the way to the vertical one.

## Main results

* `DefectTQFT.FRS.depthCoord_smul_add`: scaling and multiples of the velocity.
* `DefectTQFT.FRS.re_depthCoord_uprightTurn_neg`, `exists_uprightTurn_front`: the passage away
  from the viewer and towards him.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The velocity on the way from `v` to the vertical vector of height `η`. -/
def uprightTurn (v : ℝ × ℝ × ℝ) (η a : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - a) * v.1, (1 - a) * v.2.1, (1 - a) * v.2.2 + a * η)

/-- Scaling the vectors and adding multiples of the velocity to the framing. -/
theorem depthCoord_smul_add (T ν : ℝ × ℝ × ℝ) (p q d : ℝ) :
    (depthCoord (p • T) (q • ν + d • T)).im = p * q * (depthCoord T ν).im ∧
      (depthCoord (p • T) (q • ν + d • T)).re = p ^ 2 * q * (depthCoord T ν).re := by
  constructor <;>
    simp only [im_depthCoord, re_depthCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

variable {v f : ℝ × ℝ × ℝ} {η a : ℝ}

/-- Off the vertical end a horizontal place across has the depth of what is left when the place
across of the framing is taken away along the line. -/
theorem re_depthCoord_uprightTurn (hv : v.2.1 ≠ 0) (ha : a ≠ 1)
    (him : (depthCoord (uprightTurn v η a) f).im = 0) :
    (depthCoord (uprightTurn v η a) f).re =
      ((uprightTurn v η a).2.1 ^ 2 + (uprightTurn v η a).2.2 ^ 2) *
        (f.1 - f.2.1 / v.2.1 * v.1) := by
  have h1 : (1 - a) * v.2.1 ≠ 0 := mul_ne_zero (sub_ne_zero.2 ha.symm) hv
  rw [im_depthCoord, uprightTurn] at him
  have hk : f.2.1 / v.2.1 * v.2.1 = f.2.1 := div_mul_cancel₀ _ hv
  generalize f.2.1 / v.2.1 = k at hk ⊢
  refine mul_left_cancel₀ h1 ?_
  simp only [re_depthCoord, uprightTurn] at him ⊢
  linear_combination ((1 - a) * v.1 * ((1 - a) * v.2.2 + a * η)) * him +
    ((1 - a) * v.1 * (((1 - a) * v.2.1) ^ 2 + ((1 - a) * v.2.2 + a * η) ^ 2)) * hk

/-- **Away from the viewer** with any speed of the turn. -/
theorem re_depthCoord_uprightTurn_neg (hv : v.2.1 ≠ 0) (hf : f.2.1 ≠ 0) (hη : η ≠ 0)
    (h : f.1 - f.2.1 / v.2.1 * v.1 < 0) (him : (depthCoord (uprightTurn v η a) f).im = 0) :
    (depthCoord (uprightTurn v η a) f).re < 0 := by
  rcases eq_or_ne a 1 with rfl | ha
  · simp [im_depthCoord, uprightTurn, hf, hη] at him
  rw [re_depthCoord_uprightTurn hv ha him]
  refine mul_neg_of_pos_of_neg ?_ h
  have h1 : (1 - a) * v.2.1 ≠ 0 := mul_ne_zero (sub_ne_zero.2 ha.symm) hv
  simp only [uprightTurn]
  positivity

/-- **Towards the viewer**, also a little before the turn starts, when the place across keeps its
side, or the framing and what is left without the height point to the viewer, or what is left
without the place across does. -/
theorem exists_uprightTurn_front (hη : 0 < η * v.2.2) (hv : v.2.1 ≠ 0) (hf : f.2.1 ≠ 0)
    (h : 0 < (f.2.1 * v.2.2 - f.2.2 * v.2.1) * (η * f.2.1) ∨
      (0 < f.1 ∧ 0 < f.1 - f.2.2 / v.2.2 * v.1) ∨ 0 < f.1 - f.2.1 / v.2.1 * v.1) :
    ∃ ν > 0, ∀ a ∈ Icc (-ν) 1, (depthCoord (uprightTurn v η a) f).im = 0 →
      0 < (depthCoord (uprightTurn v η a) f).re := by
  have hvH := right_ne_zero_of_mul hη.ne'
  set z := fun a => depthCoord (uprightTurn v η a) f
  have hgood : ∀ a ∈ Icc (0 : ℝ) 1, (z a).im ≠ 0 ∨ 0 < (z a).re := fun a ha => by
    refine or_iff_not_imp_left.2 fun him => ?_
    rw [not_not] at him
    rcases eq_or_ne a 1 with rfl | ha'
    · simp [z, im_depthCoord, uprightTurn, hf, left_ne_zero_of_mul hη.ne'] at him
    have ha₁ : a < 1 := ha.2.lt_of_ne ha'
    rcases h with h | ⟨h₁, h₂⟩ | h
    · exfalso
      simp only [z, im_depthCoord, uprightTurn] at him
      have e : (f.2.1 * v.2.2 - f.2.2 * v.2.1) * (η * f.2.1) * (1 - a) +
          (η * f.2.1) ^ 2 * a = 0 := by linear_combination (η * f.2.1) * him
      nlinarith [mul_pos h (sub_pos.2 ha₁), mul_nonneg (sq_nonneg (η * f.2.1)) ha.1]
    · have hp : 0 < v.2.2 * ((1 - a) * v.2.2 + a * η) := by
        nlinarith [mul_pos (mul_self_pos.2 hvH) (sub_pos.2 ha₁), mul_nonneg hη.le ha.1]
      have e := him
      simp only [z, im_depthCoord, uprightTurn] at e
      have key : v.2.2 * ((1 - a) * v.2.2 + a * η) * (z a).re =
          ((uprightTurn v η a).2.1 ^ 2 + (uprightTurn v η a).2.2 ^ 2) *
            ((1 - a) * v.2.2 ^ 2 * (f.1 - f.2.2 / v.2.2 * v.1) + a * (η * v.2.2) * f.1) := by
        have hk : f.2.2 / v.2.2 * v.2.2 = f.2.2 := div_mul_cancel₀ _ hvH
        generalize f.2.2 / v.2.2 = k at hk ⊢
        simp only [z, re_depthCoord, uprightTurn]
        linear_combination (-((1 - a) ^ 2 * v.2.1 * v.1 * v.2.2)) * e +
          ((1 - a) * v.1 * v.2.2 * (((1 - a) * v.2.1) ^ 2 + ((1 - a) * v.2.2 + a * η) ^ 2)) * hk
      refine pos_of_mul_pos_right (key ▸ mul_pos ?_ ?_) hp.le
      · have := mul_ne_zero (sub_ne_zero.2 ha'.symm) hv
        simp only [uprightTurn]
        positivity
      · have : 0 < (1 - a) * v.2.2 ^ 2 * (f.1 - f.2.2 / v.2.2 * v.1) :=
          mul_pos (mul_pos (sub_pos.2 ha₁) (by positivity)) h₂
        linarith [mul_nonneg (mul_nonneg ha.1 hη.le) h₁.le]
    · rw [re_depthCoord_uprightTurn hv ha' him]
      refine mul_pos ?_ h
      have := mul_ne_zero (sub_ne_zero.2 ha'.symm) hv
      simp only [uprightTurn]
      positivity
  have hc : Continuous z := by
    simp only [z, depthCoord, uprightTurn]
    fun_prop
  have hopen : IsOpen {a | (z a).im ≠ 0 ∨ 0 < (z a).re} :=
    (isOpen_ne_fun (Complex.continuous_im.comp hc) continuous_const).union
      (isOpen_lt continuous_const (Complex.continuous_re.comp hc))
  obtain ⟨ν, hν, hsub⟩ := Metric.isOpen_iff.1 hopen 0 (hgood 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨ν / 2, half_pos hν, fun a ha him => ?_⟩
  rcases lt_or_ge a 0 with h0 | h0
  · refine ((hsub ?_).resolve_left (not_not.2 him) :)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
    linarith [ha.1]
  · exact (hgood a ⟨h0, ha.2⟩).resolve_left (not_not.2 him)

end DefectTQFT.FRS

end
