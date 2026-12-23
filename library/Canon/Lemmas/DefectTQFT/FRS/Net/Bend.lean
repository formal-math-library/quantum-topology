/-
Two rays bent into a line near the centre.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Collapse
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bending two rays into a line

Two rays in distinct directions are symmetric to a bisector; keeping them so they can be bent into
the line across the bisector near the centre.

## Main definitions

* `DefectTQFT.Net.bentAngle β R`: the half angle between the bent rays.
* `DefectTQFT.Net.bentPair d β R`: the two bent rays.

## Main results

* `DefectTQFT.Net.exists_bisector`: the bisector of two rays.
* `DefectTQFT.Net.inner_eq_iff`: the two rays at an angle with the bisector, by their cosine.
-/

open Set Real
open scoped RealInnerProductSpace ContDiff

namespace DefectTQFT.Net

noncomputable section

/-- Two directions are symmetric to a bisector. -/
theorem exists_bisector {t t' : ℝ} (h : dir t ≠ dir t') :
    ∃ d β : ℝ, 0 < β ∧ β < π ∧ dir (d - β) = dir t ∧ dir (d + β) = dir t' := by
  set u := toIcoMod two_pi_pos t t' with hu
  obtain ⟨hu1, hu2⟩ := toIcoMod_mem_Ico two_pi_pos t t'
  have hdir : dir u = dir t' := by
    rw [dir_eq_dir_iff]
    refine ⟨toIcoDiv two_pi_pos t t', ?_⟩
    rw [hu, ← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul two_pi_pos t t').symm
  have hlt : t < u := lt_of_le_of_ne hu1 fun he => h (he ▸ hdir)
  exact ⟨(t + u) / 2, (u - t) / 2, by linarith, by linarith, by ring_nf,
    by rw [← hdir]; ring_nf⟩

/-- The half angle of the bent rays: right below half the radius `R`, and `β` from `R` on. -/
def bentAngle (β R ρ : ℝ) : ℝ := β + smoothTransition (2 - 2 * ρ / R) * (π / 2 - β)

variable {β R : ℝ}

theorem contDiff_bentAngle : ContDiff ℝ ∞ (bentAngle β R) :=
  contDiff_const.add ((smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const R))).mul contDiff_const)

theorem bentAngle_of_le (hR : 0 < R) {ρ : ℝ} (hρ : R ≤ ρ) : bentAngle β R ρ = β := by
  have h : 2 - 2 * ρ / R ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hR]
    linarith
  rw [bentAngle, smoothTransition.zero_of_nonpos h, zero_mul, add_zero]

theorem bentAngle_near_zero (hR : 0 < R) {ρ : ℝ} (hρ : ρ ≤ R / 2) :
    bentAngle β R ρ = π / 2 := by
  have h : 1 ≤ 2 - 2 * ρ / R := by
    have : 2 * ρ / R ≤ 1 := by rw [div_le_one hR]; linarith
    linarith
  rw [bentAngle, smoothTransition.one_of_one_le h]
  ring

theorem bentAngle_mem (hβ : β ∈ Ioo (0 : ℝ) π) (ρ : ℝ) : bentAngle β R ρ ∈ Ioo (0 : ℝ) π := by
  have h1 := smoothTransition.nonneg (2 - 2 * ρ / R)
  have h2 := smoothTransition.le_one (2 - 2 * ρ / R)
  have hpi := pi_pos
  rw [bentAngle]
  rcases le_total β (π / 2) with h | h
  · constructor <;> nlinarith [hβ.1, hβ.2]
  · constructor <;> nlinarith [hβ.1, hβ.2]

/-- The two rays bent into a line near the centre. -/
def bentPair (d β R : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun ρ => d - bentAngle β R ρ, fun ρ => d + bentAngle β R ρ]

theorem cos_mem {γ : ℝ} (h : γ ∈ Ioo (0 : ℝ) π) : cos γ ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := strictAntiOn_cos (left_mem_Icc.2 pi_pos.le) (Ioo_subset_Icc_self h) h.1
  have h2 := strictAntiOn_cos (Ioo_subset_Icc_self h) (right_mem_Icc.2 pi_pos.le) h.2
  rw [cos_zero] at h1
  rw [cos_pi] at h2
  exact ⟨h2, h1⟩

theorem separated_pair {d γ : ℝ} (h : γ ∈ Ioo (0 : ℝ) π) : dir (d - γ) ≠ dir (d + γ) := by
  intro he
  obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 he
  obtain ⟨m, hm⟩ : ∃ m : ℤ, γ = m * π := ⟨k, by linarith⟩
  have hm0 : (0 : ℝ) < m := by
    by_contra hc
    nlinarith [h.1, pi_pos, not_lt.1 hc]
  have hm1 : (m : ℝ) < 1 := by
    by_contra hc
    nlinarith [h.2, pi_pos, not_lt.1 hc]
  norm_cast at hm0 hm1
  omega

theorem separated_bentPair (d : ℝ) (hβ : β ∈ Ioo (0 : ℝ) π) (ρ : ℝ) :
    Function.Injective fun j => dir (bentPair d β R j ρ) := by
  have h := separated_pair (d := d) (bentAngle_mem (R := R) hβ ρ)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [bentPair, eq_comm]

/-- A point is on one of the two rays at angle `γ` with `d` exactly when its component along `d` is
its norm times the cosine. -/
theorem inner_eq_iff {d γ : ℝ} {w : Plane} :
    ⟪w, dir d⟫ = ‖w‖ * cos γ ↔ w = ‖w‖ • dir (d - γ) ∨ w = ‖w‖ • dir (d + γ) := by
  have hx : ∀ s : ℝ, ⟪dir (d + s), dir d⟫ = cos s := fun s => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, cos_add, sin_add]
    linear_combination cos s * sin_sq_add_cos_sq d
  constructor
  · intro h
    have hy : ⟪w, dir (d + π / 2)⟫ ^ 2 = (‖w‖ * sin γ) ^ 2 := by
      have := inner_sq_add d w
      rw [h] at this
      linear_combination this - ‖w‖ ^ 2 * sin_sq_add_cos_sq γ
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with e | e
    · right
      nth_rw 1 [eq_frame d w]
      rw [h, e]
      ext i
      fin_cases i <;> simp [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two] <;> ring
    · left
      nth_rw 1 [eq_frame d w]
      rw [h, e]
      ext i
      fin_cases i <;>
        simp [cos_add, sin_add, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two] <;> ring
  · rintro (e | e) <;> nth_rw 1 [e] <;> rw [real_inner_smul_left]
    · rw [sub_eq_add_neg, hx, cos_neg]
    · rw [hx]

end

end DefectTQFT.Net
