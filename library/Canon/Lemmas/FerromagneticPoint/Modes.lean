/-
The modes of independent errors.
-/
import Canon.Lemmas.FerromagneticPoint.Series
import Canon.Lemmas.FerromagneticPoint.Tells

/-!
# The modes of independent errors

A function of independent errors is a sum of products of modes: for every error either the constant
`1`, or the deviation of the error from its mean.  The products are orthogonal, and further noise
damps every deviation.  A function that is small because of the errors in a set `B` has little mass
in the products that do not see `B`.

## Main definitions

* `ComparisonTheorems.RandomBond.mode`: the two modes of an error.
* `ComparisonTheorems.RandomBond.coefficient`: the coefficients of a function in the products of modes.

## Main results

* `ComparisonTheorems.RandomBond.noiseMean_sq_sum`: the products of modes are orthogonal.
* `ComparisonTheorems.RandomBond.noise_mul_sum_coefficient`: a function of the errors after further noise.
* `ComparisonTheorems.RandomBond.sum_coefficient_sq_le`: the mass in the products that do not see a set.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

/-- The mean square of a sum as a quadratic form. -/
theorem sum_mul_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (K : ι → κ → ℝ)
    (F : κ → ℝ) : ∑ c, w c * (∑ a, K c a * F a) ^ 2 =
      ∑ a, ∑ b, (∑ c, w c * (K c a * K c b)) * (F a * F b) := by
  simp only [pow_two, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- The two modes of an error of probability `p`: the constant `1`, and the deviation of the error
from its mean. -/
def mode (p : ℝ) (k a : ZMod 2) : ℝ :=
  if k = 0 then 1 else if a = 0 then -p else 1 - p

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A sum of products over all errors. -/
theorem sum_pi_zmod_two (F : E → ZMod 2 → ℝ) : ∑ c : E → ZMod 2, ∏ e, F e (c e) =
    ∏ e, (F e 0 + F e 1) := by
  rw [← Fintype.prod_sum]
  exact prod_congr rfl fun e _ => sum_zmod_two _

/-- The coefficient of a function of the errors in the product of the modes `k`. -/
noncomputable def coefficient (p : E → ℝ) (φ : (E → ZMod 2) → ℝ) (k : E → ZMod 2) : ℝ :=
  ∑ a, (∏ e, mode (p e) (k e) (a e)) * (noise p a * φ a)

/-- The constant mode has the mean as its coefficient. -/
theorem coefficient_zero (p : E → ℝ) (φ : (E → ZMod 2) → ℝ) :
    coefficient p φ 0 = noiseMean p φ := by
  simp [coefficient, noiseMean, mode]

/-- **The products of modes are orthogonal.** -/
theorem noiseMean_sq_sum (q : E → ℝ) (A : (E → ZMod 2) → ℝ) :
    noiseMean q (fun t => (∑ k, (∏ e, mode (q e) (k e) (t e)) * A k) ^ 2) =
      ∑ k, (∏ e, if k e = 0 then 1 else q e * (1 - q e)) * A k ^ 2 := by
  have h : ∀ k l : E → ZMod 2, ∑ t, noise q t * ((∏ e, mode (q e) (k e) (t e)) *
      ∏ e, mode (q e) (l e) (t e)) =
      if k = l then ∏ e, (if k e = 0 then 1 else q e * (1 - q e)) else 0 := fun k l => by
    simp only [noise, ← prod_mul_distrib]
    rw [sum_pi_zmod_two fun e c => (if c = 0 then 1 - q e else q e) *
      (mode (q e) (k e) c * mode (q e) (l e) c)]
    have h₀ : ∀ e, (if (0 : ZMod 2) = 0 then 1 - q e else q e) *
        (mode (q e) (k e) 0 * mode (q e) (l e) 0) + (if (1 : ZMod 2) = 0 then 1 - q e else q e) *
        (mode (q e) (k e) 1 * mode (q e) (l e) 1) =
        if k e = l e then (if k e = 0 then 1 else q e * (1 - q e)) else 0 := fun e => by
      have h₁ : (1 : ZMod 2) ≠ 0 := by decide
      generalize k e = x, l e = y
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
        simp [mode, h₁] <;> ring
    rw [prod_congr rfl fun e _ => h₀ e]
    split_ifs with hkl
    · exact prod_congr rfl fun e _ => if_pos (congrFun hkl e)
    · obtain ⟨e, he⟩ := Function.ne_iff.1 hkl
      exact prod_eq_zero (mem_univ e) (if_neg he)
  simp only [noiseMean, sum_mul_sq_sum, h, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  simp only [pow_two]

/-- **Further noise.** The errors `p` of the function `φ` become `q` by further errors `r`.  Every
deviation from the mean is damped by `1 - 2 * r`. -/
theorem noise_mul_sum_coefficient {p q r : E → ℝ}
    (hq : ∀ e, q e = p e * (1 - r e) + (1 - p e) * r e)
    (h : ∀ e, q e ≠ 1 ∧ (q e = 0 → p e = 0 ∧ r e = 0)) (φ : (E → ZMod 2) → ℝ) (t : E → ZMod 2) :
    noise q t * ∑ k, (∏ e, if k e = 0 then 1 else (1 - 2 * r e) / (q e * (1 - q e))) *
      coefficient p φ k * ∏ e, mode (q e) (k e) (t e) =
      ∑ n, noise r n * (noise p (t + n) * φ (t + n)) := by
  have h₀ : t + t = 0 := funext fun e => CharTwo.add_self_eq_zero (t e)
  have h₁ : ∑ n, noise r n * (noise p (t + n) * φ (t + n)) =
      ∑ a, φ a * ∏ e, ((if a e = 0 then 1 - p e else p e) *
        if t e + a e = 0 then 1 - r e else r e) := by
    rw [← Equiv.sum_comp (Equiv.addLeft t) fun n => noise r n * (noise p (t + n) * φ (t + n))]
    refine sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_addLeft, ← add_assoc, h₀, zero_add, prod_mul_distrib, noise, noise]
    simp only [Pi.add_apply]
    ring
  rw [h₁, mul_sum]
  simp only [coefficient, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h₂ : ∀ k : E → ZMod 2, noise q t * ((∏ e, if k e = 0 then 1 else (1 - 2 * r e) /
      (q e * (1 - q e))) * ((∏ e, mode (p e) (k e) (a e)) * (noise p a * φ a)) *
        ∏ e, mode (q e) (k e) (t e)) = φ a * ∏ e, ((if t e = 0 then 1 - q e else q e) *
          (if k e = 0 then 1 else (1 - 2 * r e) / (q e * (1 - q e))) *
          (if a e = 0 then 1 - p e else p e) * mode (p e) (k e) (a e) * mode (q e) (k e) (t e)) :=
    fun k => by simp only [noise, prod_mul_distrib]; ring
  rw [sum_congr rfl fun k _ => h₂ k, ← mul_sum, sum_pi_zmod_two fun e k =>
    (if t e = 0 then 1 - q e else q e) * (if k = 0 then 1 else (1 - 2 * r e) / (q e * (1 - q e))) *
      (if a e = 0 then 1 - p e else p e) * mode (p e) k (a e) * mode (q e) k (t e)]
  refine congrArg _ (prod_congr rfl fun e _ => ?_)
  have h₃ : (1 : ZMod 2) ≠ 0 := by decide
  have h₄ : (1 : ZMod 2) + 1 = 0 := by decide
  obtain ⟨h₅, h₆⟩ := h e
  have h₇ := hq e
  generalize a e = x, t e = y
  rcases eq_or_ne (q e) 0 with h₈ | h₈
  · obtain ⟨h₉, h₁₀⟩ := h₆ h₈
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
      simp [mode, h₃, h₄, h₈, h₉, h₁₀]
  · have h₉ : 1 - q e ≠ 0 := sub_ne_zero.2 h₅.symm
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
      simp only [mode, h₃, h₄, add_zero, zero_add, if_true, if_false] <;> field_simp <;>
      rw [h₇] <;> ring

/-- **Small functions.** If `φ` is bounded by a function `F` of the errors in `B`, then the mass of
`φ` in the products that do not see `B` is at most the product of the means of `F` and `φ`. -/
theorem sum_coefficient_sq_le {p : E → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1) {B : Set E}
    {φ F : (E → ZMod 2) → ℝ} (hφ : ∀ a, 0 ≤ φ a) (hF : ∀ a, φ a ≤ F a) (hFB : DependsOn F B) :
    ∑ k with ∀ e ∈ B, k e = 0, (∏ e, if k e = 0 then 1 else (p e * (1 - p e))⁻¹) *
      coefficient p φ k ^ 2 ≤ noiseMean p F * noiseMean p φ := by
  -- the errors outside `B` are kept, those in `B` are drawn again
  set P : (E → ZMod 2) → E → ℝ := fun a e => if e ∈ B then p e else if a e = 0 then 0 else 1 with hP
  have h₂ : ∑ k with ∀ e ∈ B, k e = 0, (∏ e, if k e = 0 then 1 else (p e * (1 - p e))⁻¹) *
      coefficient p φ k ^ 2 = ∑ a, noise p a * (φ a * noiseMean (P a) φ) := by
    have h₃ : ∀ k : E → ZMod 2, (if ∀ e ∈ B, k e = 0 then
        (∏ e, if k e = 0 then 1 else (p e * (1 - p e))⁻¹) * coefficient p φ k ^ 2 else 0) =
        (∏ e, if k e = 0 then 1 else if e ∈ B then 0 else (p e * (1 - p e))⁻¹) *
          (∑ a, (∏ e, mode (p e) (k e) (a e)) * (noise p a * φ a)) ^ 2 := fun k => by
      split_ifs with hk
      · refine congrArg₂ _ (prod_congr rfl fun e _ => ?_) rfl
        by_cases he : e ∈ B
        · rw [if_pos (hk e he), if_pos (hk e he)]
        · rw [if_neg he]
      · push Not at hk
        obtain ⟨e, he, hk⟩ := hk
        rw [prod_eq_zero (mem_univ e) (by rw [if_neg hk, if_pos he]), zero_mul]
    rw [sum_filter, sum_congr rfl fun k _ => h₃ k, sum_mul_sq_sum]
    simp only [noiseMean, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [← prod_mul_distrib]
    rw [sum_pi_zmod_two fun e k => (if k = 0 then 1 else if e ∈ B then 0 else
      (p e * (1 - p e))⁻¹) * (mode (p e) k (a e) * mode (p e) k (b e))]
    have h₄ : ∀ S T : E → ℝ, (∀ e, S e * ((if a e = 0 then 1 - p e else p e) *
        if b e = 0 then 1 - p e else p e) = (if a e = 0 then 1 - p e else p e) * T e) →
        (∏ e, S e) * (noise p a * φ a * (noise p b * φ b)) =
          noise p a * (φ a * ((∏ e, T e) * φ b)) := fun S T hST => by
      have := prod_congr (rfl : (univ : Finset E) = univ) fun e _ => hST e
      simp only [prod_mul_distrib] at this
      simp only [noise]
      linear_combination φ a * φ b * this
    refine h₄ _ _ fun e => ?_
    have h₆ : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hP]
    generalize a e = x, b e = y
    by_cases he : e ∈ B
    · simp [mode, he]
    rcases eq_or_ne (p e) 0 with h₇ | h₇
    · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
        simp [mode, he, h₆, h₇]
    rcases eq_or_ne (1 - p e) 0 with h₈ | h₈
    · have h₉ : p e = 1 := by linarith
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
        simp [mode, he, h₆, h₉]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
      simp only [mode, he, h₆, if_true, if_false] <;> field_simp <;> ring
  rw [h₂, mul_comm, noiseMean, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hφ a)) (noise_nonneg h₀ h₁ a)
  rw [← noiseMean_congr hFB fun e he => (if_pos he : P a e = p e)]
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF b)
    (noise_nonneg (fun e => ?_) (fun e => ?_) b)
  · simp only [hP]
    split_ifs
    exacts [h₀ e, le_rfl, zero_le_one]
  · simp only [hP]
    split_ifs
    exacts [h₁ e, zero_le_one, le_rfl]

end ComparisonTheorems.RandomBond
