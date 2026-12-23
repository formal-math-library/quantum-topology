/-
More noise, less knowledge.
-/
import Canon.Lemmas.FerromagneticPoint.Network
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# More noise, less knowledge

The observation of a point is degraded by further independent errors.  The posterior given the
degraded observation knows less.

## Main results

* `ComparisonTheorems.RandomBond.pairMean_mul_self_le`: the mean square of a posterior mean decreases.
* `ComparisonTheorems.RandomBond.signError_mono`: the error of a relative sign grows with the noise.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]
  {ω ω' ρ : A → ℝ} {d : G →+ A}

/-- A sum over the observations is a sum over the degraded observations and the further errors. -/
theorem sum_eq_sum_sum (hρ : ∑ n, ρ n = 1) (f : A → ℝ) :
    ∑ t, f t = ∑ t, ∑ n, ρ n * f (t + n) := by
  rw [sum_comm, ← one_mul (∑ t, f t), ← hρ, sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum, ← Equiv.sum_comp (Equiv.addRight n) f]
  rfl

/-- A sum over the errors that belong to the degraded observation. -/
theorem sum_degraded (h : ∀ t, ω' t = ∑ n, ρ n * ω (t + n)) (t : A) (f : G → ℝ) :
    ∑ x, ω' (t + d x) * f x = ∑ n, ρ n * ∑ x, ω (t + n + d x) * f x := by
  simp only [h, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by rw [add_right_comm]; ring

/-- **Data processing.** The mean square of the posterior mean of `f` decreases when the observation
is degraded. -/
theorem pairMean_mul_self_le (hω : ∀ a, 0 ≤ ω a) (hρ₀ : ∀ a, 0 ≤ ρ a) (hρ : ∑ n, ρ n = 1)
    (h : ∀ t, ω' t = ∑ n, ρ n * ω (t + n)) (f : G → ℝ) :
    pairMean ω' d (fun x s => f x * f s) ≤ pairMean ω d fun x s => f x * f s := by
  have hsq : ∀ (η : A → ℝ) t, ∑ x, ∑ s, η (t + d x) * η (t + d s) * (f x * f s) =
      (∑ x, η (t + d x) * f x) ^ 2 := fun η t => by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
  simp only [pairMean, hsq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_eq_sum_sum hρ fun t => (∑ x, ω (t + d x) * f x) ^ 2 / ∑ x, ω (t + d x)]
  refine sum_le_sum fun t _ => ?_
  have h1 := sum_degraded (d := d) h t f
  have h2 := sum_degraded (d := d) h t fun _ => 1
  simp only [mul_one] at h2
  have hZ : ∀ t, 0 ≤ ∑ x, ω (t + d x) := fun t => sum_nonneg fun x _ => hω _
  rw [h1, h2]
  refine div_le_of_le_mul₀ (sum_nonneg fun n _ => mul_nonneg (hρ₀ n) (hZ _))
    (sum_nonneg fun n _ => mul_nonneg (hρ₀ n) (div_nonneg (sq_nonneg _) (hZ _)))
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun n _ => mul_nonneg (hρ₀ n) (div_nonneg (sq_nonneg _) (hZ _)))
      (fun n _ => mul_nonneg (hρ₀ n) (hZ _)) fun n _ => ?_)
  rcases (hZ (t + n)).eq_or_lt with h0 | h0
  · have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => hω _).1 h0.symm
    have h4 : ∑ x, ω (t + n + d x) * f x = 0 := sum_eq_zero fun x hx => by rw [h3 x hx, zero_mul]
    simp [h4]
  · exact le_of_eq (by field_simp)

/-- **Data processing.** The error of a value of the truth grows when the observation is
degraded. -/
theorem pairProb_ne_le {β : Type*} [Finite β] (hω : ∀ a, 0 ≤ ω a) (h₁ : ∑ a, ω a = 1)
    (h₁' : ∑ a, ω' a = 1) (hρ₀ : ∀ a, 0 ≤ ρ a) (hρ : ∑ n, ρ n = 1)
    (h : ∀ t, ω' t = ∑ n, ρ n * ω (t + n)) (f : G → β) :
    pairProb ω d (fun x s => f x ≠ f s) ≤ pairProb ω' d fun x s => f x ≠ f s := by
  classical
  have := Fintype.ofFinite β
  have key : ∀ η : A → ℝ, ∑ a, η a = 1 → pairProb η d (fun x s => f x ≠ f s) +
      ∑ j, pairMean η d (fun x s => (if f x = j then 1 else 0) * if f s = j then 1 else 0) = 1 :=
    fun η hη => by
      rw [pairProb, ← pairMean_sum, ← pairMean_add]
      refine .trans (congrArg _ (funext fun x => funext fun s => ?_)) (pairMean_const hη 1)
      by_cases hxs : f x = f s <;> simp [hxs]
  have h₂ := key ω h₁
  have h₃ := key ω' h₁'
  have h₄ := sum_le_sum fun j (_ : j ∈ univ) =>
    pairMean_mul_self_le (d := d) hω hρ₀ hρ h fun x => if f x = j then 1 else 0
  linarith

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A sum over the two spins. -/
theorem sum_zmod_two (F : ZMod 2 → ℝ) : ∑ x, F x = F 0 + F 1 :=
  Fin.sum_univ_two F

/-- The probabilities of the errors add up to one. -/
theorem sum_noise (p : E → ℝ) : ∑ c, noise p c = 1 := by
  simp only [noise]
  rw [← Fintype.prod_sum fun e (x : ZMod 2) => if x = 0 then 1 - p e else p e]
  exact prod_eq_one fun e _ => by simp [sum_zmod_two]

/-- Two rounds of independent errors are one round. -/
theorem noise_eq_sum {p q r : E → ℝ} (h : ∀ e, q e = p e * (1 - r e) + (1 - p e) * r e)
    (c : E → ZMod 2) : noise q c = ∑ n, noise r n * noise p (c + n) := by
  simp only [noise, ← prod_mul_distrib, Pi.add_apply]
  rw [← Fintype.prod_sum fun e (x : ZMod 2) =>
    (if x = 0 then 1 - r e else r e) * if c e + x = 0 then 1 - p e else p e]
  refine prod_congr rfl fun e _ => ?_
  have h' : c e = 0 ∨ c e = 1 := by generalize c e = x; revert x; decide
  rcases h' with h' | h' <;> simp [sum_zmod_two, h', h, CharTwo.add_self_eq_zero] <;> ring

/-- The error of a relative sign in terms of the mean square of its posterior mean. -/
theorem pairMean_sign (ends : E → V × V) (p : E → ℝ) (u v : V) :
    pairMean (noise p) (cut ends) (fun x s => (if x u = x v then 1 else -1) *
      (if s u = s v then 1 else -1)) = 1 - 2 * signError ends p u v := by
  have h : ∀ a b a' b' : ZMod 2, a + b ≠ a' + b' ↔ ¬(a = b ↔ a' = b') := by decide
  rw [eq_sub_iff_add_eq, two_mul, signError, pairProb, ← pairMean_add, ← pairMean_add]
  refine .trans (congrArg _ (funext fun x => funext fun s => ?_)) (pairMean_const (sum_noise p) 1)
  simp only [h]
  by_cases h₁ : x u = x v <;> by_cases h₂ : s u = s v <;> norm_num [h₁, h₂]

/-- More noise is further noise. -/
theorem exists_noise_eq_sum {p q : E → ℝ} (h : ∀ e, p e ≤ q e) (h₁ : ∀ e, q e ≤ 1 / 2) :
    ∃ ρ : (E → ZMod 2) → ℝ, (∀ n, 0 ≤ ρ n) ∧ ∑ n, ρ n = 1 ∧
      ∀ c, noise q c = ∑ n, ρ n * noise p (c + n) := by
  have h' : ∀ e, ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ q e = p e * (1 - r) + (1 - p e) * r := fun e => by
    rcases (h e).eq_or_lt with he | he
    · exact ⟨0, le_rfl, zero_le_one, by rw [he]; ring⟩
    · have hp : 0 < 1 - 2 * p e := by linarith [h₁ e]
      refine ⟨(q e - p e) / (1 - 2 * p e), div_nonneg (sub_nonneg.2 he.le) hp.le,
        (div_le_one hp).2 (by linarith [h₁ e]), ?_⟩
      linear_combination -div_mul_cancel₀ (q e - p e) hp.ne'
  choose r hr₀ hr₁ hr using h'
  exact ⟨noise r, noise_nonneg hr₀ hr₁, sum_noise r, noise_eq_sum hr⟩

/-- **Monotonicity.** The error of a relative sign grows with the noise. -/
theorem signError_mono (ends : E → V × V) {p q : E → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h : ∀ e, p e ≤ q e)
    (h₁ : ∀ e, q e ≤ 1 / 2) (u v : V) : signError ends p u v ≤ signError ends q u v := by
  obtain ⟨ρ, hρ₀, hρ, hq⟩ := exists_noise_eq_sum h h₁
  have := pairMean_mul_self_le (d := cut ends)
    (fun c => noise_nonneg h₀ (fun e => by linarith [h e, h₁ e]) c) hρ₀ hρ hq
    fun x => if x u = x v then 1 else -1
  rw [pairMean_sign, pairMean_sign] at this
  linarith

end Network

end ComparisonTheorems.RandomBond
