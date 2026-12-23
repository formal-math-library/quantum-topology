/-
The maximum principle for functions with large second derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The maximum principle with exponentials

A function with `f ≥ 0` at the ends of an interval and `f'' ≥ μ² f` between them is at most the sum
of the exponentials falling from its values at the ends.

## Main results

* `FarTopology.InstantonClosed.le_add_exp_of_sq_mul_le_deriv2`: the maximum principle.
-/

open Set

namespace FarTopology.InstantonClosed

/-- A function that is at most zero at the ends of an interval and has `d'' ≥ μ² d` between them is
at most zero on the interval. -/
theorem nonpos_of_sq_mul_le_deriv2 {d d' d'' : ℝ → ℝ} {a b μ : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (d' t) t) (hd' : ∀ t ∈ Icc a b, HasDerivAt d' (d'' t) t)
    (hineq : ∀ t ∈ Ioo a b, μ ^ 2 * d t ≤ d'' t) (ha : d a ≤ 0) (hb : d b ≤ 0) {t : ℝ}
    (ht : t ∈ Icc a b) : d t ≤ 0 := by
  have hexp : ∀ c s : ℝ, HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * s) * c) s :=
    fun c s => by simpa using ((hasDerivAt_id s).const_mul c).exp
  set m := fun s => (d' s - μ * d s) * Real.exp (μ * s) with hm
  have hmd : ∀ s ∈ Icc a b, HasDerivAt m ((d'' s - μ ^ 2 * d s) * Real.exp (μ * s)) s :=
    fun s hs => ((((hd' s hs).fun_sub ((hd s hs).const_mul μ)).mul (hexp μ s))).congr_deriv
      (by ring)
  have hmon : MonotoneOn m (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun s hs => (hmd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hmd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    exact mul_nonneg (sub_nonneg.2 (hineq s hs)) (Real.exp_pos _).le
  set q := fun s => d s * Real.exp (-μ * s) with hq
  have hqd : ∀ s ∈ Icc a b, HasDerivAt q (m s * Real.exp (-2 * μ * s)) s := fun s hs => by
    refine ((hd s hs).mul (hexp (-μ) s)).congr_deriv ?_
    rw [hm, mul_assoc, ← Real.exp_add]
    ring_nf
  have hfin : q t ≤ 0 → d t ≤ 0 := fun h => nonpos_of_mul_nonpos_left h (Real.exp_pos _)
  rcases le_total 0 (m t) with h0 | h0
  · have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
    have hq' : MonotoneOn q (Icc t b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t b)
      (fun s hs => (hqd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hqd s (hsub (interior_subset hs))).hasDerivWithinAt) fun s hs =>
        mul_nonneg (h0.trans (hmon ht (hsub (interior_subset hs)) (interior_subset hs).1))
          (Real.exp_pos _).le
    exact hfin ((hq' (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2).trans
      (mul_nonpos_of_nonpos_of_nonneg hb (Real.exp_pos _).le))
  · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hq' : AntitoneOn q (Icc a t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t)
      (fun s hs => (hqd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hqd s (hsub (interior_subset hs))).hasDerivWithinAt) fun s hs =>
        mul_nonpos_of_nonpos_of_nonneg ((hmon (hsub (interior_subset hs)) ht
          (interior_subset hs).2).trans h0) (Real.exp_pos _).le
    exact hfin ((hq' (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1).trans
      (mul_nonpos_of_nonpos_of_nonneg ha (Real.exp_pos _).le))

/-- **The maximum principle for `f'' ≥ μ² f`**: a function that is non-negative at the ends of an
interval is at most the sum of the exponentials falling from its values there. -/
theorem le_add_exp_of_sq_mul_le_deriv2 {f f' f'' : ℝ → ℝ} {a b μ : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ∈ Ioo a b, μ ^ 2 * f t ≤ f'' t) (ha : 0 ≤ f a) (hb : 0 ≤ f b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    f t ≤ f a * Real.exp (-μ * (t - a)) + f b * Real.exp (-μ * (b - t)) := by
  have hexp : ∀ c k s : ℝ, HasDerivAt (fun r => Real.exp (c * r + k))
      (Real.exp (c * s + k) * c) s := fun c k s => by
    simpa using (((hasDerivAt_id s).const_mul c).add_const k).exp
  set E := fun s => f a * Real.exp (-μ * s + μ * a) + f b * Real.exp (μ * s + -μ * b)
  set E' := fun s => f a * (Real.exp (-μ * s + μ * a) * -μ) +
    f b * (Real.exp (μ * s + -μ * b) * μ)
  have hE : ∀ s, HasDerivAt E (E' s) s := fun s =>
    ((hexp _ _ s).const_mul _).add ((hexp _ _ s).const_mul _)
  have hE' : ∀ s, HasDerivAt E' (μ ^ 2 * E s) s := fun s =>
    ((((hexp _ _ s).mul_const _).const_mul _).add
      (((hexp _ _ s).mul_const _).const_mul _)).congr_deriv (by simp only [E]; ring)
  have h := nonpos_of_sq_mul_le_deriv2 (d := fun s => f s - E s) (μ := μ)
    (d' := fun s => f' s - E' s) (d'' := fun s => f'' s - μ ^ 2 * E s)
    (fun s hs => (hf s hs).sub (hE s)) (fun s hs => (hf' s hs).sub (hE' s))
    (fun s hs => by nlinarith [hineq s hs]) ?_ ?_ ht
  · rw [show -μ * (t - a) = -μ * t + μ * a by ring, show -μ * (b - t) = μ * t + -μ * b by ring]
    linarith
  · simp only [E, neg_mul, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (μ * a + -(μ * b))]
  · simp only [E, neg_mul, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(μ * b) + μ * a)]

end FarTopology.InstantonClosed
