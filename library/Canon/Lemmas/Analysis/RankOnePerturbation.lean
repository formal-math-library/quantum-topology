/-
Maps whose differential is close to a perturbation of the identity of rank one.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Perturbations of rank one

Let the differential of `f` at every point `x` of a convex set be within `e` of `1 + c x • ℓ(·) B`,
where `1 + c x * ℓ B` stays above `κ > 0`.  For small `e` every differential is injective and so
is `f` on the set: the coordinate `ℓ` is controlled by the mean value theorem, and the other ones
by the mean value inequality.

## Main results

* `RankOnePerturbation.injOn`: injectivity of the map.
* `RankOnePerturbation.injective_of_near`: injectivity of a differential.
-/

open Set

namespace RankOnePerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {B : E} {κ C e : ℝ}

/-- If `A` is within `e` of `1 + c • ℓ(·) B` in the direction `v` and `A v` is killed by `ℓ`, then
`ℓ v` is small. -/
private theorem abs_apply_le {c : ℝ} {Av v : E} (hκ : 0 < κ) (hℓ : ∀ v, |ℓ v| ≤ ‖v‖)
    (hc : κ ≤ 1 + c * ℓ B) (h : ‖Av - (v + (c * ℓ v) • B)‖ ≤ e * ‖v‖) (h0 : ℓ Av = 0) :
    |ℓ v| ≤ e * ‖v‖ / κ := by
  rw [le_div_iff₀ hκ]
  have h1 := (hℓ _).trans h
  rw [map_sub, h0, map_add, map_smul, smul_eq_mul, zero_sub, abs_neg,
    show ℓ v + c * ℓ v * ℓ B = ℓ v * (1 + c * ℓ B) by ring, abs_mul,
    abs_of_pos (hκ.trans_le hc)] at h1
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans h1

/-- A linear map near a perturbation of rank one of the identity is injective. -/
theorem injective_of_near {A : E →L[ℝ] E} {c : ℝ} (hκ : 0 < κ) (hℓ : ∀ v, |ℓ v| ≤ ‖v‖)
    (hC : |c| ≤ C) (hc : κ ≤ 1 + c * ℓ B) (he : e * (1 + C * ‖B‖ / κ) < 1)
    (h : ∀ v, ‖A v - (v + (c * ℓ v) • B)‖ ≤ e * ‖v‖) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  by_contra hv0
  have h1 := abs_apply_le hκ hℓ hc (h v) (by simp [hv])
  have h2 := h v
  rw [hv, zero_sub, norm_neg] at h2
  have h3 : ‖v‖ ≤ ‖v + (c * ℓ v) • B‖ + ‖(c * ℓ v) • B‖ := norm_le_add_norm_add _ _
  have h4 : ‖(c * ℓ v) • B‖ ≤ C * (e * ‖v‖ / κ) * ‖B‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    gcongr
    exact (abs_nonneg c).trans hC
  nlinarith [mul_lt_mul_of_pos_right he (norm_pos_iff.2 hv0),
    show C * (e * ‖v‖ / κ) * ‖B‖ = e * (C * ‖B‖ / κ) * ‖v‖ by ring]

/-- A map with differentials near perturbations of rank one of the identity, along one functional
and one vector, is injective on a convex set. -/
theorem injOn {S : Set E} (hS : Convex ℝ S) {f : E → E} {f' : E → E →L[ℝ] E} {c : E → ℝ}
    (hκ : 0 < κ) (hℓ : ∀ v, |ℓ v| ≤ ‖v‖) (hf : ∀ x ∈ S, HasFDerivAt f (f' x) x)
    (hC : ∀ x ∈ S, |c x| ≤ C) (hc : ∀ x ∈ S, κ ≤ 1 + c x * ℓ B)
    (he : e * (1 + C * ‖B‖ / κ) < 1)
    (h : ∀ x ∈ S, ∀ v, ‖f' x v - (v + (c x * ℓ v) • B)‖ ≤ e * ‖v‖) : InjOn f S := by
  intro p hp q hq hpq
  by_contra hne
  set v := q - p with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ S := fun t ht =>
    hS.add_smul_sub_mem hp hq ht
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (p + t • v)) (f' (p + t • v) v) t := fun t ht =>
    (hf _ (hmem t ht)).comp_hasDerivAt t (hl t)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ℓ (f (p + t • v)))
    (fun t => ℓ (f' (p + t • v) v)) zero_lt_one
    (fun t ht => (ℓ.hasFDerivAt.comp_hasDerivAt t (hd t ht)).continuousAt.continuousWithinAt)
    fun t ht => ℓ.hasFDerivAt.comp_hasDerivAt t (hd t (Ioo_subset_Icc_self ht))
  have hend : p + v = q := by simp [v]
  have h0 : ℓ (f' (p + t₀ • v) v) = 0 := by simpa [hend, hpq] using hslope
  have hx := hmem t₀ (Ioo_subset_Icc_self ht₀)
  have hℓv := abs_apply_le hκ hℓ (hc _ hx) (h _ hx v) h0
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖f' (p + t • v) v - v‖ ≤ (e + C * ‖B‖ / κ * e) * ‖v‖ := fun t ht => by
    have hxt := hmem t (Ico_subset_Icc_self ht)
    calc ‖f' (p + t • v) v - v‖
        = ‖(f' (p + t • v) v - (v + (c (p + t • v) * ℓ v) • B)) +
            (c (p + t • v) * ℓ v) • B‖ := by congr 1; abel
      _ ≤ e * ‖v‖ + C * (e * ‖v‖ / κ) * ‖B‖ := by
          refine (norm_add_le _ _).trans (add_le_add (h _ hxt v) ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          gcongr
          · exact (abs_nonneg _).trans (hC _ hxt)
          · exact hC _ hxt
      _ = _ := by ring
  have hg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => f (p + t • v) - t • v) (f' := fun t => f' (p + t • v) v - v)
    (fun t ht => ((hd t ht).sub (by simpa using (hasDerivAt_id t).smul_const v)).hasDerivWithinAt)
    hbound 1 (right_mem_Icc.2 zero_le_one)
  simp only [hend, zero_smul, add_zero, one_smul, sub_zero, hpq, sub_sub_cancel_left, norm_neg,
    mul_one] at hg
  nlinarith [mul_lt_mul_of_pos_right he hv0,
    show C * ‖B‖ / κ * e * ‖v‖ = e * (C * ‖B‖ / κ) * ‖v‖ by ring]

end RankOnePerturbation
