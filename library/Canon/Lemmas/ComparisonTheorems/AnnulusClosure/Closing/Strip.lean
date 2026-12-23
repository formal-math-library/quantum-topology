/-
Strands in the strip that is wrapped around the annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Boxes
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Strands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Strands in the strip

The strip `[0, n + 1] × [-1, 1]` is wrapped once around the annulus. Strands in the strip that run
from its upper to its lower side, and closed curves in it, become strands that continue each other.

## Main results

* `ComparisonTheorems.AnnulusClosure.isStrandSystem_wrap`: strands in the strip wrap to a system of
  strands.
* `ComparisonTheorems.AnnulusClosure.image_wrap_framedPointsOn`: the framed points of a wrapped strand.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Braid.ClosedBraid (cyl)
open Homfly.Annulus (region)
open scoped ContDiff

variable {n : ℕ}

/-- The wrapping of the strip is an immersion. -/
theorem eq_zero_of_fderiv_wrap {p u : EuclideanSpace ℝ (Fin 3)} (hp : p 0 < n + 1)
    (h : fderiv ℝ (wrap n) p u = 0) : u = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hr : 0 < 2 - p 0 / ((n : ℝ) + 1) := by linarith [(div_lt_one hn).2 hp]
  rw [fderiv_wrap] at h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2
  have hs := Real.sin_sq_add_cos_sq (Real.pi * (1 - p 1))
  set C := Real.cos (Real.pi * (1 - p 1))
  set S := Real.sin (Real.pi * (1 - p 1))
  have e0 : u 0 / ((n : ℝ) + 1) = 0 := by
    linear_combination -C * h0 - S * h1 - u 0 / ((n : ℝ) + 1) * hs
  have e1 : (2 - p 0 / ((n : ℝ) + 1)) * Real.pi * u 1 = 0 := by
    linear_combination S * h0 - C * h1 - (2 - p 0 / ((n : ℝ) + 1)) * Real.pi * u 1 * hs
  ext i
  fin_cases i
  · exact (div_eq_zero_iff.1 e0).resolve_right hn.ne'
  · exact (mul_eq_zero.1 e1).resolve_left (mul_pos hr Real.pi_pos).ne'
  · exact h2

/-- The wrapping of the strip is injective, the lower side being left out. -/
theorem wrap_injective {p q : EuclideanSpace ℝ (Fin 3)} (hp : p 0 < n + 1) (hq : q 0 < n + 1)
    (hp1 : p 1 ∈ Ioc (-1 : ℝ) 1) (hq1 : q 1 ∈ Ioc (-1 : ℝ) 1) (h : wrap n p = wrap n q) :
    p = q := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hr : 2 - p 0 / ((n : ℝ) + 1) ≠ 0 := by linarith [(div_lt_one hn).2 hp]
  have h0 : p 0 = q 0 := by
    have h3 := congrArg (fun y => ‖shadow y‖) h
    simp only [norm_shadow_wrap n hp, norm_shadow_wrap n hq] at h3
    exact (div_left_inj' hn.ne').1 (sub_right_injective h3)
  have hc := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have hs := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp only [wrap, ← h0] at hc hs h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr hc) (mul_left_cancel₀ hr hs))
  have hk' : q 1 - p 1 = 2 * k := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
  have hk0 : k = 0 := by
    have h3 : (k : ℝ) < 1 := by linarith [hp1.1, hq1.2]
    have h4 : (-1 : ℝ) < k := by linarith [hp1.2, hq1.1]
    have h3' : k < 1 := by exact_mod_cast h3
    have h4' : -1 < k := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk'
  ext i
  fin_cases i
  exacts [h0, by simpa using (sub_eq_zero.1 hk').symm, h2]

/-- The wrapping has period `2`. -/
theorem wrap_add_two (p : EuclideanSpace ℝ (Fin 3)) : wrap n (p + !₂[0, 2, 0]) = wrap n p := by
  have h : Real.pi * (1 - (p 1 + 2)) = Real.pi * (1 - p 1) - 2 * Real.pi := by ring
  simp [wrap, cyl, h]

/-- The derivative of the wrapping has period `2`. -/
theorem fderiv_wrap_add_two (p u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (wrap n) (p + !₂[0, 2, 0]) u = fderiv ℝ (wrap n) p u := by
  have h : Real.pi * (1 - (p 1 + 2)) = Real.pi * (1 - p 1) - 2 * Real.pi := by ring
  simp [fderiv_wrap, h]

/-- The velocity of a wrapped curve is the image of the velocity under the derivative of the
wrapping. -/
theorem deriv_wrap_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s => wrap n (γ s)) t = fderiv ℝ (wrap n) (γ t) (deriv γ t) :=
  (((contDiff_wrap n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

/-- The framed points of a wrapped strand are the wrapped framed points. -/
theorem image_wrap_framedPointsOn {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (S : Set ℝ) : pushPoints (wrap n) '' framedPointsOn γ f S =
      framedPointsOn (fun t => wrap n (γ t)) (fun t => fderiv ℝ (wrap n) (γ t) (f t)) S := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, deriv_wrap_comp (hγ t)]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, deriv_wrap_comp (hγ t)]⟩

/-- **Strands in the strip wrap to strands that continue each other**, when the end of every strand
overlaps with the beginning of the next one, for an arc two levels higher. -/
theorem isStrandSystem_wrap {ι : Type*} {σ : Equiv.Perm ι}
    {g f : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 i q.2)
    (hf : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 i q.2)
    (hov : ∃ δ > 0, ∀ u i s, |s| < δ →
      (g u (σ i) s = g u i (s + 1) ∨ g u (σ i) s = g u i (s + 1) + !₂[0, 2, 0]) ∧
        f u i (s + 1) = f u (σ i) s)
    (himm : ∀ u i, ∀ s ∈ Ico (0 : ℝ) 1,
      deriv (g u i) s ≠ 0 ∧ ∀ a : ℝ, f u i s ≠ a • deriv (g u i) s)
    (hinj : ∀ u i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, g u i s = g u j s' → i = j ∧ s = s')
    (hmem : ∀ u i, ∀ s ∈ Ico (0 : ℝ) 1, (0 < g u i s 0 ∧ g u i s 0 < n + 1) ∧
      g u i s 1 ∈ Ioc (-1 : ℝ) 1) :
    IsStrandSystem region σ (fun u i s => wrap n (g u i s))
      fun u i s => fderiv ℝ (wrap n) (g u i s) (f u i s) := by
  have hd : ∀ u i, Differentiable ℝ (g u i) := fun u i =>
    ((hg i).comp (contDiff_const (c := u).prodMk contDiff_id)).differentiable (by simp)
  refine ⟨fun i => (contDiff_wrap n).comp (hg i), fun i => ?_, ?_, fun u i s hs => ?_,
    fun u i j s hs s' hs' h => ?_, fun u i s hs => ?_⟩
  · exact (((contDiff_wrap n).fderiv_right (m := ∞) (by simp)).comp (hg i)).clm_apply (hf i)
  · obtain ⟨δ, hδ, h⟩ := hov
    refine ⟨δ, hδ, fun u i s hs => ?_⟩
    obtain ⟨h1 | h1, h2⟩ := h u i s hs
    · exact ⟨by rw [h1], by rw [h1, h2]⟩
    · exact ⟨by rw [h1, wrap_add_two], by rw [h1, h2, fderiv_wrap_add_two]⟩
  · have hlt := (hmem u i s hs).1.2
    rw [deriv_wrap_comp (hd u i s)]
    refine ⟨fun h => (himm u i s hs).1 (eq_zero_of_fderiv_wrap hlt h), fun a h =>
      (himm u i s hs).2 a (sub_eq_zero.1 (eq_zero_of_fderiv_wrap hlt ?_))⟩
    rw [map_sub, map_smul, h, sub_self]
  · exact hinj u i j s hs s' hs' (wrap_injective (hmem u i s hs).1.2 (hmem u j s' hs').1.2
      (hmem u i s hs).2 (hmem u j s' hs').2 h)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := (hmem u i s hs).1
    have h2 := (div_lt_one hn).2 h1.2
    have h3 := div_pos h1.1 hn
    rw [Annulus.mem_thickening_region, norm_shadow_wrap n h1.2]
    constructor <;> linarith

end ComparisonTheorems.AnnulusClosure
