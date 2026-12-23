import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions that turn once

A continuous function without zeros on a ring that turns once round the origin is the identity up to
a factor without zeros and an error whose argument is less than a quarter turn. The factor is a
smooth function without zeros on the whole plane.

## Main result

* `EmbeddedContact.Ends.exists_contDiff_re_pos`
-/

noncomputable section

open Complex Set
open scoped ComplexConjugate ContDiff Manifold Topology

namespace EmbeddedContact.Ends

variable {H : ℂ → ℂ} {η R : ℝ}

/-- A function on a ring that turns once is the product of the identity and an exponential. -/
theorem exists_eq_mul_exp_of_hasWinding (hη : 0 < η) (hηR : η < R)
    (hH : ContinuousOn H {x | η ≤ ‖x‖ ∧ ‖x‖ ≤ R}) (h0 : ∀ x, η ≤ ‖x‖ → ‖x‖ ≤ R → H x ≠ 0)
    (h1 : HasWinding (fun t => H (R * exp (2 * Real.pi * t * I))) 1 1) :
    ∃ M : ℂ → ℂ, ContinuousOn M {0}ᶜ ∧ ∀ x, η ≤ ‖x‖ → ‖x‖ ≤ R → H x = x * exp (M x) := by
  have hR : 0 < R := hη.trans hηR
  have hlog : Real.log η ≤ Real.log R := Real.log_le_log hη hηR.le
  let w (z : ℂ) : ℂ := (projIcc _ _ hlog z.re : ℝ) + z.im * I
  have hw : Continuous w := by fun_prop
  have hwR (z : ℂ) : η ≤ ‖exp (w z)‖ ∧ ‖exp (w z)‖ ≤ R := by
    have : ‖exp (w z)‖ = Real.exp (projIcc _ _ hlog z.re) := by simp [w, norm_exp]
    rw [this, ← Real.log_le_iff_le_exp hη, ← Real.le_log_iff_exp_le hR]
    exact (projIcc _ _ hlog z.re).2
  have hF : Continuous fun z => H (exp (w z)) / exp (w z) :=
    (hH.comp_continuous (by fun_prop) hwR).div (by fun_prop) fun z => exp_ne_zero _
  have hF0 (z : ℂ) : H (exp (w z)) / exp (w z) ≠ 0 :=
    div_ne_zero (h0 _ (hwR z).1 (hwR z).2) (exp_ne_zero _)
  obtain ⟨L, ⟨hr, hL⟩, hu⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨_, hF⟩
    (a₀ := (Real.log R : ℂ)) (exp_log (hF0 _)) hF0
  replace hL (z : ℂ) : exp (L z) = H (exp (w z)) / exp (w z) := congrFun hL z
  have hL' (z : ℂ) : exp (L (z + 2 * Real.pi * I)) = exp (L z) := by
    have : exp (w (z + 2 * Real.pi * I)) = exp (w z) := by
      simp [w, add_mul, ← add_assoc, exp_add]
    rw [hL, hL, this]
  have hp : Function.Periodic L (2 * Real.pi * I) := by
    refine DFunLike.congr_fun (hu (L.comp ⟨(· + 2 * Real.pi * I), by fun_prop⟩)
      ⟨Eq.trans ?_ hr, funext fun z => (hL' z).trans (hL z)⟩)
    obtain ⟨-, φ, hφ, hHφ, h⟩ := h1
    have hw' (t : ℝ) : exp (w (Real.log R + 2 * Real.pi * t * I)) =
        R * exp (2 * Real.pi * t * I) := by
      have : w (Real.log R + 2 * Real.pi * t * I) = Real.log R + 2 * Real.pi * t * I := by
        simp [w, projIcc_right]
      rw [this, exp_add, ← ofReal_exp, Real.exp_log hR]
    have := FloerAnalysis.CR.sub_eq_sub_of_real_mul
      (α := fun t : ℝ => (L (Real.log R + 2 * Real.pi * t * I)).im)
      (β := fun t : ℝ => 2 * Real.pi * (φ t - t)) (by fun_prop) (by fun_prop) (fun t => ?_) 1 0
    · refine Complex.ext (Real.exp_injective ?_) ?_
      · rw [← norm_exp, ← norm_exp]
        exact congrArg _ (hL' _)
      · have h₁ : 2 * Real.pi * (φ 1 - 1) - 2 * Real.pi * φ 0 = 0 := by
          rw [← mul_sub, sub_right_comm, h, Int.cast_one, sub_self, mul_zero]
        simpa [h₁, sub_eq_zero] using this
    · have h₁ := (hL _).trans ((congrArg₂ _ rfl (hw' t)).trans
        (congrArg (· / _) ((congrArg H (hw' t)).trans (hHφ t))))
      generalize L (Real.log R + 2 * Real.pi * t * I) = y at h₁
      refine ⟨‖H (R * exp (2 * Real.pi * t * I))‖ / (R * Real.exp y.re), ?_⟩
      rw [← re_add_im y, exp_add] at h₁
      push_cast
      rw [mul_sub, sub_mul, exp_sub]
      field_simp at h₁ ⊢
      linear_combination h₁
  refine ⟨fun x => L (log x), ?_, fun x hx hxR => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine isAddQuotientCoveringMap_exp.toIsQuotientMap.continuous_iff.2 (L.continuous.congr ?_)
    intro z
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero z))
    change L z = L (log (exp z))
    rw [hn, hp.int_mul n z]
  · have hx0 : x ≠ 0 := norm_pos_iff.1 (hη.trans_le hx)
    have : w (log x) = log x := by
      simp only [w]
      rw [projIcc_of_mem _ ⟨?_, ?_⟩, re_add_im]
      · rw [log_re]
        exact Real.log_le_log hη hx
      · rw [log_re]
        exact Real.log_le_log (norm_pos_iff.2 hx0) hxR
    rw [hL, this, exp_log hx0, mul_div_cancel₀ _ hx0]

/-- **A function that turns once** is the identity up to a factor without zeros, as far as the real
part can see. -/
theorem exists_contDiff_re_pos (hη : 0 < η) (hηR : η < R)
    (hH : ContinuousOn H {x | η ≤ ‖x‖ ∧ ‖x‖ ≤ R}) (h0 : ∀ x, η ≤ ‖x‖ → ‖x‖ ≤ R → H x ≠ 0)
    (h1 : HasWinding (fun t => H (R * exp (2 * Real.pi * t * I))) 1 1) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ x, u x ≠ 0) ∧ u 0 = 1 ∧
      ∀ x, η ≤ ‖x‖ → ‖x‖ ≤ R → 0 < (u x * H x * conj x).re := by
  obtain ⟨M, hM, hHM⟩ := exists_eq_mul_exp_of_hasWinding hη hηR hH h0 h1
  let t (x : ℂ) : Set ℂ := if x = 0 then {0} else if ‖x‖ < η then univ else Metric.ball (M x) 1
  have ht (x : ℂ) : Convex ℝ (t x) := by
    simp only [t]
    split_ifs
    exacts [convex_singleton 0, convex_univ, convex_ball _ _]
  have ht' (x : ℂ) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    by_cases hx : x = 0
    · refine ⟨0, (continuous_norm.tendsto' x 0 (by simp [hx])).eventually_lt_const hη |>.mono ?_⟩
      intro y hy
      simp only [t, if_pos hy]
      split_ifs
      exacts [rfl, mem_univ _]
    · refine ⟨M x, ?_⟩
      have hx' := isOpen_compl_singleton.mem_nhds hx
      filter_upwards [(hM.continuousAt hx').eventually (Metric.ball_mem_nhds _ one_pos), hx']
        with y hy hy'
      rw [show t y = _ from if_neg hy']
      split_ifs
      exacts [mem_univ _, Metric.mem_ball_comm.1 hy]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℂ) ht ht'
  refine ⟨fun x => exp (-g x), (contMDiff_iff_contDiff.1 g.contMDiff).neg.cexp,
    fun x => exp_ne_zero _, ?_, fun x hx hxR => ?_⟩
  · have : g 0 = 0 := by simpa [t] using hg 0
    simp [this]
  · have h₁ : exp (-g x) * H x * conj x = (‖x‖ ^ 2 : ℝ) * exp (M x - g x) := by
      rw [hHM x hx hxR, ← normSq_eq_norm_sq, ← mul_conj, sub_eq_add_neg, exp_add]
      ring
    have h₂ : 0 < ‖x‖ := hη.trans_le hx
    have h₃ : ‖M x - g x‖ < 1 := by
      simpa [t, norm_pos_iff.1 h₂, hx.not_gt, dist_eq_norm'] using hg x
    have h₄ := abs_lt.1 ((abs_im_le_norm _).trans_lt h₃)
    have := Real.cos_pos_of_mem_Ioo (x := (M x - g x).im)
      ⟨by linarith [Real.one_le_pi_div_two], by linarith [Real.one_le_pi_div_two]⟩
    rw [h₁, re_ofReal_mul, exp_re]
    positivity

end EmbeddedContact.Ends
