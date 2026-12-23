/-
Harmonic functions on a disc.
-/
import Canon.Lemmas.BareCurves.Sheets.GreenBound
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Harmonic functions on a disc

The derivatives of a bounded harmonic function are bounded inside of the disc.

## Main result

* `BareCurves.Sheets.exists_forall_norm_iteratedFDeriv_le`: bounds for all derivatives.
-/

open Metric Real Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {h : ℂ → ℝ} {r : ℝ} {z : ℂ}

/-- A continuous function that is equal to its means is the Poisson integral of its boundary
values. -/
theorem eq_poisson (hc : ContinuousOn h (closedBall 0 r))
    (hs : ∀ y ∈ ball (0 : ℂ) r, IsSubmeanAt h y ∧ IsSubmeanAt (fun x => -h x) y)
    (hz : z ∈ closedBall 0 r) : h z = poisson h r z := by
  have h1 := hc.mono sphere_subset_closedBall
  refine (le_poisson h1 hc (fun _ _ => le_rfl) (fun y hy _ => (hs y hy).1) hz).antisymm ?_
  have h2 := le_poisson h1.neg hc.neg (fun _ _ => le_rfl) (fun y hy _ => (hs y hy).2) hz
  have h3 := poisson_add (z := z) h1 h1.neg
  have h4 : h + -h = fun _ => (0 : ℝ) := add_neg_cancel h
  rw [h4, poisson_const] at h3
  rw [Pi.neg_apply] at h2
  linarith

/-- Cauchy's estimates for the real derivatives of a holomorphic function. -/
theorem norm_iteratedFDeriv_le {G : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (ball z ρ)) (hM : ∀ y ∈ ball z ρ, ‖G y‖ ≤ M) {t : ℝ} (ht : 0 < t)
    (htρ : t < ρ) (n : ℕ) : ‖iteratedFDeriv ℝ n G z‖ ≤ n.factorial * M / t ^ n := by
  have h1 : ContDiffAt ℂ n G z := (hG.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds z hρ)
  rw [← h1.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ht
    (DifferentiableOn.diffContOnCl (hG.mono ?_)) fun c hc => hM c ?_
  · exact closure_ball_subset_closedBall.trans (closedBall_subset_ball htρ)
  · exact closedBall_subset_ball htρ (sphere_subset_closedBall hc)

/-- All derivatives of a bounded harmonic function are bounded inside of the disc, also after a
smooth function. -/
theorem exists_forall_norm_iteratedFDeriv_le {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {ρ B : ℝ}
    (hρ : 0 < ρ) (n : ℕ) :
    ∃ C, ∀ h : ℂ → ℝ, ContinuousOn h (closedBall 0 ρ) →
      (∀ y ∈ ball (0 : ℂ) ρ, IsSubmeanAt h y ∧ IsSubmeanAt (fun x => -h x) y) →
      (∀ y ∈ closedBall (0 : ℂ) ρ, 1 ≤ h y ∧ h y ≤ B) → ContDiffOn ℝ ∞ h (ball 0 ρ) ∧
        ∀ z ∈ ball (0 : ℂ) (ρ / 2), ‖iteratedFDeriv ℝ n (fun z => g (h z)) z‖ ≤ C := by
  -- the function is the logarithm of the absolute value of a holomorphic one
  let Φ : ℂ → ℝ := fun w => g (Real.log ‖w‖)
  let U : Set ℂ := {w | 1 < ‖w‖}
  let K : Set ℂ := closedBall 0 (Real.exp B) \ ball 0 (Real.exp 1)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hK : IsCompact K := (isCompact_closedBall 0 _).diff isOpen_ball
  have hKU : K ⊆ U := fun w hw => by
    have h1 : Real.exp 1 ≤ ‖w‖ := by simpa using hw.2
    exact (Real.one_lt_exp_iff.2 one_pos).trans_le h1
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    refine hg.comp (fun w hw => ?_) fun w hw => Real.log_pos hw
    have h1 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
    exact ((contDiffAt_norm ℝ h1).log (norm_ne_zero_iff.2 h1)).contDiffWithinAt
  have hb (i : ℕ) : ∃ M, ∀ w ∈ K, ‖iteratedFDerivWithin ℝ i Φ U w‖ ≤ M :=
    hK.exists_bound_of_continuousOn ((hΦ.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU)
  choose M hM using hb
  let C := ∑ i ∈ Finset.range (n + 1), |M i|
  let D := n.factorial * Real.exp B * (4 / ρ)
  refine ⟨n.factorial * C * D ^ n, fun h hc hs hB => ?_⟩
  obtain ⟨F, hF, hF'⟩ := exists_analyticOnNhd_poisson (hc.mono sphere_subset_closedBall)
  have hre {y : ℂ} (hy : y ∈ ball (0 : ℂ) ρ) : h y = (F y).re := by
    rw [← hF' y hy]
    exact eq_poisson hc hs (ball_subset_closedBall hy)
  have hG : DifferentiableOn ℂ (fun y => Complex.exp (F y)) (ball 0 ρ) :=
    hF.differentiableOn.cexp
  have hnorm {y : ℂ} (hy : y ∈ ball (0 : ℂ) ρ) : ‖Complex.exp (F y)‖ = Real.exp (h y) := by
    rw [Complex.norm_exp, hre hy]
  have hGK : MapsTo (fun y => Complex.exp (F y)) (ball 0 ρ) K := fun y hy => by
    have h1 := hB y (ball_subset_closedBall hy)
    refine ⟨?_, fun h2 => ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm hy]
      exact Real.exp_le_exp.2 h1.2
    · rw [mem_ball_zero_iff, hnorm hy] at h2
      exact absurd h1.1 (not_le.2 (Real.exp_lt_exp.1 h2))
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ F (ball 0 ρ) :=
      (hF.differentiableOn.contDiffOn isOpen_ball).restrict_scalars ℝ
    exact (Complex.reCLM.contDiff.comp_contDiffOn h1).congr fun y hy => hre hy
  · have hz' : z ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) hz
    have h0 := hB 0 (mem_closedBall_self hρ.le)
    have h1 : 1 ≤ B := h0.1.trans h0.2
    have h2 : ∀ y ∈ ball (0 : ℂ) ρ, g (h y) = (Φ ∘ fun y => Complex.exp (F y)) y := fun y hy => by
      simp only [Function.comp_apply, Φ, hnorm hy, Real.log_exp]
    rw [← iteratedFDerivWithin_of_isOpen n isOpen_ball hz',
      iteratedFDerivWithin_congr h2 hz']
    refine norm_iteratedFDerivWithin_comp_le (N := ∞) hΦ
      ((hG.contDiffOn isOpen_ball).restrict_scalars ℝ) (by exact_mod_cast le_top) hU.uniqueDiffOn
      isOpen_ball.uniqueDiffOn (hGK.mono_right hKU) hz' (fun i hi => ?_) fun i hi hin => ?_
    · refine (hM i _ (hGK hz')).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 hi)
    · rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hz']
      have h3 : ball z (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball' (by
        have := mem_ball.1 hz
        linarith)
      refine (norm_iteratedFDeriv_le (half_pos hρ) (hG.mono h3) (M := Real.exp B)
        (fun y hy => by simpa using (hGK (h3 hy)).1) (t := ρ / 4) (by positivity) (by linarith)
        i).trans ?_
      have h4 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
      have h5 : (1 : ℝ) ≤ n.factorial * Real.exp B :=
        one_le_mul_of_one_le_of_one_le h4 (Real.one_le_exp (by linarith))
      have h6 : (i.factorial : ℝ) * Real.exp B ≤ (n.factorial * Real.exp B) ^ i := by
        refine le_trans ?_ (le_self_pow₀ h5 (by lia))
        gcongr
      calc i.factorial * Real.exp B / (ρ / 4) ^ i = i.factorial * Real.exp B * (4 / ρ) ^ i := by
            rw [div_eq_mul_inv, ← inv_pow, inv_div]
        _ ≤ (n.factorial * Real.exp B) ^ i * (4 / ρ) ^ i := by gcongr
        _ = D ^ i := (mul_pow _ _ i).symm

end BareCurves.Sheets
