/-
A strand over the values of its level, and extensions of a difference that keep its sign.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Swept
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Levels
import Canon.Lemmas.Tangle.MorsePieces.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A strand over its level

Near a parameter at which the level rises, a strand is a smooth curve of the level; a smooth
function with a positive slope at a zero is continued from near it with the sign of the identity.

## Main results

* `FloerLinks.Sweep.exists_strand`: the strand over the level.
* `FloerLinks.Sweep.exists_signedExtension`: extensions with the sign of the identity.
-/

noncomputable section

open Knot Set Filter
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A differentiable curve stays near a point at most in proportion to the time. -/
theorem exists_linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    {z : E} (hF : DifferentiableAt ℝ F 0) (hz : F 0 = z) :
    ∃ C u₀, 0 ≤ C ∧ 0 < u₀ ∧ ∀ u, |u| ≤ u₀ → ‖F u - z‖ ≤ C * |u| := by
  obtain ⟨C, hC, hbound⟩ := hF.isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hbound.bound
  refine ⟨C, δ / 2, hC.le, half_pos hδ, fun u hu => ?_⟩
  simpa [hz] using hball (show dist u 0 < δ by rw [Real.dist_eq, sub_zero]; linarith)

/-- **A strand over its level.** Near a parameter at which the level rises the strand is a smooth
curve `γ` of the level. -/
theorem exists_strand {n : ℕ} (M : Link (𝓡 3) Space n) {c σ : ℝ} {j : Fin n} {θ : ℝ}
    (hd : 0 < deriv (level M c σ j) θ) :
    ∃ (γ : ℝ → Space) (w : ℝ), ContDiff ℝ ∞ γ ∧ 0 < w ∧ γ 0 = M j θ ∧
      deriv (level M c σ j) θ • deriv γ 0 = deriv (M j) θ ∧
      ∀ x ∈ Icc (θ - w) (θ + w), 0 < deriv (level M c σ j) x ∧
        γ (level M c σ j x - level M c σ j θ) = M j x := by
  obtain ⟨τ, p, q, δ, hτ, -, hpθ, hθq, -, hδ, hτθ, hinv, hlev, -, -⟩ :=
    MorsePieces.exists_localInverse_slab (contDiff_level M c σ j) hd.ne' one_pos
  set t₀ := level M c σ j θ with ht₀
  have hτd : HasDerivAt τ (deriv (level M c σ j) θ)⁻¹ t₀ := by
    have h := (hlev t₀ (by simpa using hδ)).2.2
    rwa [hτθ] at h
  refine ⟨fun u => M j (τ (t₀ + u)), min (θ - p) (q - θ), (M.contDiff j).comp
    (hτ.comp (contDiff_const.add contDiff_id)), lt_min (by linarith) (by linarith),
    by simp [hτθ], ?_, fun x hx => ?_⟩
  · have h₁ : HasDerivAt (fun u => t₀ + u) 1 0 := (hasDerivAt_id 0).const_add t₀
    have h₂ : HasDerivAt (fun u => τ (t₀ + u)) (deriv (level M c σ j) θ)⁻¹ 0 := by
      have h := hτd.comp_of_eq 0 h₁ (add_zero t₀).symm
      rw [mul_one] at h
      exact h
    have h₃ := ((M.contDiff j).differentiable (by simp) θ).hasDerivAt.scomp_of_eq 0 h₂
      (by simp [hτθ])
    rw [show deriv (fun u => M j (τ (t₀ + u))) 0 = _ from h₃.deriv, smul_smul,
      mul_inv_cancel₀ hd.ne', one_smul]
  · have hx' : x ∈ Icc p q := ⟨by linarith [hx.1, min_le_left (θ - p) (q - θ)],
      by linarith [hx.2, min_le_right (θ - p) (q - θ)]⟩
    exact ⟨(pos_iff_pos_of_mul_pos (hinv x hx').2).1 hd, by simp [(hinv x hx').1]⟩

/-- **Extensions with the sign of the identity.** A smooth function that vanishes at `0` with a
positive slope agrees near `0` with one that is negative before and positive after it. -/
theorem exists_signedExtension {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0)
    (hd : 0 < deriv F 0) :
    ∃ (E : ℝ → ℝ) (u₂ : ℝ), ContDiff ℝ ∞ E ∧ 0 < u₂ ∧ (∀ u, |u| ≤ u₂ → E u = F u) ∧
      (∀ u < 0, E u < 0) ∧ (∀ u, 0 < u → 0 < E u) ∧ 0 < deriv E 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((hF.continuous_deriv (by simp)).tendsto 0).eventually_const_lt hd)
  have hmono : StrictMonoOn F (Icc (-(δ / 2)) (δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuous.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  let η : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  have hout : ∀ u, δ / 2 ≤ |u| → η u = 0 := fun u hu =>
    η.zero_of_le_dist (by simpa [η] using hu)
  have heq : ∀ u, |u| ≤ δ / 4 → η u * F u + (1 - η u) * u = F u := fun u hu => by
    rw [η.one_of_mem_closedBall (by simpa [η] using hu)]
    ring
  have hev : (fun u => η u * F u + (1 - η u) * u) =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < δ / 4 by linarith)] with u hu
    exact heq u (by simpa using hu)
  have hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1 := fun _ => ⟨η.nonneg, η.le_one⟩
  refine ⟨fun u => η u * F u + (1 - η u) * u, δ / 4,
    (η.contDiff.mul hF).add ((contDiff_const.sub η.contDiff).mul contDiff_id), by linarith, heq,
    fun u hu => ?_, fun u hu => ?_, by rwa [hev.deriv_eq]⟩
  · rcases le_or_gt (δ / 2) |u| with h | h
    · simpa [hout u h] using hu
    · have hFu : F u < 0 := h₀ ▸ hmono ⟨by linarith [(abs_lt.1 h).1], by linarith⟩
        ⟨by linarith, by linarith⟩ hu
      show η u * F u + (1 - η u) * u < 0
      rcases eq_or_lt_of_le (hη u).1 with e | e
      · rw [← e]; linarith
      · nlinarith [(hη u).2, mul_neg_of_pos_of_neg e hFu]
  · rcases le_or_gt (δ / 2) |u| with h | h
    · simpa [hout u h] using hu
    · have hFu : 0 < F u := h₀ ▸ hmono ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith [(abs_lt.1 h).2]⟩ hu
      show 0 < η u * F u + (1 - η u) * u
      rcases eq_or_lt_of_le (hη u).1 with e | e
      · rw [← e]; linarith
      · nlinarith [(hη u).2, mul_pos e hFu]

end FloerLinks.Sweep

end
