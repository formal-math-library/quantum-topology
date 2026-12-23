/-
The screens of crossings after their linearising motion.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingGerm

/-!
# Screens near their affine parts

On a ball fixed before the motion, the screen of a crossing followed by the linearising motion
differs from the affine map at the centre by as little as wanted, in value relative to the distance
from the centre and in differential; on a smaller ball it is affine.

## Main results

* `FurtherProofs.Orbifold.exists_crossingLinearised`: the ball and the motion.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- **Screens near their affine parts**: the ball comes before the width of the motion. -/
theorem exists_crossingLinearised (g : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ 1 / 30 ∧ ∀ w > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧
        K ⊆ ⋃ x : RegionIndex g, ball (crossingCentre x) w ∧
        (∀ y, G 0 y = y) ∧ (∀ t, ∀ y ∉ K, G t y = y) ∧ (∀ t, Injective (G t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
          (fderiv ℝ (G t) y (0, 0, 1))) ∧
        (∀ t y, ‖G t y - y‖ ≤ e) ∧
        (∀ x : RegionIndex g, ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) ρ,
          G 1 (screenPoint x id q) = crossingCentre x + crossingLinear x q) ∧
        ∀ x : RegionIndex g, ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) R₁,
          ContDiffAt ℝ ∞ (screenPoint x id) q ∧
          ‖fderiv ℝ (fun p => G 1 (screenPoint x id p)) q - crossingLinear x‖ ≤ e ∧
          ‖G 1 (screenPoint x id q) - crossingCentre x - crossingLinear x q‖ ≤ e * ‖q‖ := by
  set M := ∑ x : RegionIndex g, ‖crossingLinear x‖
  have hM : ∀ x : RegionIndex g, ‖crossingLinear x‖ ≤ M := fun x =>
    Finset.single_le_sum (fun z _ => norm_nonneg _) (Finset.mem_univ x)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ => norm_nonneg _
  set δ := min 1 (e / 4)
  set ε := min 1 (e / (4 * (M + 1)))
  have hεe : ε ≤ e := (min_le_right _ _).trans (div_le_self he.le (by linarith))
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hev : ∀ x : RegionIndex g, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ),
      ContDiffAt ℝ ∞ (screenPoint x id) q ∧
        ‖fderiv ℝ (screenPoint x id) q - crossingLinear x‖ < δ := fun x => by
    have h0 : ContDiffAt ℝ ∞ (screenPoint x id) 0 := contDiffAt_screenPoint x (by simp)
    refine ((continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt
      (continuous_const.add (continuous_const.mul continuous_fst)).continuousAt
      (show |((0 : ℝ × ℝ × ℝ).2.1)| < 1 + outward (regionAbove x) * (0 : ℝ × ℝ × ℝ).1 by simp)
      |>.mono fun q hq => contDiffAt_screenPoint x hq).and ?_
    have hc : ContinuousAt (fun q => ‖fderiv ℝ (screenPoint x id) q - crossingLinear x‖) 0 :=
      ((h0.fderiv_right (m := 0) (by simp)).continuousAt.sub continuousAt_const).norm
    exact hc.eventually_lt_const (by simpa [(hasFDerivAt_screenPoint x).2.fderiv] using hδ)
  obtain ⟨R₀, hR₀, hball⟩ := nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 hev)
  refine ⟨min R₀ (1 / 30), lt_min hR₀ (by norm_num), min_le_right _ _, fun w hw => ?_⟩
  filter_upwards [eventually_exists_crossingGerm g hw hε]
    with ρ ⟨G, K, hG, hKc, hK, hz, hid, hi, hdet, hsmall, hfix, haff⟩
  refine ⟨G, K, hG, hKc, hK, hz, hid, hi, hdet, fun t y => (hsmall t y).1.trans hεe, haff,
    fun x q hq => ?_⟩
  have hG1 : Differentiable ℝ (G 1) :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hin : ∀ p ∈ closedBall (0 : ℝ × ℝ × ℝ) (min R₀ (1 / 30)),
      DifferentiableAt ℝ (fun p => G 1 (screenPoint x id p)) p ∧
        ‖fderiv ℝ (fun p => G 1 (screenPoint x id p)) p - crossingLinear x‖ ≤ e := fun p hp => by
    obtain ⟨hcd, hd⟩ := hball (closedBall_subset_closedBall (min_le_left _ _) hp) x
    have hf := hcd.differentiableAt (by simp)
    refine ⟨(hG1 _).comp p hf, ?_⟩
    have ec : fderiv ℝ (fun p => G 1 (screenPoint x id p)) p =
        (fderiv ℝ (G 1) (screenPoint x id p)).comp (fderiv ℝ (screenPoint x id) p) :=
      fderiv_comp p (hG1 _) hf
    rw [ec, show (fderiv ℝ (G 1) (screenPoint x id p)).comp (fderiv ℝ (screenPoint x id) p) -
        crossingLinear x = (fderiv ℝ (G 1) (screenPoint x id p) -
          ContinuousLinearMap.id ℝ _).comp (fderiv ℝ (screenPoint x id) p) +
            (fderiv ℝ (screenPoint x id) p - crossingLinear x) by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]; abel]
    have hn : ‖fderiv ℝ (screenPoint x id) p‖ ≤ M + 1 := by
      linarith [norm_le_norm_add_norm_sub' (fderiv ℝ (screenPoint x id) p) (crossingLinear x),
        hM x, min_le_left 1 (e / 4), norm_sub_rev (crossingLinear x)
          (fderiv ℝ (screenPoint x id) p)]
    refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hsmall 1 _).2 hn (norm_nonneg _) hε.le)) hd.le).trans ?_)
    have h1 : ε * (M + 1) ≤ e / 4 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
      field_simp
    linarith [min_le_right 1 (e / 4)]
  refine ⟨(hball (closedBall_subset_closedBall (min_le_left _ _) hq) x).1, (hin q hq).2, ?_⟩
  have h := (convex_closedBall (0 : ℝ × ℝ × ℝ) _).norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp => (hin p hp).1) (fun p hp => (hin p hp).2)
    (mem_closedBall_self (lt_min hR₀ (by norm_num)).le) hq
  simpa [(hasFDerivAt_screenPoint x).1, hfix] using h

end FurtherProofs.Orbifold

end
