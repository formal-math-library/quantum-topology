/-
Disjoint discs in the plane are made round by a diffeomorphism.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Position

/-!
# Disjoint discs are made round

Disjoint discs in the plane are carried onto round discs by a diffeomorphism that moves only points
of slightly larger discs.

## Main results

* `Checks.BoxTangle.linearise`.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

namespace Checks.BoxTangle

variable {ι : Type*} [Finite ι]

/-- Disjoint discs in the plane are carried onto round discs by a diffeomorphism that is a
similarity in their charts. -/
theorem linearise {ψ : ι → ℂ ≃ₜ ℂ} (hψ : ∀ i, IsOrientedDiffeo (ψ i))
    (hd : Pairwise fun i j => Disjoint (ψ i '' closedBall 0 3) (ψ j '' closedBall 0 3)) :
    ∃ (φ : ℂ ≃ₜ ℂ) (v : ι → ℂ) (ρ : ι → ℝ), IsOrientedDiffeo φ ∧
      (∀ z, (∀ i, z ∉ ψ i '' closedBall 0 3) → φ z = z) ∧
      ∀ i, 0 < ρ i ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → φ (ψ i z) = v i + ρ i * z := by
  -- near the centres the charts become translations
  have hg (i : ι) : ∃ θ : ℂ ≃ₜ ℂ, IsOrientedDiffeo θ ∧ (∀ z, 3 ≤ ‖z‖ → θ z = z) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ψ i (θ w) = ψ i 0 + w := by
    have hs := (isOrientedDiffeo_iff.1 (hψ i)).symm
    have hv : ContDiff ℝ ∞ fun w => (ψ i).symm (ψ i 0 + w) :=
      hs.contDiff.comp (contDiff_const.add contDiff_id)
    obtain ⟨R, hR, hRe⟩ := FloerAnalysis.MOV.exists_supportedFamily_germ_ball (c := 0) (r := 3)
      (by norm_num) (ψ := fun w => (ψ i).symm (ψ i 0 + w))
      (Eventually.of_forall fun _ => hv.contDiffAt) (by
        rw [fderiv_comp_add_left]
        exact hs.det_pos _) (by simp)
    obtain ⟨θ, hθ, hθR⟩ := exists_isOrientedDiffeo_of_bijective (hR.contDiff 1) (hR.bijective 1)
      (hR.det_fderiv_pos 1)
    refine ⟨θ, hθ, fun z hz => ?_, hRe.mono fun w hw => ?_⟩
    · rw [hθR, hR.eq_of_notMem 1 (by simpa using hz)]
    · rw [hθR, ← zero_add w, hw, (ψ i).apply_symm_apply, zero_add]
  choose θ hθ hθ3 hθe using hg
  obtain ⟨δ, hδ, hδθ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hθe)
  -- the discs are shrunk
  obtain ⟨l, hl, hl3, hlδ⟩ : ∃ l : ℝ, 0 < l ∧ l * 2 < 3 ∧ l * 2 < δ :=
    ⟨min 1 (δ / 3), by positivity, by linarith [min_le_left 1 (δ / 3)], by
      linarith [min_le_right 1 (δ / 3)]⟩
  obtain ⟨h, hh, hhl, hh3, -⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0 hl
    (ρ := 2) (R := 3) (by norm_num) (by norm_num) hl3
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hhl hh3
  obtain ⟨φ, hφ, hφψ, hφ3⟩ := exists_inCharts hψ hd (h := fun i => h.trans (θ i))
    (fun i => isOrientedDiffeo_iff.2 (hh.trans (isOrientedDiffeo_iff.1 (hθ i))))
    fun i z hz => by rw [h.trans_apply, hh3 z hz.le, hθ3 i z hz.le]
  refine ⟨φ, fun i => ψ i 0, fun _ => l, hφ, hφ3, fun i => ⟨hl, fun z hz => ?_⟩⟩
  rw [hφψ i z (by linarith), h.trans_apply, hhl z hz, Complex.real_smul]
  refine hδθ ?_ i
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  exact (mul_le_mul_of_nonneg_left hz hl.le).trans_lt hlδ

end Checks.BoxTangle
