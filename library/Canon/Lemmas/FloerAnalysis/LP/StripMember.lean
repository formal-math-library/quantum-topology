/-
The a priori estimate for Sobolev sections of the strip with real boundary values.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneWeakEstimate
import Canon.Lemmas.FloerAnalysis.LP.StripLocal

/-!
# The a priori estimate with real boundary values

For `2 ≤ p < ∞` the hypotheses of the strip estimates hold for maps into `ℂ^d` that are real on
the two edges.

## Main results

* `FloerAnalysis.LP.exists_eLpNorm_realStrip_le`: the estimate on the Sobolev space of the strip
  with real boundary values.
* `FloerAnalysis.LP.exists_eLpNorm_realWindow_le`: its local form on windows.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis.LP

/-- **The a priori estimate with real boundary values**: for `J` within `ε` of `i` and `A`
bounded by `a`, a member is bounded in `W^{1,p}` by its image under `∂ₛ + J ∂ₜ + A` and itself. -/
theorem exists_eLpNorm_realStrip_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ ε > 0, ∃ K : ℝ≥0, ∀ (J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContinuousOn J (Icc 0 1 ×ˢ univ) → ContinuousOn A (Icc 0 1 ×ˢ univ) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, ∀ v, ‖J x v - Complex.I • v‖ ≤ ε * ‖v‖) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, ‖A x‖ ≤ a) →
      ∀ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
      eLpNorm ξ p (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun x => (ξ x).2.1 + J x (ξ x).2.2 + A x (ξ x).1) p
            (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm (fun x => (ξ x).1) p (volume.restrict (Icc 0 1 ×ˢ univ))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakPartials_halfPlane_le hp hp' d
  refine stripBoundarySpace_estimate hC (N := fun _ _ => ContinuousLinearMap.id ℝ _)
    (M := fun _ _ => ContinuousLinearMap.id ℝ _) (b := 1) (fun _ => contDiff_const)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨ContinuousLinearMap.norm_id_le, by simp, ContinuousLinearMap.norm_id_le⟩)
    (fun _ _ h => h) (fun _ _ h => h) ha

/-- **The local estimate with real boundary values**: on `[0, 1] × [T, T + 1]` the partial
derivatives are bounded by the operator and the map on `[0, 1] × [T - 1, T + 2]`. -/
theorem exists_eLpNorm_realWindow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ ε > 0, ∃ K : ℝ≥0, ∀ (T : ℝ) (J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (u us ut : ℝ × ℝ → Fin d → ℂ),
      ContinuousOn J (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      ContinuousOn A (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (T - 1) (T + 2), ∀ v,
        ‖J x v - Complex.I • v‖ ≤ ε * ‖v‖) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (T - 1) (T + 2), ‖A x‖ ≤ a) →
      ContinuousOn u (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      MemLp us p (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) →
      MemLp ut p (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) →
      HasWeakPartial (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) (1, 0) u us →
      HasWeakPartial (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) (0, 1) u ut →
      (∀ t ∈ Icc (T - 1) (T + 2), u (0, t) ∈ CR.realSubspace d ∧ u (1, t) ∈ CR.realSubspace d) →
      eLpNorm (fun x => (us x, ut x)) p (volume.restrict (Icc 0 1 ×ˢ Icc T (T + 1))) ≤
        K * (eLpNorm (fun x => us x + J x (ut x) + A x (u x)) p
            (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) +
          eLpNorm u p (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakPartials_halfPlane_le hp hp' d
  refine strip_estimate_window (R := {v : Fin d → ℂ | ∀ k, (v k).im = 0}) (by simp)
    (fun r v hv => (CR.realSubspace d).smul_mem r hv) Fact.out hC
    (N := fun _ _ => ContinuousLinearMap.id ℝ _) (M := fun _ _ => ContinuousLinearMap.id ℝ _)
    (b := 1) (fun _ => contDiff_const) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨ContinuousLinearMap.norm_id_le, by simp, ContinuousLinearMap.norm_id_le⟩) ha

end FloerAnalysis.LP
