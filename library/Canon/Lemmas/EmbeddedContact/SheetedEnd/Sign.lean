/-
Holomorphic curves meet the fibres of a fibred chart positively.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.BaseStructure
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartMap
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Intersections with the fibres of a chart

## Main result

* `EmbeddedContact.Ends.IsFibredChart.intersectionSign_eq_one`
-/

open Complex Function FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- **Holomorphic curves meet the fibres** of a fibred chart with the sign one. -/
theorem IsFibredChart.intersectionSign_eq_one (hΦ : IsFibredChart α X σ C K Φ)
    (hX : IsTamedStructure α X) {r : ℝ} (hr : r ≠ 0) {f : ℂ → ℝ × ℝ × ℂ} {ζ w : ℂ}
    (hf : DifferentiableAt ℝ f ζ) (h1 : ‖(f ζ).2.2‖ < 1) (hw : r * w = (f ζ).2.2)
    (hJ : fderiv ℝ f ζ I = K (f ζ).2 (fderiv ℝ f ζ 1))
    (h0 : ((fderiv ℝ f ζ 1).1, (fderiv ℝ f ζ 1).2.1) ≠ 0) :
    intersectionSign α (fun ζ => Φ (f ζ)) (fun z => Φ ((f ζ).1, (f ζ).2.1, r * z)) ζ w = 1 := by
  let F (z : ℂ) : ℝ × ℝ × ℂ := ((f ζ).1, (f ζ).2.1, r * z)
  have hF : HasFDerivAt F ((0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℝ).prod
      ((r : ℂ) • ContinuousLinearMap.id ℝ ℂ))) w :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((hasFDerivAt_id w).const_mul (r : ℂ)))
  have hFw : F w = f ζ := by simp only [F, hw]
  let A := chartDeriv Φ (f ζ)
  have hA : Injective A := hΦ.injective_chartDeriv _ h1
  have hAK (v : ℝ × ℝ × ℂ) : A (K (f ζ).2 v) = X (Φ (f ζ)).2 (A v) :=
    DFunLike.congr_fun (hΦ.chartDeriv_comp _ h1) v
  have h2 : K (f ζ).2 (0, 0, (r : ℂ)) = (0, 0, (r : ℂ) * I) := by
    rw [hΦ.apply_fibre, mul_comm]
  have h3 : 0 < volume α (Φ (f ζ)).2 ![A (fderiv ℝ f ζ 1), A (fderiv ℝ f ζ I),
      A (0, 0, (r : ℂ)), A (0, 0, (r : ℂ) * I)] := by
    rw [hJ, hAK, ← h2, hAK]
    refine hX.volume_pos _ (fun h => h0 ?_) fun a b h => ?_
    · simp [hA (h.trans (map_zero A).symm)]
    · have h5 : ((0, 0, (r : ℂ)) : ℝ × ℝ × ℂ) =
          a • fderiv ℝ f ζ 1 + b • K (f ζ).2 (fderiv ℝ f ζ 1) :=
        hA (by rw [h, map_add, map_smul, map_smul, hAK])
      set v : ℂ := (fderiv ℝ f ζ 1).1 + (fderiv ℝ f ζ 1).2.1 * I
      have hv : v ≠ 0 := fun hv => h0 <| Prod.ext (by simpa [v] using congrArg Complex.re hv)
        (by simpa [v] using congrArg Complex.im hv)
      have h6 : a • v + b • baseStructure K (f ζ).2 v = 0 := by
        rw [← hΦ.base_eq]
        apply Complex.ext
        · simpa [v] using (congrArg (·.1) h5).symm
        · simpa [v] using (congrArg (·.2.1) h5).symm
      have h7 : (a ^ 2 + b ^ 2) • v = 0 := by
        have h8 := congrArg (fun w => a • w - b • baseStructure K (f ζ).2 w) h6
        simp only [map_add, map_smul, hΦ.baseStructure_apply_apply, map_zero, smul_zero,
          sub_zero] at h8
        rw [← h8]
        module
      have h8 := (smul_eq_zero.1 h7).resolve_right hv
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [ha, hb, hr] at h5
  rw [intersectionSign, hΦ.pairDeriv_comp hf, hΦ.pairDeriv_comp hf,
    show (fun z => Φ ((f ζ).1, (f ζ).2.1, r * z)) = fun z => Φ (F z) from rfl,
    hΦ.pairDeriv_comp hF.differentiableAt, hΦ.pairDeriv_comp hF.differentiableAt, hF.fderiv, hFw]
  have h4 := sign_pos h3
  simpa [A] using congrArg (fun s : SignType => (s : ℤ)) h4

end EmbeddedContact.Ends
