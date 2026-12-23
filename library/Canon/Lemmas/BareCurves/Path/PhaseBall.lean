/-
A definite area near a point of the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.Path.BallArea
import Canon.Lemmas.BareCurves.Phase

/-!
# A definite area near a point of the cotangent bundle

For a function `G` the one-form `dG - x dy` is a primitive of the form `dy ∧ dx`.  It vanishes on
the zero section for `G = x y`, and on a shifted conormal for other functions that are affine in
`y`.

## Main definition and result

* `BareCurves.phaseScale t`: the map `(x, y) ↦ (t x, t⁻¹ y)`.
* `BareCurves.exists_forall_mul_sq_le_phase`: curves have a definite area near a point.
-/

open KnotContact Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The map `(x, y) ↦ (t x, t⁻¹ y)`. -/
def phaseScale (t : ℝ) : Phase →L[ℝ] Phase :=
  (t • ContinuousLinearMap.fst ℝ Space Space).prod (t⁻¹ • ContinuousLinearMap.snd ℝ Space Space)

theorem phaseScale_inv_phaseScale {t : ℝ} (ht : t ≠ 0) (v : Phase) :
    phaseScale t⁻¹ (phaseScale t v) = v :=
  Prod.ext (inv_smul_smul₀ ht v.1) (inv_smul_smul₀ (inv_ne_zero ht) v.2)

theorem phaseScale_phaseScale_inv {t : ℝ} (ht : t ≠ 0) (v : Phase) :
    phaseScale t (phaseScale t⁻¹ v) = v := by
  simpa using phaseScale_inv_phaseScale (inv_ne_zero ht) v

/-- The primitive `dG - x dy`, in the coordinates `(t x, t⁻¹ y)`. -/
theorem exists_phasePrimitive {G : Phase → ℝ} (hG : ContDiff ℝ ∞ G) {t : ℝ} (ht : t ≠ 0) :
    ∃ H : Phase → Phase →L[ℝ] ℝ, ContDiff ℝ ∞ H ∧
      (∀ q v, H (phaseScale t q) v =
        fderiv ℝ G q (phaseScale t⁻¹ v) - ⟪q.1, (phaseScale t⁻¹ v).2⟫) ∧
      ∀ q v w, fderiv ℝ H (phaseScale t q) (phaseScale t v) (phaseScale t w) =
        fderiv ℝ (fderiv ℝ G) q v w - ⟪v.1, w.2⟫ := by
  let S : Phase →L[ℝ] Phase := phaseScale t⁻¹
  let T : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (.fst ℝ Space Space) (.snd ℝ Space Space)
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ fun q => fderiv ℝ G q - T q := hG'.sub T.contDiff
  let P : (Phase →L[ℝ] ℝ) →L[ℝ] Phase →L[ℝ] ℝ := ContinuousLinearMap.precomp ℝ S
  refine ⟨fun z => P (fderiv ℝ G (S z) - T (S z)), P.contDiff.comp (hF.comp S.contDiff),
    fun q v => ?_, fun q v w => ?_⟩
  · have h1 : S (phaseScale t q) = q := phaseScale_inv_phaseScale ht q
    simp only [h1]
    rfl
  · have h1 (q) : S (phaseScale t q) = q := phaseScale_inv_phaseScale ht q
    have h2 : HasFDerivAt (fun q => fderiv ℝ G q - T q) (fderiv ℝ (fderiv ℝ G) q - T)
        (S (phaseScale t q)) := by
      rw [h1]
      exact (hG'.differentiable (by simp) q).hasFDerivAt.sub T.hasFDerivAt
    have h3 := (P.hasFDerivAt.comp _ (h2.comp _ S.hasFDerivAt)).fderiv
    refine (congrArg (fun l : Phase →L[ℝ] Phase →L[ℝ] ℝ => l (phaseScale t v) (phaseScale t w))
      h3).trans ?_
    show (fderiv ℝ (fderiv ℝ G) q - T) (S (phaseScale t v)) (S (phaseScale t w)) = _
    rw [h1, h1]
    rfl

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A definite area near a point**, in coordinates `ψ` of the cotangent bundle of three-space: the
function `G` gives a primitive of the form that vanishes on `L`. -/
theorem exists_forall_mul_sq_le_phase {C : ℝ} (hC : 0 < C) : ∃ c > 0,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (u : BareMap L) (O : Set X) (ψ : X → Phase)
    (G : Phase → ℝ) (t r : ℝ) (p : u.carrier), 0 < t → 0 < r → IsOpen O → u.toFun p ∈ O →
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ ψ O → InjOn ψ O →
    (∀ x ∈ O, ‖phaseScale t (ψ x - ψ (u.toFun p))‖ < 2 * r) →
    IsClosed {x | x ∈ O ∧ ‖phaseScale t (ψ x - ψ (u.toFun p))‖ ≤ r} →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun → (∀ q, 0 ≤ areaDensity σ u q) →
    (∀ q, u.toFun q ∈ O → ∀ v w, v = partialDeriv (ψ ∘ u.toFun) 0 q →
      w = partialDeriv (ψ ∘ u.toFun) 1 q →
        ‖phaseScale t v‖ ^ 2 + ‖phaseScale t w‖ ^ 2 ≤ C * phaseForm ![w, v] ∧
          phaseForm ![w, v] ≤ C * areaDensity σ u q) →
    ContDiff ℝ ∞ G →
    (∀ q, ‖phaseScale t (q - ψ (u.toFun p))‖ < 2 * r → ∀ v w,
      |fderiv ℝ (fderiv ℝ G) q v w| ≤ C * ‖phaseScale t v‖ * ‖phaseScale t w‖) →
    (∀ x ∈ O, x ∈ L → ∀ v, fderiv ℝ G (ψ x) v = ⟪(ψ x).1, v.2⟫) → c * r ^ 2 ≤ area u σ := by
  obtain ⟨c, hc, h⟩ := exists_forall_mul_sq_le_area E X Phase (C + 1)
  refine ⟨c, hc, fun σ L u O ψ G t r p ht hr hO hp hψ hi hOr hcl hu hσ ha hG hG2 hL => ?_⟩
  obtain ⟨H, hH, hH1, hH2⟩ := exists_phasePrimitive hG ht.ne'
  let φ : X → Phase := fun x => phaseScale t (ψ x)
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ φ O :=
    (phaseScale t).contDiff.contMDiff.comp_contMDiffOn hψ
  have hφ' (x) : φ x - φ (u.toFun p) = phaseScale t (ψ x - ψ (u.toFun p)) := (map_sub _ _ _).symm
  have hS (v) : phaseScale t (phaseScale t⁻¹ v) = v := phaseScale_phaseScale_inv ht.ne' v
  refine h σ L u O φ (H ∘ φ) r p hr hO hp hφ (hH.contMDiff.comp_contMDiffOn hφ)
    (fun x hx y hy hxy => hi hx hy ?_) (by simpa only [hφ'] using hcl) hu hσ (fun q hq => ?_)
    (fun x hx y hy => ?_) fun x hx hxL => ?_
  · rw [← phaseScale_inv_phaseScale ht.ne' (ψ x), ← phaseScale_inv_phaseScale ht.ne' (ψ y)]
    exact congrArg _ hxy
  · have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Phase) (ψ ∘ u.toFun) q :=
      ((hψ.contMDiffAt (hO.mem_nhds hq)).comp q hu.contMDiffAt).mdifferentiableAt (by simp)
    have h1 (j) : partialDeriv (φ ∘ u.toFun) j q = phaseScale t (partialDeriv (ψ ∘ u.toFun) j q) :=
      DFunLike.congr_fun ((phaseScale t).hasFDerivAt.hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv _
    have h2 (j) : partialDeriv ((H ∘ φ) ∘ u.toFun) j q =
        fderiv ℝ H (φ (u.toFun q)) (phaseScale t (partialDeriv (ψ ∘ u.toFun) j q)) :=
      DFunLike.congr_fun ((((hH.differentiable (by simp) _).hasFDerivAt.comp _
        (phaseScale t).hasFDerivAt).hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv) _
    obtain ⟨h3, h4⟩ := ha q hq _ _ rfl rfl
    have h5 := (hG.contDiffAt (x := ψ (u.toFun q))).isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField.trans_le ENat.LEInfty.out)
      (partialDeriv (ψ ∘ u.toFun) 1 q) (partialDeriv (ψ ∘ u.toFun) 0 q)
    have h6 : partialDeriv ((H ∘ φ) ∘ u.toFun) 1 q (partialDeriv (φ ∘ u.toFun) 0 q) -
        partialDeriv ((H ∘ φ) ∘ u.toFun) 0 q (partialDeriv (φ ∘ u.toFun) 1 q) =
          phaseForm ![partialDeriv (ψ ∘ u.toFun) 1 q, partialDeriv (ψ ∘ u.toFun) 0 q] := by
      rw [h2, h2, h1, h1, hH2, hH2, h5, phaseForm_apply, liouvillePairing,
        real_inner_comm (partialDeriv (ψ ∘ u.toFun) 0 q).1, real_inner_comm]
      ring
    show ‖partialDeriv (φ ∘ u.toFun) 0 q‖ ^ 2 + ‖partialDeriv (φ ∘ u.toFun) 1 q‖ ^ 2 ≤ (C + 1) *
      (partialDeriv ((H ∘ φ) ∘ u.toFun) 1 q (partialDeriv (φ ∘ u.toFun) 0 q) -
        partialDeriv ((H ∘ φ) ∘ u.toFun) 0 q (partialDeriv (φ ∘ u.toFun) 1 q)) ∧ _
    rw [h6, h1, h1]
    have h7 := nonneg_of_mul_nonneg_right (le_trans (by positivity) h3) hC
    exact ⟨h3.trans (by linarith), h4.trans (by linarith [hσ q])⟩
  · have h1 (z) (hz : z ∈ ball (φ (u.toFun p)) (2 * r)) : ‖fderiv ℝ H z‖ ≤ C + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
      have h2 := hH2 (phaseScale t⁻¹ z) (phaseScale t⁻¹ v) (phaseScale t⁻¹ w)
      have h3 := hG2 (phaseScale t⁻¹ z) (by
        rw [map_sub, hS]
        exact mem_ball_iff_norm.1 hz) (phaseScale t⁻¹ v) (phaseScale t⁻¹ w)
      rw [hS, hS, hS] at h2
      rw [hS, hS] at h3
      have h4 : ⟪(phaseScale t⁻¹ v).1, (phaseScale t⁻¹ w).2⟫ = ⟪v.1, w.2⟫ := by
        show ⟪t⁻¹ • v.1, t⁻¹⁻¹ • w.2⟫ = _
        rw [inner_smul_left, inner_smul_right, inv_inv]
        simp [ht.ne']
      have h5 : |⟪v.1, w.2⟫| ≤ ‖v‖ * ‖w‖ := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_fst_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
      rw [h2, h4, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    exact (convex_ball (φ (u.toFun p)) (2 * r)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable (by simp) z) h1 (mem_ball_iff_norm.2 (hφ' y ▸ hOr y hy))
      (mem_ball_iff_norm.2 (hφ' x ▸ hOr x hx))
  · refine ContinuousLinearMap.ext fun v => (hH1 (ψ x) v).trans ?_
    rw [hL x hx hxL, sub_self]
    rfl

end BareCurves
