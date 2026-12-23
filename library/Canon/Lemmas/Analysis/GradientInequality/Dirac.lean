/-
The gradient inequality for systems of Dirac type with a quadratic term.
-/
import Canon.Lemmas.Analysis.GradientInequality.Quadratic
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The gradient inequality for systems of Dirac type

On a closed framed three-manifold let an equation for sections be the sum of a constant, a symmetric
operator of Dirac type and a quadratic term without derivatives whose derivatives are symmetric.
It is the gradient of a function, a polynomial of degree three on the sections of class `L²_1`.  So
the inequality of Łojasiewicz and Simon holds near every smooth solution, degenerate or not.

## Main results

* `SpectralFlow.exists_abs_sub_le_dirac`: the function and the inequality.
-/

open Manifold MeasureTheory Module
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot
open SeibergWitten (jetValue coeFn_jetValue injective_jetValue)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e Set.univ}

variable (he F) in
/-- The jets of smooth sections. -/
def sectionJet : FrameFields he F →ₗ[ℝ] ↥(frameSobolevJets F he) where
  toFun v := smoothJet he ⟨v, v.contMDiff⟩
  map_add' v w := injective_jetValue he (by
    rw [map_add, jetValue_smoothJet, jetValue_smoothJet, jetValue_smoothJet]
    exact (toLpIsometry F he).map_add v w)
  map_smul' c v := injective_jetValue he (by
    rw [map_smul, jetValue_smoothJet, jetValue_smoothJet]
    exact (toLpIsometry F he).map_smul c v)

/-- The value of the jet of a section. -/
theorem jetValue_sectionJet (v : FrameFields he F) : jetValue he F (sectionJet F he v) = v.toLp :=
  jetValue_smoothJet v

/-- The value of the jet of a section at almost every point. -/
theorem coeFn_sectionJet (v : FrameFields he F) :
    (fun y => ((sectionJet F he v).1 y).1) =ᵐ[frameVolume e] v := by
  have h := coeFn_jetValue he (sectionJet F he v)
  rw [jetValue_sectionJet] at h
  exact h.symm.trans (coeFn_toLp v)

/-- The norm of the jet of a section. -/
theorem norm_sectionJet_le (v : FrameFields he F) : ‖sectionJet F he v‖ ≤ jetNorm e 1 v := by
  obtain ⟨J, hJ, hJ'⟩ := exists_jet_of_smooth he v.contMDiff
  have h0 := v.contMDiff.continuous.norm
  have hc (i : Fin 3) : Continuous fun y => ‖frameDeriv e i v y‖ := (continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (v.contMDiff.of_le (by simp))
      le_rfl).norm
  have h1 : ‖J‖ ≤ meanNorm e ((fun y => ‖v y‖) + ((fun y => ‖frameDeriv e 0 v y‖) +
      ((fun y => ‖frameDeriv e 1 v y‖) + fun y => ‖frameDeriv e 2 v y‖))) := by
    rw [Submodule.coe_norm, Lp.norm_def, eLpNorm_congr_ae hJ]
    refine ENNReal.toReal_mono (memLp_two_of_continuous he
      (h0.add ((hc 0).add ((hc 1).add (hc 2))))).eLpNorm_ne_top (eLpNorm_mono_real fun y => ?_)
    have h3 : 0 ≤ ‖v y‖ := norm_nonneg _
    have h4 (i : Fin 3) : 0 ≤ ‖frameDeriv e i v y‖ := norm_nonneg _
    have h5 := h4 0
    have h6 := h4 1
    have h7 := h4 2
    simp only [Pi.add_apply]
    refine norm_prod_le_iff.2
        ⟨le_add_of_nonneg_right (add_nonneg h5 (add_nonneg h6 h7)), (pi_norm_le_iff_of_nonneg
        (add_nonneg h3 (add_nonneg h5 (add_nonneg h6 h7)))).2 fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  have h2 : sectionJet F he v = J := injective_jetValue he
    ((jetValue_sectionJet v).trans (Lp.ext ((coeFn_toLp v).trans hJ'.symm)))
  rw [h2]
  refine h1.trans ((meanNorm_add_le he h0 ((hc 0).add ((hc 1).add (hc 2)))).trans ?_)
  refine (add_le_add_right ((meanNorm_add_le he (hc 0) ((hc 1).add (hc 2))).trans
    (add_le_add_right (meanNorm_add_le he (hc 1) (hc 2)) _)) _).trans_eq ?_
  simp [jetNorm, meanNorm, eLpNorm_norm, Fin.sum_univ_three, add_assoc]

variable {β : M → F →L[ℝ] F →L[ℝ] F} (hβ : Continuous β)
  (hs : ∀ y x v w, ⟪β y x v + β y v x, w⟫ = ⟪v, β y x w + β y w x⟫)

section Bilinear

variable {B : ↥(frameSobolevJets F he) →L[ℝ] ↥(frameSobolevJets F he) →L[ℝ] Lp F 2 (frameVolume e)}
  (hB : ∀ J K, B J K =ᵐ[frameVolume e] fun y => β y (J.1 y).1 (K.1 y).1)

include hB

include hs in
omit [T2Space M] [CompactSpace M] in
/-- The derivative of a quadratic term is symmetric. -/
theorem inner_bilinLp (x v w : ↥(frameSobolevJets F he)) :
    ⟪B x v + B v x, jetValue he F w⟫ = ⟪jetValue he F v, B x w + B w x⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (B x v) (B v x), Lp.coeFn_add (B x w) (B w x), hB x v, hB v x,
    hB x w, hB w x, coeFn_jetValue he v, coeFn_jetValue he w] with y h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, h5, h6, h7, h8, hs]

include hβ in
/-- The derivative of a quadratic term at a smooth section is compact. -/
theorem isCompactOperator_bilinLp (v : FrameFields he F) :
    IsCompactOperator (B (sectionJet F he v) + B.flip (sectionJet F he v)) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have hv := v.contMDiff.continuous
  let T : C(M, F →L[ℝ] F) := ⟨fun y => β y (v y) + (β y).flip (v y), (hβ.clm_apply hv).add
    (((ContinuousLinearMap.flipₗᵢ ℝ F F F).continuous.comp hβ).clm_apply hv)⟩
  have h0 : B (sectionJet F he v) + B.flip (sectionJet F he v) =
      fieldOp (frameVolume e) T ∘L jetValue he F := by
    refine ContinuousLinearMap.ext fun w => Lp.ext ?_
    filter_upwards [Lp.coeFn_add (B (sectionJet F he v) w) (B w (sectionJet F he v)),
      hB (sectionJet F he v) w, hB w (sectionJet F he v), coeFn_jetValue he w, coeFn_sectionJet v,
      coeFn_fieldOp (frameVolume e) T (jetValue he F w)] with y h1 h2 h3 h4 h5 h6
    refine h1.trans (Eq.trans ?_ h6.symm)
    rw [Pi.add_apply, h2, h3, h4, h5]
    rfl
  rw [h0]
  exact (SeibergWitten.isCompactOperator_jetValue he).clm_comp (fieldOp (frameVolume e) T)

end Bilinear

include hβ hs in
/-- **The gradient inequality for a system of Dirac type** with a constant and a quadratic term. -/
theorem exists_abs_sub_le_dirac (hE : finrank ℝ E = 3) {σ : Fin 3 → F →L[ℝ] F}
    (hσ : IsCliffordSystem σ) {X : M → F →L[ℝ] F} (hX : Continuous X)
    {D : End ℝ (FrameFields he F)} (hD : ∀ v, ⇑(D v) = systemApply σ X e ⇑v) (hDs : D.IsSymmetric)
    {a : M → F} (ha : Continuous a) {G : FrameFields he F → M → F}
    (hG : ∀ v y, G v y = a y + D v y + β y (v y) (v y)) {v₀ : FrameFields he F} (h0 : G v₀ = 0) :
    ∃ f : FrameFields he F → ℝ, (∀ v w (s : ℝ), HasDerivAt (fun s : ℝ => f (v + s • w))
      (∫ y, ⟪G (v + s • w) y, w y⟫ ∂frameVolume e) s) ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ v, jetNorm e 1 ⇑(v - v₀) ≤ ρ → |f v - f v₀| ≤ ε * meanNorm e (G v) := by
  have := completeSpace_frameSobolevJets (V := F) he
  obtain ⟨Z, hZ⟩ := exists_isZeroPart hX hD (P := 0) (C := 0) (by simp)
  rw [add_zero] at hZ
  have hL := compactResolvent_perturbed (compactResolvent_diracL hσ he isFrameChange_one)
    (hZ.mem_symmOps hσ hDs)
  obtain ⟨B, hB⟩ := SobolevEmbedding.exists_bilinLp hE he hβ
  have ha' := memLp_two_of_continuous he ha
  have hG' (v : FrameFields he F) : ⇑(ha'.toLp + perturbed (jetValue he F)
      (diracL he σ _ isFrameChange_one) Z (sectionJet F he v) +
        B (sectionJet F he v) (sectionJet F he v)) =ᵐ[frameVolume e] G v := by
    rw [show perturbed (jetValue he F) (diracL he σ _ isFrameChange_one) Z (sectionJet F he v) =
      (D v).toLp from hZ v]
    filter_upwards [Lp.coeFn_add (ha'.toLp + (D v).toLp) (B (sectionJet F he v)
      (sectionJet F he v)), Lp.coeFn_add ha'.toLp (D v).toLp, ha'.coeFn_toLp, coeFn_toLp (D v),
      hB (sectionJet F he v) (sectionJet F he v), coeFn_sectionJet v] with y h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, h6, hG]
  obtain ⟨f, hf, hfo⟩ := hL.exists_abs_sub_le_quadratic (sectionJet F he) (a := ha'.toLp) (Q := B)
    (inner_bilinLp hs hB) (v₀ := v₀) (Lp.ext (((hG' v₀).trans (.of_eq h0)).trans
      (Lp.coeFn_zero F 2 (frameVolume e)).symm)) (isCompactOperator_bilinLp hβ hB v₀)
  refine ⟨f, fun v w s => (hf v w s).congr_deriv ?_, fun ε hε => ?_⟩
  · rw [L2.inner_def, jetValue_sectionJet]
    refine integral_congr_ae ?_
    filter_upwards [hG' (v + s • w), coeFn_toLp w] with y h1 h2
    rw [h1, h2]
  · obtain ⟨ρ, hρ, h⟩ := hfo ε hε
    refine ⟨ρ, hρ, fun v hv => (h v ((norm_sectionJet_le _).trans hv)).trans_eq ?_⟩
    rw [Lp.norm_def, eLpNorm_congr_ae (hG' v), meanNorm]

end SpectralFlow
