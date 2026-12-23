/-
Links depend smoothly on the point.
-/
import Canon.Lemmas.BareCurves.Exact.Link

/-!
# Smooth links

## Main result

* `BareCurves.Sheets.exists_contMDiff_link`: links are smooth functions of one of the points, with
  values in the space of continuous functions of the other.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

section Operator

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  {μ : Measure S} [IsFiniteMeasure μ]

/-- Integrals of continuous functions with values in a space of functions. -/
private theorem integral_comp_apply {G : C(S, C(S, ℝ))} {f : S → ℝ} (hf : Continuous f) (z : S) :
    (∫ y, f y • G y ∂μ) z = ∫ y, f y * G y z ∂μ := by
  have h : Integrable (fun y => f y • G y) μ :=
    (hf.smul G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact ((ContinuousMap.evalCLM ℝ z).integral_comp_comm h).symm

/-- The operator with a continuous kernel. -/
private theorem exists_forall_apply_eq (G : C(S, C(S, ℝ))) :
    ∃ T : C(S, ℝ) →L[ℝ] C(S, ℝ), ∀ f z, T f z = ∫ y, f y * G y z ∂μ := by
  have h (f : C(S, ℝ)) : Integrable (fun y => f y • G y) μ :=
    (f.continuous.smul G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨LinearMap.mkContinuous ⟨⟨fun f => ∫ y, f y • G y ∂μ, fun f g => ?_⟩, fun c f => ?_⟩
    (‖G‖ * μ.real univ) fun f => ?_, fun f z => integral_comp_apply f.continuous z⟩
  · simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (h f) (h g)
  · simp only [ContinuousMap.smul_apply, smul_assoc, RingHom.id_apply]
    exact integral_smul c _
  · refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖G‖) (.of_forall fun y => ?_)).trans_eq
      (by ring)
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm y) (G.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)

end Operator

variable {X : Type} [TopologicalSpace X] {L : Set X}
  {a κ : X → ℝ} (ha : IsWeight a κ) {μ : ℝ → ∀ v : BareMap L, Measure v.carrier}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun))
  (hμ : HasLimits σ J μ)

include ha hwin hμ

/-- **Links depend smoothly on the point.** -/
theorem exists_contMDiff_link (n : ℕ) (t : ℝ) (v : BareMap L) :
    ∃ G : v.carrier → C(v.carrier, ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, C(v.carrier, ℝ)) ∞ G ∧
      ∀ p z, G p z = link a κ μ (n + 1) t v p z := by
  have := hμ.1 t v
  let K (n : ℕ) : C(v.carrier, C(v.carrier, ℝ)) := ContinuousMap.curry
    ⟨fun x => link a κ μ n t v x.2 x.1, ((isStable_link ha hwin hμ n).continuous t v).comp
      continuous_swap⟩
  induction n with
  | zero =>
    by_cases hA : IsWindow (a ∘ v.toFun)
    · refine ⟨fun p => ∫ y, closeness (a ∘ v.toFun) y p • κ (v.toFun y) • K 0 y ∂μ t v,
        contMDiff_integral_closeness hA ?_ fun y hy => ha.le _ fun h => hy ?_, fun p z => ?_⟩
      · exact ((ha.continuous.comp v.continuous_toFun).smul
          (K 0).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      · rw [h, zero_smul]
      · have h1 (y : v.carrier) : closeness (a ∘ v.toFun) y p • κ (v.toFun y) • K 0 y =
            link a κ μ 0 t v p y • K 0 y := by
          rw [smul_smul, mul_comm, link, kernel, if_pos hA]
          rfl
        simp only [h1]
        exact integral_comp_apply
          (((isStable_link ha hwin hμ 0).continuous t v).comp (.prodMk_right p)) z
    · refine ⟨fun _ => 0, contMDiff_const, fun p z => ?_⟩
      simp [link, kernel, hA]
  | succ n ih =>
    obtain ⟨G, hG, hG'⟩ := ih
    obtain ⟨T, hT⟩ := exists_forall_apply_eq (μ := μ t v) (K (n + 1))
    refine ⟨fun p => T (G p), ?_, fun p z => ?_⟩
    · exact (ContinuousLinearMap.contMDiff (E := C(v.carrier, ℝ)) (F := C(v.carrier, ℝ)) T).comp hG
    · rw [hT]
      simp only [hG']
      rfl

end BareCurves.Sheets
