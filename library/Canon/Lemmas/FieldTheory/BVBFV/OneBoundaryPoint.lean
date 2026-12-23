/-
The integral of a form over one boundary point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.Integral

/-!
# The integral over one boundary point

Over the configurations of a single boundary point the integral of a form of top degree is its
integral over the boundary manifold.

## Main definitions

* `BVBFV.stdBasis`: the standard basis, indexed by the dimension.

## Main results

* `Supplements.integrableOn_formCoefficient`: continuous forms of top degree are integrable in
  every chart.
* `BVBFV.isConfigurationIntegrable_oneBoundaryPoint`
* `BVBFV.configurationIntegral_oneBoundaryPoint`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The standard basis, indexed by the dimension. -/
abbrev stdBasis (d : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)

theorem stdBasis_addHaar (d : ℕ) : (stdBasis d).addHaar = volume := by
  rw [Basis.addHaar_reindex]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume

theorem stdBasis_apply (d : ℕ) (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    stdBasis d j = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin j) 1 := by
  simp [stdBasis]

end BVBFV

/-- In every chart of a compact manifold the weighted coefficient of a continuous form of top degree
is integrable. -/
theorem Supplements.integrableOn_formCoefficient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (o : Manifold.Orientation I X) {d : ℕ}
    {α : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] F} (hα : Manifold.ContinuousInCharts I α)
    (h : d = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) (c : X) :
    IntegrableOn (fun z => ((Manifold.chartPartition I X).1 c ((extChartAt I c).symm z) *
        Manifold.frameSign (o.toFun ((extChartAt I c).symm z)) (fun j =>
          tangentCoordChange I c ((extChartAt I c).symm z) ((extChartAt I c).symm z) (b j))) •
      α ((extChartAt I c).symm z) (fun j =>
        tangentCoordChange I c ((extChartAt I c).symm z) ((extChartAt I c).symm z)
          (b (Fin.cast h j)))) (extChartAt I c).target b.addHaar := by
  refine (Manifold.integrableOn_chart I b.addHaar (D := Manifold.formDensity I o α h b)
    (isClosed_tsupport _).isCompact (Manifold.isContinuousDensity_formDensity I o hα h b) c
    ((Manifold.chartPartition I X).1 c).contMDiff.continuous
    (Manifold.chartPartition_isSubordinate I c)).congr (Filter.Eventually.of_forall fun z => ?_)
  show (_ * _) • _ = (_ * _) • _
  rw [mul_smul, mul_smul]
  exact congrArg _ (Manifold.frameSign_smul_apply_comp I o α h b _
    ((tangentCoordChange I c _ _ : E →L[ℝ] E) : E →ₗ[ℝ] E)).symm

namespace BVBFV

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- The coordinates of a configuration of one boundary point are those of the point. -/
def oneBoundaryPointEquiv (n : ℕ) : ConfigurationVector n 0 1 ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun u := u.2 0
  invFun z := (Fin.elim0, fun _ => z)
  left_inv u := Prod.ext (Subsingleton.elim _ _)
    (funext fun _ => congrArg u.2 (Subsingleton.elim _ _))
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply 0).comp measurable_snd
  measurable_invFun := measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id)

theorem measurePreserving_oneBoundaryPointEquiv (n : ℕ) :
    MeasurePreserving (oneBoundaryPointEquiv n) volume volume := by
  have h1 : MeasurePreserving (Prod.snd : ConfigurationVector n 0 1 → _) volume volume := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.volume_eq_prod, Measure.map_snd_prod]
    simp [volume_pi]
  exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))).comp h1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N] [T2Space N]
  [CompactSpace N] in
theorem configurationTarget_oneBoundaryPoint (c : Fin 0 → M) (e : Fin 1 → N) :
    configurationTarget c e = oneBoundaryPointEquiv n ⁻¹' (extChartAt (𝓡 n) (e 0)).target := by
  ext u
  exact ⟨fun hu => hu.2.1 0, fun hu => ⟨fun v => v.elim0,
    fun v => (Subsingleton.elim 0 v) ▸ hu, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _⟩⟩

/-- The coefficient of a form at one boundary point is that of the form on the manifold. -/
theorem configurationIntegrand_oneBoundaryPoint
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ) (c : Fin 0 → M) (e : Fin 1 → N)
    (u : ConfigurationVector n 0 1) :
    configurationIntegrand oM oN (k := 0) (m := 1)
        (fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0) c e u =
      ((Manifold.chartPartition (𝓡 n) N).1 (e 0) ((extChartAt (𝓡 n) (e 0)).symm (u.2 0)) *
          Manifold.frameSign (oN.toFun ((extChartAt (𝓡 n) (e 0)).symm (u.2 0))) (fun j =>
            tangentCoordChange (𝓡 n) (e 0) ((extChartAt (𝓡 n) (e 0)).symm (u.2 0))
              ((extChartAt (𝓡 n) (e 0)).symm (u.2 0)) (stdBasis n j))) •
        α ((extChartAt (𝓡 n) (e 0)).symm (u.2 0)) (fun j =>
          tangentCoordChange (𝓡 n) (e 0) ((extChartAt (𝓡 n) (e 0)).symm (u.2 0))
            ((extChartAt (𝓡 n) (e 0)).symm (u.2 0))
              (stdBasis n (Fin.cast finrank_euclideanSpace_fin.symm j))) := by
  simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.univ_unique, Finset.prod_singleton, one_mul, Complex.real_smul]
  congr 2
  · simp only [stdBasis_apply]; rfl
  · simp only [stdBasis_apply]
    funext a
    have ha : (Fin.cast (by simp) a : Fin (0 * (n + 1) + 1 * n)) =
        Fin.natAdd (0 * (n + 1)) (finProdFinEquiv ((0 : Fin 1), a)) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [ha]
    simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_apply_apply, Pi.single_eq_same]
    rfl

/-- Continuous forms of top degree are integrable over one boundary point. -/
theorem isConfigurationIntegrable_oneBoundaryPoint
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts (𝓡 n) α) :
    IsConfigurationIntegrable (k := 0) (m := 1) oM oN
      fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0 := by
  refine ⟨fun _ y _ _ _ => ⟨((α (y 0)).toAlternatingMap.compLinearMap
    (LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ _ _)).domDomCongr (finCongr (by simp)), fun _ => rfl⟩,
      fun c e => ?_⟩
  have h := Supplements.integrableOn_formCoefficient (𝓡 n) oN hα finrank_euclideanSpace_fin.symm
    (stdBasis n) (e 0)
  rw [stdBasis_addHaar] at h
  rw [configurationTarget_oneBoundaryPoint]
  exact (((measurePreserving_oneBoundaryPointEquiv n).integrableOn_comp_preimage
    (oneBoundaryPointEquiv n).measurableEmbedding).2 h).congr (Filter.Eventually.of_forall fun u =>
      (configurationIntegrand_oneBoundaryPoint oM oN α c e u).symm)

/-- The integral over one boundary point is the integral over the boundary manifold. -/
theorem configurationIntegral_oneBoundaryPoint
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts (𝓡 n) α) :
    configurationIntegral (k := 0) (m := 1) oM oN
        (fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0) =
      Manifold.integral (𝓡 n) oN α := by
  have h : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hR : Manifold.integral (𝓡 n) oN α = Manifold.chartSum (𝓡 n) oN α h (stdBasis n)
      (stdBasis n).addHaar (fun c => ⇑((Manifold.chartPartition (𝓡 n) N).1 c)) id := by
    rw [Manifold.chartSum_basis _ _ _ _ (finBasis ℝ _) (stdBasis n)]
    unfold Manifold.integral
    rw [dif_pos h]
    rfl
  rw [hR, stdBasis_addHaar, Supplements.configurationIntegral_eq_finsum
    (isConfigurationIntegrable_oneBoundaryPoint oM oN hα), Manifold.chartSum]
  let e : N ≃ (Fin 0 → M) × (Fin 1 → N) :=
    ⟨fun c => (Fin.elim0, fun _ => c), fun p => p.2 0, fun _ => rfl,
      fun p =>
        Prod.ext (Subsingleton.elim _ _) (funext fun i => congrArg p.2 (Subsingleton.elim _ _))⟩
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun c => ?_
  rw [configurationTarget_oneBoundaryPoint,
    ← (measurePreserving_oneBoundaryPointEquiv n).setIntegral_preimage_emb
      (oneBoundaryPointEquiv n).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    configurationIntegrand_oneBoundaryPoint oM oN α _ _ u)

end BVBFV

end
