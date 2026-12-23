/-
The Reeb fields of structures that tend to that of a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Nearby.NormalInChart
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence

/-!
# The limit of the Reeb fields

If almost complex structures tend to that of a symplectisation, then the fields that correspond to
the direction of the line tend uniformly to the Reeb field.

## Main results

* `EmbeddedContact.TendstoStructure.eventually_metricLength_lt`
-/

open Filter FarFloer.Taubes Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **The field that corresponds to the direction of the line** tends to the Reeb field. -/
theorem TendstoStructure.eventually_metricLength_lt (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : TendstoStructure α (complexStructure α J) α' X') {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x,
      metricLength α J x (X' n x (1, 0) - (0, reebVector α x)) < ε := by
  have h1 : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ univ,
      metricLength α J p.2 (X' p.1 p.2 (1, 0) - (0, reebVector α p.2)) < ε := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun x₀ _ => ?_
    set S := (extChartAt (𝓡 3) x₀).target
    have hx₀ : extChartAt (𝓡 3) x₀ x₀ ∈ S := mem_extChartAt_target x₀
    have hS : IsOpen S := isOpen_extChartAt_target x₀
    have h2 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (h.tendsto_structure x₀) _ hx₀
    rw [hS.nhdsWithin_eq hx₀, uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at h2
    have h3 : Tendsto (fun p : ℕ × M => extChartAt (𝓡 3) x₀ p.2) (atTop ×ˢ 𝓝 x₀)
        (𝓝 (extChartAt (𝓡 3) x₀ x₀)) := (continuousAt_extChartAt x₀).tendsto.comp tendsto_snd
    have h4 : Tendsto (fun p : ℕ × M => lineChange p.2 x₀ p.2 (X' p.1 p.2 (1, 0) -
        (0, reebVector α p.2))) (atTop ×ˢ 𝓝 x₀) (𝓝 0) := by
      have h4 := ((ContinuousLinearMap.apply ℝ (ℝ × Space)
        ((1 : ℝ), (0 : Space))).continuous.tendsto 0).comp (h2.comp (tendsto_fst.prodMk h3))
      rw [map_zero] at h4
      refine h4.congr' ?_
      filter_upwards [tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with p hp
      have h5 : lineChange p.2 x₀ p.2 (1, 0) = (1, 0) := Prod.ext rfl
        (map_zero (tangentCoordChange (𝓡 3) p.2 x₀ p.2))
      rw [map_sub, ← chartStructure_lineChange hp,
        ← Ends.complexStructure_apply_height (J := J), ← chartStructure_lineChange hp, h5]
      rfl
    have h5 := (((contDiffOn_chartMetric (x₀ := x₀) hα hJ).continuousOn.continuousAt
      ((hS.prod isOpen_univ).mem_nhds (x := (extChartAt (𝓡 3) x₀ x₀, 0, 0))
        ⟨hx₀, mem_univ _⟩)).tendsto.comp (h3.prodMk_nhds (h4.prodMk_nhds h4))).sqrt
    have h6 : √(chartMetric α J x₀ (extChartAt (𝓡 3) x₀ x₀) 0 0) = 0 := by
      rw [chartMetric, map_zero, map_zero, Real.sqrt_zero]
    refine (h5.eventually_lt_const (h6.trans_lt hε)).mp ?_
    filter_upwards [tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with p hp h7
    rwa [Function.comp_apply, chartMetric_lineChange hp] at h7
  rw [nhdsSet_univ, ← principal_univ, eventually_prod_principal_iff] at h1
  exact h1.mono fun n hn x => hn x (mem_univ x)

end EmbeddedContact
