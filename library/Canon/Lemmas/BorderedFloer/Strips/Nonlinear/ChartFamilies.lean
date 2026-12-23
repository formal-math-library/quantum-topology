/-
Families of paths of structures of a surface read in a chart.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.EndDecay
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Families of paths in a chart

The coefficients in any smooth chart of a smooth family of paths of structures are smooth in the
parameter, the parameter of the path and the point, and those of the paths of a continuous family
are continuous with their first derivative, jointly in the index and the point.

## Main results

* `BorderedFloer.Strips.contDiffOn_chartPath_family`: smooth families.
* `BorderedFloer.Strips.continuousOn_chartPath_jet`: continuous families.
-/

open scoped Manifold ContDiff Topology
open Set FloerAnalysis HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  {φ : OpenPartialHomeomorph X ℂ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- The coefficient domain of a preferred chart. -/
theorem chartDomain_eq (x₀ : X) :
    PathSpace.chartDomain ℂ x₀ = Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x₀).target := by
  simp [PathSpace.chartDomain]

/-- The coefficients in a chart through those in a preferred chart. -/
theorem chartPath_eq_conjugation (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) X) (x₀ : X) (s : ℝ) {y : ℂ}
    (hy : y ∈ chartOverlap φ (chartAt ℂ x₀)) :
    chartCoeff φ (fun _ => J s) (0, y) = chartConjugation φ (chartAt ℂ x₀) y
      (coefficients J x₀ (s, chartAt ℂ x₀ (φ.symm y))) := by
  rw [chartCoeff_change hφ (IsManifold.chart_mem_maximalAtlas x₀) _ _ hy]
  refine congrArg (chartConjugation φ (chartAt ℂ x₀) y) ?_
  exact (chartCoeff_chartAt (fun _ : Unit => J) () x₀ (s, 0) _).trans
    (congrFun (pathInChart_eq_coefficients J x₀) _)

/-- **Smooth families.**  The coefficients in a chart of a smooth family of paths are smooth. -/
theorem contDiffOn_chartPath_family {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : B → EndomorphismPath 𝓘(ℝ, ℂ) X} {U : Set B}
    (hP : ∀ x₀, ContDiffOn ℝ ∞ (fun b : B × (ℝ × ℂ) => coefficients (P b.1) x₀ b.2)
      (U ×ˢ PathSpace.chartDomain ℂ x₀))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X) :
    ContDiffOn ℝ ∞ (fun b : B × (ℝ × ℂ) => chartCoeff φ (fun _ => P b.1 b.2.1) (0, b.2.2))
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) := by
  refine contDiffOn_of_locally_contDiffOn fun b hb => ?_
  set x₀ := φ.symm b.2.2
  set ψ := chartAt ℂ x₀
  have hψa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  refine ⟨univ ×ˢ (univ ×ˢ chartOverlap φ ψ),
    isOpen_univ.prod (isOpen_univ.prod (isOpen_chartOverlap φ ψ)),
    ⟨mem_univ _, mem_univ _, hb.2.2, mem_chart_source ℂ x₀⟩, ?_⟩
  refine ((((contDiffOn_chartConjugation hφ hψa).comp
    (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.2.2.2).clm_apply
    ((hP x₀).comp (contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ((contDiffOn_chartChange hφ hψa).comp
        (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.2.2.2)))
      fun q hq => ⟨hq.1.1, ?_⟩))).congr fun q hq =>
    chartPath_eq_conjugation hφ (P q.1) x₀ q.2.1 hq.2.2.2
  rw [chartDomain_eq]
  exact ⟨hq.1.2.1, ψ.map_source hq.2.2.2.2⟩

/-- **Continuous families.**  The coefficients in a chart and their first derivative are
continuous in the index and the point. -/
theorem continuousOn_chartPath_jet {ι : Type*} [TopologicalSpace ι]
    {P : ι → EndomorphismPath 𝓘(ℝ, ℂ) X} (hP : Continuous P)
    (hsm : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (P i) x₀) (PathSpace.chartDomain ℂ x₀))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X) :
    ContinuousOn (fun a : ι × (ℝ × ℂ) => chartCoeff φ (fun _ => P a.1 a.2.1) (0, a.2.2))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) ∧
      ContinuousOn (fun a : ι × (ℝ × ℂ) => fderivWithin ℝ
          (fun q : ℝ × ℂ => chartCoeff φ (fun _ => P a.1 q.1) (0, q.2))
          (Icc (0 : ℝ) 1 ×ˢ φ.target) a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) := by
  set T : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ φ.target
  suffices h : ∀ a ∈ univ ×ˢ T, ∃ N ∈ 𝓝[univ ×ˢ T] (a : ι × (ℝ × ℂ)),
      ContinuousOn (fun a : ι × (ℝ × ℂ) => chartCoeff φ (fun _ => P a.1 a.2.1) (0, a.2.2)) N ∧
      ContinuousOn (fun a : ι × (ℝ × ℂ) => fderivWithin ℝ
        (fun q : ℝ × ℂ => chartCoeff φ (fun _ => P a.1 q.1) (0, q.2)) T a.2) N by
    constructor <;> intro a ha <;> obtain ⟨N, hN, h1, h2⟩ := h a ha
    · exact (h1 a (mem_of_mem_nhdsWithin ha hN)).mono_of_mem_nhdsWithin hN
    · exact (h2 a (mem_of_mem_nhdsWithin ha hN)).mono_of_mem_nhdsWithin hN
  rintro ⟨i₀, s₀, y₀⟩ ⟨-, hs₀, hy₀⟩
  set x₀ := φ.symm y₀
  set ψ := chartAt ℂ x₀
  have hψa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  set O : Set (ℝ × ℂ) := univ ×ˢ chartOverlap φ ψ
  have hO : IsOpen O := isOpen_univ.prod (isOpen_chartOverlap φ ψ)
  have hmem : (s₀, y₀) ∈ O := ⟨mem_univ _, hy₀, mem_chart_source ℂ x₀⟩
  refine ⟨univ ×ˢ (T ∩ O), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hO.preimage continuous_snd).mem_nhds (show ((i₀, (s₀, y₀)) : ι × (ℝ × ℂ)).2 ∈ O from hmem))]
      with a ha haO using ⟨mem_univ _, ha.2, haO⟩
  -- the point in the preferred chart, the conjugation and the coefficients
  set D := PathSpace.chartDomain ℂ x₀
  set h : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, ψ (φ.symm q.2))
  set K : ℝ × ℂ → (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) := fun q => chartConjugation φ ψ q.2
  have hh : ContDiffOn ℝ ∞ h O := contDiff_fst.contDiffOn.prodMk
    ((contDiffOn_chartChange hφ hψa).comp contDiff_snd.contDiffOn fun q hq => hq.2)
  have hK : ContDiffOn ℝ ∞ K O :=
    (contDiffOn_chartConjugation hφ hψa).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hmaps : MapsTo h (T ∩ O) D := fun q hq => by
    rw [show D = _ from chartDomain_eq x₀]
    exact ⟨hq.1.1, ψ.map_source hq.2.2.2⟩
  have hQ : ∀ J ∈ range P, ∀ x, ContDiffOn ℝ ∞ (coefficients J x)
      (PathSpace.chartDomain ℂ x) := by
    rintro _ ⟨i, rfl⟩ x
    exact hsm i x
  have hh' : ContinuousOn (fun a : ι × (ℝ × ℂ) => h a.2) (univ ×ˢ (T ∩ O)) :=
    (hh.continuousOn.mono inter_subset_right).comp continuous_snd.continuousOn fun a ha => ha.2
  have hP' : Continuous fun a : ι × (ℝ × ℂ) => (⟨P a.1, a.1, rfl⟩ : range P) :=
    (hP.comp continuous_fst).subtype_mk fun a : ι × (ℝ × ℂ) => mem_range_self a.1
  have hC : ∀ k, ContinuousOn (fun a : ι × (ℝ × ℂ) => PathSpace.coeffDeriv (P a.1) x₀ k (h a.2))
      (univ ×ˢ (T ∩ O)) := fun k =>
    (PathSpace.continuousOn_coeffDeriv_family hQ x₀ k).comp
      (f := fun a : ι × (ℝ × ℂ) => ((⟨P a.1, a.1, rfl⟩ : range P), h a.2))
      (hP'.continuousOn.prodMk hh') fun a ha => ⟨mem_univ _, hmaps ha.2⟩
  have hC0 : ContinuousOn (fun a : ι × (ℝ × ℂ) => coefficients (P a.1) x₀ (h a.2))
      (univ ×ˢ (T ∩ O)) := by
    rw [show (fun a : ι × (ℝ × ℂ) => coefficients (P a.1) x₀ (h a.2)) =
        fun a => PathSpace.coeffDeriv (P a.1) x₀ 0 (h a.2) 0 from
      funext fun a => (iteratedFDerivWithin_zero_apply 0).symm]
    exact (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℂ)
      (ℂ →L[ℝ] ℂ)) 0).comp_continuousOn (hC 0)
  have hC1 : ContinuousOn (fun a : ι × (ℝ × ℂ) => fderivWithin ℝ (coefficients (P a.1) x₀) D
      (h a.2)) (univ ×ˢ (T ∩ O)) := by
    refine continuousOn_clm_apply.2 fun v => ?_
    refine ((continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℂ)
      (ℂ →L[ℝ] ℂ)) fun _ => v).comp_continuousOn (hC 1)).congr fun a ha => ?_
    exact (iteratedFDerivWithin_one_apply
      (((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn) _
        (hmaps ha.2)) fun _ => v).symm
  have hcont : ∀ {G : Type} [TopologicalSpace G] {f : ℝ × ℂ → G}, ContinuousOn f O →
      ContinuousOn (fun a : ι × (ℝ × ℂ) => f a.2) (univ ×ˢ (T ∩ O)) := fun hf =>
    (hf.mono inter_subset_right).comp continuous_snd.continuousOn fun a ha => ha.2
  have heq : ∀ i, EqOn (fun q : ℝ × ℂ => chartCoeff φ (fun _ => P i q.1) (0, q.2))
      (fun q => K q (coefficients (P i) x₀ (h q))) (T ∩ O) := fun i q hq =>
    chartPath_eq_conjugation hφ (P i) x₀ q.1 hq.2.2
  refine ⟨((hcont hK.continuousOn).clm_apply hC0).congr fun a ha => heq a.1 ha.2, ?_⟩
  have hdh := hcont (hh.continuousOn_fderiv_of_isOpen hO (by simp))
  have hdK := hcont (hK.continuousOn_fderiv_of_isOpen hO (by simp))
  refine (((hcont hK.continuousOn).clm_comp (hC1.clm_comp hdh)).add
    (((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × ℂ) (ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)).continuous.comp_continuousOn
      hdK).clm_apply hC0)).congr fun a ha => ?_
  obtain ⟨-, haT, haO⟩ := ha
  have hd : HasFDerivWithinAt (fun q => K q (coefficients (P a.1) x₀ (h q)))
      ((K a.2).comp ((fderivWithin ℝ (coefficients (P a.1) x₀) D (h a.2)).comp (fderiv ℝ h a.2)) +
        (fderiv ℝ K a.2).flip (coefficients (P a.1) x₀ (h a.2))) (T ∩ O) a.2 := by
    have hKd := ((hK.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
    have hhd := ((hh.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
    exact hKd.hasFDerivWithinAt.clm_apply
      (((hsm a.1 x₀ _ (hmaps ⟨haT, haO⟩)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
        a.2 hhd.hasFDerivWithinAt hmaps)
  have hTu : UniqueDiffWithinAt ℝ T a.2 :=
    ((uniqueDiffOn_Icc zero_lt_one).prod φ.open_target.uniqueDiffOn) _ haT
  refine ((hasFDerivWithinAt_inter (hO.mem_nhds haO)).1
    (hd.congr (heq a.1) (heq a.1 ⟨haT, haO⟩))).fderivWithin hTu

end BorderedFloer.Strips
