/-
Smooth families of paths of endomorphisms of the tangent spaces, through their coefficients.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# Smooth families of paths

A family `J a`, for parameters `a` in an open subset `U` of a normed space `P`, of paths of
endomorphisms of the tangent spaces of a manifold is smooth when, in every chart, its
coefficients are a smooth function of `a`, of `s ∈ [0, 1]` and of the coordinates.  Such a
family acts smoothly on the tangent bundle, and depends continuously on `a` for the `C^∞`
topology on paths.

## Main results

* `FloerAnalysis.contMDiffOn_of_coefficients`: smooth coefficients in every chart give a smooth
  map of the tangent bundle.
* `FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section`: the derivatives of the
  sections of a smooth function of two variables tend to those of a section uniformly on compact
  sets.
* `FloerAnalysis.continuousOn_smoothFamily`: a smooth family is continuous into the space of
  paths.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

section Analysis

variable {P Q G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of a section `q ↦ F (a, q)` of a smooth function of two variables are those
of the function, composed with the inclusion of the second variable. -/
theorem iteratedFDerivWithin_section {U : Set P} (hU : UniqueDiffOn ℝ U) {T : Set Q}
    (hT : UniqueDiffOn ℝ T) {F : P × Q → G} (hF : ContDiffOn ℝ ∞ F (U ×ˢ T)) (k : ℕ) {a : P}
    (ha : a ∈ U) {q : Q} (hq : q ∈ T) :
    iteratedFDerivWithin ℝ k (fun q => F (a, q)) T q =
      (iteratedFDerivWithin ℝ k F (U ×ˢ T) (a, q)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P Q := by
  let A : Q →ᴬ[ℝ] P × Q := (ContinuousLinearMap.inr ℝ P Q).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ Q (a, (0 : Q))
  have hA : ∀ x : Q, A x = (a, x) := fun x => by simp [A]
  have hAl : A.contLinear = ContinuousLinearMap.inr ℝ P Q := by simp [A]
  have hu := hU.prod hT
  have hsub : T ⊆ A ⁻¹' (U ×ˢ T) := fun x hx => by
    rw [mem_preimage, hA]
    exact ⟨ha, hx⟩
  have h := (((hF.of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)).ftaylorSeriesWithin
    hu).comp_continuousAffineMap A).mono hsub
  have h2 := (h.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hT hq).symm
  simp only [Function.comp_def, hA, hAl] at h2
  exact h2

/-- The derivatives of the sections `q ↦ F (a, q)` of a smooth function of two variables tend
to those at `a₀`, uniformly on compact sets, when `a` tends to `a₀`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_section {U : Set P} (hU : IsOpen U) {T : Set Q}
    (hT : UniqueDiffOn ℝ T) {F : P × Q → G} (hF : ContDiffOn ℝ ∞ F (U ×ˢ T)) (k : ℕ) {a₀ : P}
    (ha : a₀ ∈ U) {K : Set Q} (hK : IsCompact K) (hKT : K ⊆ T) :
    TendstoUniformlyOn (fun a => iteratedFDerivWithin ℝ k (fun q => F (a, q)) T)
      (iteratedFDerivWithin ℝ k (fun q => F (a₀, q)) T) (𝓝[U] a₀) K := by
  have hc : ContinuousOn (Function.uncurry fun a q =>
      (iteratedFDerivWithin ℝ k F (U ×ˢ T) (a, q)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P Q) (U ×ˢ K) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin k => ContinuousLinearMap.inr ℝ P Q).continuous.comp_continuousOn
      ((hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        (hU.uniqueDiffOn.prod hT)).mono (prod_mono Subset.rfl hKT))
  intro u hu
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod hc ha (tendsto_swap_uniformity hu)
  filter_upwards [hv, self_mem_nhdsWithin] with a hav haU q hq
  rw [iteratedFDerivWithin_section hU.uniqueDiffOn hT hF k ha (hKT hq),
    iteratedFDerivWithin_section hU.uniqueDiffOn hT hF k haU (hKT hq)]
  exact hv' a hav q hq

end Analysis

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The coefficients of a path, as used for the topology of the space of paths, are those taken
with the derivative of the inverse chart on the whole model space. -/
theorem pathInChart_eq_coefficients (J : EndomorphismPath 𝓘(ℝ, E) X) (x₀ : X) :
    pathInChart 𝓘(ℝ, E) J x₀ = coefficients J x₀ := by
  funext p
  simp [pathInChart, coefficients, mfderivWithin_univ]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X]

set_option maxHeartbeats 400000 in
/-- A family of paths whose coefficients in every chart are smooth functions of the parameter,
of `s ∈ [0, 1]` and of the coordinates acts smoothly on the tangent bundle. -/
theorem contMDiffOn_of_coefficients {U : Set P} {J : P → EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : P × (ℝ × E) => coefficients (J a.1) x₀ a.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) :
    ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)) 𝓘(ℝ, E).tangent ∞
      (fun a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) =>
        (⟨a.2.2.1, J a.1 a.2.1 a.2.2.1 a.2.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  rintro ⟨a₀, s₀, v₀⟩ hmem
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set x₀ := v₀.1 with hx₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  rw [Bundle.contMDiffWithinAt_totalSpace]
  have hproj : ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)) 𝓘(ℝ, E) ∞
      fun a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) => a.2.2.1 :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp (contMDiff_snd.comp contMDiff_snd)
  refine ⟨hproj.contMDiffAt.contMDiffWithinAt, ?_⟩
  set W := U ×ˢ (Icc (0 : ℝ) 1 ×ˢ
    {v : TangentBundle 𝓘(ℝ, E) X | v.1 ∈ (chartAt E x₀).source}) with hW
  have hy : ∀ v : TangentBundle 𝓘(ℝ, E) X, v.1 ∈ (chartAt E x₀).source →
      extChartAt 𝓘(ℝ, E) x₀ v.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := fun v hv =>
    (extChartAt 𝓘(ℝ, E) x₀).map_source (by rwa [extChartAt_source])
  have htriv : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)) 𝓘(ℝ, E) ∞
      (fun a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) => (e a.2.2).2) W :=
    contMDiff_snd.comp_contMDiffOn ((Bundle.Trivialization.contMDiffOn e).comp
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn fun a ha => by
        rw [mem_preimage, e.mem_source]
        exact ha.2.2)
  have hcoord : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)) 𝓘(ℝ, P × (ℝ × E)) ∞
      (fun a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) =>
        (a.1, (a.2.1, extChartAt 𝓘(ℝ, E) x₀ a.2.2.1))) W := by
    refine contMDiff_fst.contMDiffOn.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).contMDiffOn.prodMk_space ?_)
    exact (contMDiffOn_extChartAt.comp hproj.contMDiffOn fun a ha => ha.2.2)
  have hcoef : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) =>
        coefficients (J a.1) x₀ (a.2.1, extChartAt 𝓘(ℝ, E) x₀ a.2.2.1)) W :=
    (contMDiffOn_iff_contDiffOn.2 (hJ x₀)).comp hcoord fun a ha =>
      ⟨ha.1, ha.2.1, hy _ ha.2.2⟩
  have hmemW : ((a₀, s₀, v₀) : P × (ℝ × TangentBundle 𝓘(ℝ, E) X)) ∈ W :=
    ⟨hmem.1, hmem.2.1, mem_chart_source E x₀⟩
  have hnhds : W ∈ 𝓝[U ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)] (a₀, s₀, v₀) := by
    have hopen : IsOpen
        {a : P × (ℝ × TangentBundle 𝓘(ℝ, E) X) | a.2.2.1 ∈ (chartAt E x₀).source} :=
      (chartAt E x₀).open_source.preimage hproj.continuous
    refine mem_nhdsWithin.2 ⟨_, hopen, mem_chart_source E x₀, ?_⟩
    rintro ⟨b, r, v⟩ ⟨hv, hb, hr, -⟩
    exact ⟨hb, hr, hv⟩
  refine (((hcoef.clm_apply htriv).congr ?_) _ hmemW).mono_of_mem_nhdsWithin hnhds
  rintro ⟨b, r, v⟩ ⟨hb, hr, hv⟩
  show (e ⟨v.1, J b r v.1 v.2⟩).2 = _
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hv,
    TangentBundle.continuousLinearMapAt_trivializationAt hv,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hv,
    TangentBundle.continuousLinearMapAt_trivializationAt hv]
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ v.1) = v.1 :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
    (x := x₀) (y := v.1) (by rwa [extChartAt_source])
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hinv
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) v.1 (J b r v.1 v.2) =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) _
      (J b r ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ v.1))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm _
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) v.1 v.2)))
  rw [hs]
  exact congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) v.1 (J b r v.1 w))
    (ContinuousLinearMap.ext_iff.1 hinv v.2).symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A family of paths with smooth coefficients in every chart depends continuously on its
parameter for the `C^∞` topology on paths. -/
theorem continuousOn_smoothFamily {U : Set P} (hU : IsOpen U)
    {J : P → EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : P × (ℝ × E) => coefficients (J a.1) x₀ a.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) :
    ContinuousOn J U := by
  intro a₀ ha₀
  rw [ContinuousWithinAt]
  simp only [nhds_iInf, Filter.tendsto_iInf, nhds_induced,
    Filter.tendsto_comap_iff]
  intro x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro K hK
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun, pathInChart_eq_coefficients]
  exact tendstoUniformlyOn_iteratedFDerivWithin_section hU
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    (hJ x₀) k ha₀ hK.1 hK.2

end FloerAnalysis
