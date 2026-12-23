import Canon.Geometry.Manifold.Complex
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open scoped Manifold ContDiff ComplexConjugate
open Set

namespace ComplexManifoldSanity

/-- Complex conjugation is complex-differentiable at no point. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    convert Complex.conjCLE.hasFDerivAt (x := z) using 1 <;> rfl
  have h3 := (h.hasFDerivAt.restrictScalars ℝ).unique h2
  have hI : fderiv ℂ (conj : ℂ → ℂ) z Complex.I = -Complex.I := by
    simpa using DFunLike.congr_fun h3 Complex.I
  have h1 : fderiv ℂ (conj : ℂ → ℂ) z 1 = 1 := by
    simpa using DFunLike.congr_fun h3 1
  have hsmul := map_smul (fderiv ℂ (conj : ℂ → ℂ) z) Complex.I (1 : ℂ)
  rw [smul_eq_mul, smul_eq_mul, mul_one, hI, h1, mul_one] at hsmul
  norm_num [Complex.ext_iff] at hsmul

/-- The chart `z ↦ z̄` of `ℂ`. -/
noncomputable def conjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph

theorem conjChart_source : conjChart.source = univ := rfl

theorem conjChart_apply (z : ℂ) : conjChart z = conj z := by
  simp [conjChart]

/-- The transition from the identity chart to `conjChart` is `z ↦ z̄`. -/
theorem coe_refl_symm_trans_conjChart :
    ⇑((OpenPartialHomeomorph.refl ℂ).symm ≫ₕ conjChart) = conj := by
  funext w
  exact conjChart_apply w

theorem refl_symm_trans_conjChart_source :
    ((OpenPartialHomeomorph.refl ℂ).symm ≫ₕ conjChart).source = univ := by
  rw [OpenPartialHomeomorph.trans_source, conjChart_source]
  simp

/-- `ℂ` charted by the atlas `{id, z̄}`, with the identity as preferred chart (helper; a `def`,
since `ℂ` already carries its self-charted structure as an instance). -/
@[instance_reducible]
noncomputable def conjChartedSpace : ChartedSpace ℂ ℂ where
  atlas := {OpenPartialHomeomorph.refl ℂ, conjChart}
  chartAt _ := OpenPartialHomeomorph.refl ℂ
  mem_chart_source _ := by simp
  chart_mem_atlas _ := Or.inl rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A change of coordinates in the analytic groupoid of `E` is analytic on its source. -/
theorem contDiffOn_of_mem_contDiffGroupoid {e : OpenPartialHomeomorph E E}
    (h : e ∈ contDiffGroupoid ω 𝓘(ℂ, E)) : ContDiffOn ℂ ω e e.source := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

/-- On a nonempty open `U ⊆ ℂ` the identity is holomorphic, while complex conjugation is
smooth over `ℝ` but not holomorphic. -/
theorem holomorphicOn_oracle {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    DifferentiableOn ℂ id U ∧ ContDiff ℝ ∞ (conj : ℂ → ℂ) ∧
      ¬ DifferentiableOn ℂ (conj : ℂ → ℂ) U := by
  refine ⟨differentiableOn_id, ?_, fun h => ?_⟩
  · have hc : (⇑Complex.conjCLE : ℂ → ℂ) = conj := funext Complex.conjCLE_apply
    exact hc ▸ Complex.conjCLE.contDiff
  · obtain ⟨z, hz⟩ := hne
    exact not_differentiableAt_conj z (h.differentiableAt (hU.mem_nhds hz))

/-- The identity of any complex manifold is holomorphic. -/
theorem holomorphic_id_oracle [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [ComplexManifold E M] : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (id : M → M) :=
  mdifferentiable_id

/-- `ℂⁿ` is a complex manifold, of complex dimension `n`. -/
theorem complexManifold_euclideanSpace (n : ℕ) :
    ComplexManifold (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) ∧
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n :=
  ⟨{ toIsManifold := inferInstance, toT2Space := inferInstance }, finrank_euclideanSpace_fin⟩

/-- Degenerate: the empty space is a complex manifold (of every dimension). -/
theorem complexManifold_empty [FiniteDimensional ℂ E] :
    letI := ChartedSpace.empty E Empty
    ComplexManifold E Empty := by
  let _ := ChartedSpace.empty E Empty
  exact { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- Non-instance: `ℂ` with the atlas `{id, z̄}` is not a complex manifold (the transition `z ↦ z̄`
is smooth over `ℝ` but not holomorphic). -/
theorem not_complexManifold_conjChartedSpace :
    ¬ @ComplexManifold ℂ _ _ _ ℂ _ conjChartedSpace := by
  intro h
  have hc := @StructureGroupoid.compatible ℂ _ (contDiffGroupoid ω 𝓘(ℂ, ℂ)) ℂ _ conjChartedSpace
    h.toIsManifold.toHasGroupoid (OpenPartialHomeomorph.refl ℂ) conjChart (Or.inl rfl) (Or.inr rfl)
  have h1 := contDiffOn_of_mem_contDiffGroupoid hc
  rw [refl_symm_trans_conjChart_source, coe_refl_symm_trans_conjChart] at h1
  exact not_differentiableAt_conj 0
    ((h1.differentiableOn (by simp)).differentiableAt Filter.univ_mem)

/-- Characterisation: a complex manifold is Hausdorff. -/
theorem t2Space_of_complexManifold [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [ComplexManifold E M] : T2Space M :=
  inferInstance

/-- Non-instance: `{id, z̄}` is not the chart set of a holomorphic atlas on `ℂ`, although its
charts cover `ℂ` and its transitions are smooth over `ℝ`. -/
theorem not_exists_holomorphicAtlas_refl_conj :
    ¬ ∃ A : ComplexManifold.HolomorphicAtlas ℂ ℂ,
      A.charts = {OpenPartialHomeomorph.refl ℂ, conjChart} := by
  rintro ⟨A, hA⟩
  have h := A.differentiableOn_trans (OpenPartialHomeomorph.refl ℂ) (by rw [hA]; exact Or.inl rfl)
    conjChart (by rw [hA]; exact Or.inr rfl)
  rw [refl_symm_trans_conjChart_source, coe_refl_symm_trans_conjChart] at h
  exact not_differentiableAt_conj 0 (h.differentiableAt Filter.univ_mem)

/-- Characterisation (the conclusion, complex dimension one): the charted space determined
by a holomorphic atlas on `M` is a complex-analytic manifold. -/
theorem isManifold_toChartedSpace {M : Type*} [TopologicalSpace M]
    (A : ComplexManifold.HolomorphicAtlas ℂ M) :
    letI := A.toChartedSpace
    IsManifold 𝓘(ℂ, ℂ) ω M := by
  let _ := A.toChartedSpace
  have : HasGroupoid M (contDiffGroupoid ω 𝓘(ℂ, ℂ)) :=
    hasGroupoid_of_pregroupoid _ fun {e e'} he he' => by
      have h := (A.differentiableOn_trans e he e' he').contDiffOn (n := ω)
        (e.symm ≫ₕ e').open_source
      simpa [contDiffPregroupoid] using h
  exact IsManifold.mk' 𝓘(ℂ, ℂ) ω M

/-- Characterisation: on a Hausdorff space, a holomorphic atlas modelled on `ℂ` determines a
complex manifold structure (a Riemann surface). -/
theorem complexManifold_toChartedSpace {M : Type*} [TopologicalSpace M] [T2Space M]
    (A : ComplexManifold.HolomorphicAtlas ℂ M) :
    letI := A.toChartedSpace
    ComplexManifold ℂ M := by
  let _ := A.toChartedSpace
  exact { toIsManifold := isManifold_toChartedSpace A, toT2Space := inferInstance }

/-- Characterisation (converse, any dimension): the atlas of a complex-analytic manifold is a
holomorphic atlas. -/
theorem exists_holomorphicAtlas_charts_eq_atlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] :
    ∃ A : ComplexManifold.HolomorphicAtlas E M, A.charts = atlas E M :=
  ⟨{ charts := atlas E M
     exists_mem_source := fun x => ⟨chartAt E x, chart_mem_atlas E x, mem_chart_source E x⟩
     differentiableOn_trans := fun _ he _ he' =>
       (contDiffOn_of_mem_contDiffGroupoid
         ((contDiffGroupoid ω 𝓘(ℂ, E)).compatible he he')).differentiableOn (by simp) }, rfl⟩

/-- Witness: the holomorphic atlas of the upper half-plane `ℍ = {z : Im z > 0}`. Its charts are
the atlas of `ℍ` (the open embedding `ℍ ↪ ℂ`), whose sources cover `ℍ` and whose transitions are
analytic, hence holomorphic. `ℍ` is a nonempty, non-compact open subset of `ℂ`, so this is a
genuine (non-empty) atlas of a one-dimensional complex manifold.
Catalogue: ht-con-holomorphic-atlas. -/
noncomputable def atlasHalfPlane_prepWitness :
    ComplexManifold.HolomorphicAtlas ℂ UpperHalfPlane where
  charts := atlas ℂ UpperHalfPlane
  exists_mem_source x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩
  differentiableOn_trans _ he _ he' :=
    (contDiffOn_of_mem_contDiffGroupoid
      ((contDiffGroupoid ω 𝓘(ℂ)).compatible he he')).differentiableOn (by simp)

/-- The witness atlas is non-empty: it contains the chart of `ℍ` at `I`. -/
theorem atlasHalfPlane_prepWitness_charts_nonempty :
    atlasHalfPlane_prepWitness.charts.Nonempty :=
  ⟨chartAt ℂ UpperHalfPlane.I, chart_mem_atlas ℂ _⟩

section Agreement

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Mathlib agreement (complex dimension `n = 1`, any `p`): on an open `U ⊆ ℂ`, Mathlib's
`DifferentiableOn ℂ f U` is Milnor–Stasheff's holomorphy: `f` is smooth over `ℝ` and its real
derivative commutes with `J₀ = (I • ·)`, `Df_u (I • v) = I • Df_u v` (Cauchy–Riemann).
Catalogue: ht-def-holomorphic-map-2. -/
theorem differentiableOn_iff_contDiffOn_cauchyRiemann [CompleteSpace F] {f : ℂ → F} {U : Set ℂ}
    (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ ContDiffOn ℝ ∞ f U ∧
      ∀ u ∈ U, ∀ v : ℂ, fderiv ℝ f u (Complex.I • v) = Complex.I • fderiv ℝ f u v := by
  constructor
  · intro h
    refine ⟨(h.contDiffOn hU).restrict_scalars ℝ, fun u hu v => ?_⟩
    rw [(h.differentiableAt (hU.mem_nhds hu)).fderiv_restrictScalars ℝ]
    simp [mul_smul]
  · rintro ⟨hs, hcr⟩ u hu
    have hdR : DifferentiableAt ℝ f u :=
      (hs.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [differentiableAt_iff_restrictScalars ℝ hdR]
    refine ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fderiv ℝ f u 1), ?_⟩
    have hI : fderiv ℝ f u Complex.I = Complex.I • fderiv ℝ f u 1 := by
      simpa using hcr u hu 1
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = a • (1 : ℂ) + b • Complex.I :=
      ⟨v.re, v.im, by simp⟩
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    rw [map_add, map_smul, map_smul, hI, add_smul, smul_assoc, smul_assoc, one_smul]

/-- Mathlib agreement (`M = ℂ`, `N = F`, each charted by itself): Mathlib's
`MDifferentiable 𝓘(ℂ) 𝓘(ℂ, F) f` is Milnor–Stasheff's holomorphy of a map of complex
manifolds: `f` is smooth and its derivative is complex linear, `Df ∘ J = J' ∘ Df`, where `J`, `J'`
are multiplication by `I` on the tangent spaces `ℂ`, `F`.
Catalogue: ht-def-holomorphic-map. -/
theorem mdifferentiable_iff_contDiff_cauchyRiemann [CompleteSpace F] {f : ℂ → F} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, F) f ↔ ContDiff ℝ ∞ f ∧
      ∀ u v : ℂ, fderiv ℝ f u (Complex.I • v) = Complex.I • fderiv ℝ f u v := by
  rw [mdifferentiable_iff_differentiable, ← differentiableOn_univ,
    differentiableOn_iff_contDiffOn_cauchyRiemann isOpen_univ, contDiffOn_univ]
  simp

/-- Mathlib agreement on a non-trivial manifold: the identity
of the upper half-plane is holomorphic, while `z ↦ z̄` on `ℂ` is smooth but not holomorphic.
Catalogue: ht-def-holomorphic-map. -/
theorem mdifferentiable_oracle_agreement :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (id : UpperHalfPlane → UpperHalfPlane) ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conj : ℂ → ℂ) :=
  ⟨mdifferentiable_id, fun h =>
    not_differentiableAt_conj 0 (mdifferentiable_iff_differentiable.1 h 0)⟩

end Agreement

end ComplexManifoldSanity

