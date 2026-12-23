import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

open scoped Manifold ContDiff
open Set

noncomputable section

namespace ConjugateNonHolomorphicWidening

/-- The plane `ℂ`, to carry the atlas `{id, z ↦ z̄}` (a charted space over `ℂ` whose atlas is not
holomorphic).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
def TwoChartPlane : Type := ℂ

/-- The topology of `TwoChartPlane` is that of `ℂ`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
instance : TopologicalSpace TwoChartPlane := inferInstanceAs (TopologicalSpace ℂ)

/-- The identity chart of `TwoChartPlane`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
def idChart : OpenPartialHomeomorph TwoChartPlane ℂ :=
  OpenPartialHomeomorph.refl ℂ

/-- The conjugation chart `z ↦ z̄` of `TwoChartPlane`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
def conjChart : OpenPartialHomeomorph TwoChartPlane ℂ :=
  (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toHomeomorph.toOpenPartialHomeomorph

/-- The charted space `TwoChartPlane` over `ℂ`: atlas `{id, z ↦ z̄}`, preferred chart the
identity.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
instance : ChartedSpace ℂ TwoChartPlane where
  atlas := {idChart, conjChart}
  chartAt _ := idChart
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := Or.inl rfl

/-- Complex conjugation is nowhere complex differentiable.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem not_differentiableAt_star (z : ℂ) : ¬ DifferentiableAt ℂ (star : ℂ → ℂ) z := by
  intro h
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (star : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have e1 : fderiv ℂ star z 1 = 1 := by
    simpa only [RCLike.star_def, fderiv_eq_smul_deriv, smul_eq_mul, one_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply, map_one] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  have eI : fderiv ℂ star z Complex.I = -Complex.I := by
    simpa only [RCLike.star_def, fderiv_eq_smul_deriv, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply, Complex.conj_I] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h3
  have := (fderiv ℂ star z).map_smul Complex.I 1
  simp only [smul_eq_mul, mul_one, eI, e1] at this
  have := congrArg Complex.im this
  norm_num at this

/-- `TwoChartPlane` is not a complex manifold: the chart change from the identity chart to the
conjugation chart is `z ↦ z̄`, not holomorphic. This is the source's standing assumption (`X` a
complex manifold), negated at the instance of the theorems below.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem not_isManifold_twoChartPlane : ¬ IsManifold 𝓘(ℂ, ℂ) ω TwoChartPlane := by
  intro h
  have hc : idChart.symm ≫ₕ conjChart ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
    HasGroupoid.compatible (M := TwoChartPlane) (Or.inl rfl) (Or.inr rfl)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h0 : ContDiffOn ℂ ω (𝓘(ℂ, ℂ) ∘ (idChart.symm ≫ₕ conjChart) ∘ 𝓘(ℂ, ℂ).symm)
      (𝓘(ℂ, ℂ).symm ⁻¹' (idChart.symm ≫ₕ conjChart).source ∩ range 𝓘(ℂ, ℂ)) := hc.1
  have hs : 𝓘(ℂ, ℂ).symm ⁻¹' (idChart.symm ≫ₕ conjChart).source ∩ range 𝓘(ℂ, ℂ) = univ := by
    ext z
    simp [idChart, conjChart]
    exact ⟨trivial, trivial⟩
  rw [hs] at h0
  have h1 : ContDiffOn ℂ ω (star : ℂ → ℂ) univ := h0
  exact not_differentiableAt_star 0
    ((h1.contDiffAt Filter.univ_mem).differentiableAt (by simp))

/-- The chart of the conjugate manifold `TwoChartPlane̅` at any point is `z ↦ z̄`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem chartAt_conjugate_twoChartPlane (p : ConjugateManifold TwoChartPlane) (z : ℂ) :
    chartAt ℂ p z = star z :=
  rfl

/-- The widening in one statement: at `TwoChartPlane`, not a complex manifold, the diagonal into
`X × X̄` is `p ↦ (p, p)` and the preferred chart of `X̄` at every point is `z ↦ z̄`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered
(p. 353, pdf p. 35).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem conjugate_widening (p : TwoChartPlane) :
    ConjugateManifold.diagonal TwoChartPlane p = (p, p) ∧
      (∀ (q : ConjugateManifold TwoChartPlane) (z : ℂ), chartAt ℂ q z = star z) ∧
      ¬ IsManifold 𝓘(ℂ, ℂ) ω TwoChartPlane :=
  ⟨rfl, chartAt_conjugate_twoChartPlane, not_isManifold_twoChartPlane⟩

end ConjugateNonHolomorphicWidening
