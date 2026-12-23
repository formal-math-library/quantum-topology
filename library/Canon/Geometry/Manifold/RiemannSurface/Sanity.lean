import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.Complex
import Canon.Lemmas.Topology.DoubledPointChart
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic

namespace RiemannSurface.Sanity

open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane Topology
open Set Filter

/-- Complex conjugation is complex-differentiable at no point. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    convert Complex.conjCLE.hasFDerivAt (x := z) using 1 <;> rfl
  have h3 := (h.hasFDerivAt.restrictScalars ℝ).unique h2
  have hI : fderiv ℂ (conj : ℂ → ℂ) z Complex.I = -Complex.I := by
    simpa only [fderiv_eq_smul_deriv, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply,
      Complex.conj_I] using DFunLike.congr_fun h3 Complex.I
  have h1 : fderiv ℂ (conj : ℂ → ℂ) z 1 = 1 := by
    simpa only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply, map_one] using
      DFunLike.congr_fun h3 1
  have hsmul := map_smul (fderiv ℂ (conj : ℂ → ℂ) z) Complex.I (1 : ℂ)
  rw [smul_eq_mul, smul_eq_mul, mul_one, hI, h1, mul_one] at hsmul
  norm_num [Complex.ext_iff] at hsmul

/-- The chart `z ↦ z̄` of `ℂ`. -/
noncomputable def conjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph

/-- The plane `ℂ` carrying the atlas `{z ↦ z, z ↦ z̄}` (helper space). -/
def ConjPlane : Type := ℂ

instance : TopologicalSpace ConjPlane := inferInstanceAs (TopologicalSpace ℂ)

noncomputable instance : ChartedSpace ℂ ConjPlane where
  atlas := {OpenPartialHomeomorph.refl ℂ, conjChart}
  chartAt _ := OpenPartialHomeomorph.refl ℂ
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The empty space with the empty atlas (helper; a local instance, for the degenerate case). -/
local instance emptyChartedSpace : ChartedSpace ℂ Empty where
  atlas := ∅
  chartAt x := x.elim
  mem_chart_source x := x.elim
  chart_mem_atlas x := x.elim

/-- Every open subset of `ℂ` is a Riemann surface: the unit disk, and also disconnected ones such
as `ℂ ∖ ℝ`. Catches a definition that demands connectedness, compactness or simple connectivity
(the sources do not impose connectedness).
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_opens (U : TopologicalSpace.Opens ℂ) : RiemannSurface U :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- The complex plane `ℂ` with its identity chart is a Riemann surface.
Catches an atlas condition that the identity chart fails (a real model, a non-holomorphic class),
and a compactness requirement.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_complex : RiemannSurface ℂ :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- The upper half-plane, with Mathlib's chart `ℍ ↪ ℂ`, is a Riemann surface (Milne's model
object). Catches a compactness requirement and an atlas condition incompatible with Mathlib's
complex structure on `ℍ`.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_upperHalfPlane : RiemannSurface ℍ :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- A Riemann surface is exactly a Hausdorff space with a holomorphic (`𝓘(ℂ)`, `ω`) atlas.
Catches a dropped Hausdorff condition, a smoothness class other than `ω`, a real model in place of
`𝓘(ℂ)`, and any extra condition (connectedness, compactness).
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_iff (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    RiemannSurface X ↔ IsManifold 𝓘(ℂ) ω X ∧ T2Space X :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩,
    fun ⟨h₁, h₂⟩ => { toIsManifold := h₁, toT2Space := h₂ }⟩

/-- A Riemann surface is exactly a one-dimensional complex manifold: `RiemannSurface X` agrees
with `ComplexManifold ℂ X` (nt-def-complex-manifold) on every charted space over `ℂ`. Catches a
dropped Hausdorff condition, a smoothness class or model other than `ω`, `𝓘(ℂ)`, and any extra
condition not in `ComplexManifold`.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_iff_complexManifold (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    RiemannSurface X ↔ ComplexManifold ℂ X :=
  ⟨fun h => { toIsManifold := h.toIsManifold, toT2Space := h.toT2Space },
    fun h => { toIsManifold := h.toIsManifold, toT2Space := h.toT2Space }⟩

/-- Degenerate case: the empty space, with the empty atlas, is a Riemann surface (the class does
not impose connectedness or nonemptiness; Milne MF's connectedness would exclude it). Catches a
definition that demands `ConnectedSpace X` or `Nonempty X`.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_empty : RiemannSurface Empty :=
  { toIsManifold := { compatible := fun he _ => he.elim }, toT2Space := inferInstance }

/-- The plane with the atlas `{z ↦ z, z ↦ z̄}` is not a Riemann surface: its transition map
`z ↦ z̄` is real-analytic but not holomorphic. Catches a real model (`𝓘(ℝ, ℂ)`) in place of
`𝓘(ℂ)` and a merely topological (`C⁰`) atlas.
Catalogue: nt-def-riemann-surface. -/
theorem not_riemannSurface_conjPlane : ¬ RiemannSurface ConjPlane := by
  intro h
  have hc := h.toIsManifold.toHasGroupoid.compatible (e := OpenPartialHomeomorph.refl ℂ)
    (e' := conjChart) (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h1 := hc.1
  simp only [contDiffPregroupoid] at h1
  have hd := (h1.contDiffAt (x := (0 : ℂ))
    (Filter.univ_mem' fun z => ⟨⟨mem_univ _, mem_univ _⟩, mem_range_self z⟩)).differentiableAt
    (by simp only [ne_eq, WithTop.top_ne_zero, not_false_eq_true])
  exact not_differentiableAt_conj 0 hd

/-- The plane `ℂ` with its origin doubled (helper space). -/
def DoubledPlane : Type := DoubledPoint ℂ 0

instance : TopologicalSpace DoubledPlane := inferInstanceAs (TopologicalSpace (DoubledPoint ℂ 0))

noncomputable instance : ChartedSpace ℂ DoubledPlane where
  atlas := range (DoubledPoint.chart 0)
  chartAt p := DoubledPoint.chart 0 (DoubledPoint.exists_mem_chart_source p).choose
  mem_chart_source p := (DoubledPoint.exists_mem_chart_source p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The changes of charts of the plane with a doubled origin are identities, so holomorphic. -/
theorem isManifold_doubledPlane : IsManifold 𝓘(ℂ) ω DoubledPlane := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  refine contDiffOn_id.congr fun z hz => ?_
  obtain ⟨⟨hk, hl⟩, -⟩ := hz
  exact (DoubledPoint.chart_eq_of_mem_source hl ((DoubledPoint.chart 0 k).map_target hk)).trans
    ((DoubledPoint.chart 0 k).right_inv hk)

/-- The plane with a doubled origin is not a Riemann surface: its changes of charts are
holomorphic, but the two origins have no disjoint neighbourhoods. -/
theorem not_riemannSurface_doubledPlane : ¬ RiemannSurface DoubledPlane := fun h =>
  DoubledPoint.not_t2Space (not_isOpen_singleton (0 : ℂ)) h.toT2Space

/-- In terms of charts: a space with an atlas modelled on `ℂ` is a Riemann surface exactly when it
is Hausdorff and every change of charts `e' ∘ e⁻¹` is analytic, that is, given near each point of
its domain by a convergent power series. This unfolds Mathlib's groupoid of `ω`-smooth maps over
`𝓘(ℂ)` into the classical condition; it fails for a real-analytic or a merely continuous atlas.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_iff_analyticOnNhd (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    RiemannSurface X ↔ T2Space X ∧ ∀ e ∈ atlas ℂ X, ∀ e' ∈ atlas ℂ X,
      AnalyticOnNhd ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  constructor
  · intro h
    refine ⟨h.toT2Space, fun e he e' he' => ?_⟩
    have hc := h.toIsManifold.toHasGroupoid.compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
    have h1 : ContDiffOn ℂ ω (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
        OpenPartialHomeomorph.coe_trans] using hc.1
    exact (h1.differentiableOn (by simp)).analyticOnNhd (e.symm ≫ₕ e').open_source
  · rintro ⟨h2, h⟩
    refine { toIsManifold := isManifold_of_contDiffOn 𝓘(ℂ) ω X fun e e' he he' => ?_,
             toT2Space := h2 }
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
        OpenPartialHomeomorph.coe_trans] using
      (h e he e' he').contDiffOn (e.symm ≫ₕ e').open_source.uniqueDiffOn

/-- The class does not ask for a countable basis of the topology, which the sources build into
the word "manifold". Adding it gives their notion back: a Riemann surface with a countable basis
is the same as a Hausdorff space with a countable basis and an atlas of charts in `ℂ` whose
changes of charts are analytic.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_and_secondCountableTopology_iff (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] :
    RiemannSurface X ∧ SecondCountableTopology X ↔
      T2Space X ∧ SecondCountableTopology X ∧ ∀ e ∈ atlas ℂ X, ∀ e' ∈ atlas ℂ X,
        AnalyticOnNhd ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  rw [riemannSurface_iff_analyticOnNhd]
  tauto

/-- On a `σ`-compact space, in particular on a compact one, the countable basis is automatic, so
there the class is the notion of the sources with nothing added: Hausdorff, countable basis,
analytic changes of charts.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_iff_of_sigmaCompactSpace (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [SigmaCompactSpace X] :
    RiemannSurface X ↔
      T2Space X ∧ SecondCountableTopology X ∧ ∀ e ∈ atlas ℂ X, ∀ e' ∈ atlas ℂ X,
        AnalyticOnNhd ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  rw [riemannSurface_iff_analyticOnNhd]
  exact ⟨fun h => ⟨h.1, ChartedSpace.secondCountable_of_sigmaCompact ℂ X, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-- The open subsets of `ℂ` are Riemann surfaces in the sense of the sources as well: their
topology has a countable basis.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_opens_secondCountableTopology (U : TopologicalSpace.Opens ℂ) :
    RiemannSurface U ∧ SecondCountableTopology U :=
  ⟨inferInstance, inferInstance⟩

/-- The upper half-plane is a Riemann surface in the sense of the sources as well: its topology
has a countable basis.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_upperHalfPlane_secondCountableTopology :
    RiemannSurface ℍ ∧ SecondCountableTopology ℍ :=
  ⟨{ toIsManifold := inferInstance, toT2Space := inferInstance }, inferInstance⟩

/-- Inversion `z ↦ 1/z` of the sphere `ℂ ∪ {∞}`, exchanging `0` and `∞`. -/
noncomputable def sphereInv (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)

theorem sphereInv_infty : sphereInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem sphereInv_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := if_pos rfl

theorem sphereInv_coe {z : ℂ} (hz : z ≠ 0) :
    sphereInv (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) :=
  if_neg hz

theorem sphereInv_sphereInv (x : OnePoint ℂ) : sphereInv (sphereInv x) = x := by
  induction x using OnePoint.rec with
  | infty => rw [sphereInv_infty, sphereInv_zero]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, sphereInv_zero, sphereInv_infty]
    · rw [sphereInv_coe hz, sphereInv_coe (inv_ne_zero hz), inv_inv]

theorem continuous_sphereInv : Continuous sphereInv := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', sphereInv_infty, Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    refine h1.congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
    exact (sphereInv_coe (norm_pos_iff.1 hz)).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, Function.comp_apply,
        sphereInv_zero]
      have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        have := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
        exact this.comp tendsto_inv₀_nhdsNE_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (sphereInv_coe hw).symm
    · have h1 : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (sphereInv_coe hw).symm

/-- Inversion as a homeomorphism of the sphere. -/
noncomputable def sphereInvHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := sphereInv_sphereInv
  right_inv := sphereInv_sphereInv
  continuous_toFun := continuous_sphereInv
  continuous_invFun := continuous_sphereInv

/-- The coordinate `z` on `ℂ ⊆ ℂ ∪ {∞}`. -/
noncomputable def affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The coordinate `1/z` on the complement of `0` in `ℂ ∪ {∞}`, which vanishes at `∞`. -/
noncomputable def inftyChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  sphereInvHomeomorph.toOpenPartialHomeomorph ≫ₕ affineChart

theorem affineChart_symm_apply (w : ℂ) : affineChart.symm w = (w : OnePoint ℂ) := rfl

theorem affineChart_coe (w : ℂ) : affineChart (w : OnePoint ℂ) = w :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).left_inv
    (mem_univ w)

theorem affineChart_source : affineChart.source = range ((↑) : ℂ → OnePoint ℂ) := by
  simp [affineChart]

theorem inftyChart_apply (x : OnePoint ℂ) : inftyChart x = affineChart (sphereInv x) := rfl

theorem inftyChart_symm_apply (w : ℂ) : inftyChart.symm w = sphereInv (w : OnePoint ℂ) := rfl

theorem inftyChart_source : inftyChart.source = {x | x ≠ ((0 : ℂ) : OnePoint ℂ)} := by
  ext x
  rw [inftyChart, OpenPartialHomeomorph.trans_source, affineChart_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage, mem_range,
    Set.mem_ofPred_eq, Homeomorph.toOpenPartialHomeomorph_apply]
  constructor
  · rintro ⟨w, hw⟩ rfl
    exact OnePoint.coe_ne_infty w (hw.trans sphereInv_zero)
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact ⟨0, sphereInv_infty.symm⟩
    | coe z =>
      exact ⟨z⁻¹, (sphereInv_coe fun h => hx (by rw [h])).symm⟩

/-- The sphere `ℂ ∪ {∞}` with its two coordinates `z` and `1/z` (helper; a local instance). -/
noncomputable local instance sphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {affineChart, inftyChart}
  chartAt x := x.elim inftyChart fun _ => affineChart
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.elim_infty, inftyChart_source]
      exact OnePoint.infty_ne_coe 0
    | coe z =>
      rw [OnePoint.elim_some, affineChart_source]
      exact mem_range_self z
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => exact mem_insert_of_mem _ rfl
    | coe z => exact mem_insert _ _

/-- Between the two coordinates of the sphere, the change of charts is `w ↦ 1/w` away from `0`. -/
theorem analyticOnNhd_inftyChart_affineChart :
    AnalyticOnNhd ℂ (inftyChart ∘ affineChart.symm) (affineChart.symm ≫ₕ inftyChart).source ∧
    AnalyticOnNhd ℂ (affineChart ∘ inftyChart.symm) (inftyChart.symm ≫ₕ affineChart).source := by
  have h0 : ∀ w : ℂ, w ≠ 0 → affineChart (sphereInv (w : OnePoint ℂ)) = w⁻¹ := fun w hw => by
    rw [sphereInv_coe hw, affineChart_coe]
  have hs1 : (affineChart.symm ≫ₕ inftyChart).source ⊆ {w : ℂ | w ≠ 0} := by
    intro w hw
    have h2 : (w : OnePoint ℂ) ∈ inftyChart.source := hw.2
    rw [inftyChart_source] at h2
    exact fun h => h2 (by rw [h])
  have hs2 : (inftyChart.symm ≫ₕ affineChart).source ⊆ {w : ℂ | w ≠ 0} := by
    intro w hw
    have h2 : sphereInv (w : OnePoint ℂ) ∈ affineChart.source := hw.2
    rw [affineChart_source] at h2
    obtain ⟨v, hv⟩ := h2
    rintro rfl
    exact OnePoint.coe_ne_infty v (hv.trans sphereInv_zero)
  exact ⟨((analyticOnNhd_inv (𝕜 := ℂ)).mono hs1).congr (affineChart.symm ≫ₕ inftyChart).open_source
      fun w hw => (h0 w (hs1 hw)).symm,
    ((analyticOnNhd_inv (𝕜 := ℂ)).mono hs2).congr (inftyChart.symm ≫ₕ affineChart).open_source
      fun w hw => (h0 w (hs2 hw)).symm⟩

/-- The Riemann sphere: `ℂ ∪ {∞}`, with the coordinate `z` on `ℂ` and the coordinate `1/z` near
`∞`, is a compact Riemann surface, and its topology has a countable basis. -/
theorem riemannSurface_onePoint :
    RiemannSurface (OnePoint ℂ) ∧ CompactSpace (OnePoint ℂ) ∧
      SecondCountableTopology (OnePoint ℂ) := by
  have key : T2Space (OnePoint ℂ) ∧ SecondCountableTopology (OnePoint ℂ) ∧
      ∀ e ∈ atlas ℂ (OnePoint ℂ), ∀ e' ∈ atlas ℂ (OnePoint ℂ),
        AnalyticOnNhd ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
    refine ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact ℂ _, ?_⟩
    have hdiag : ∀ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
        AnalyticOnNhd ℂ (e ∘ e.symm) (e.symm ≫ₕ e).source := fun e =>
      (analyticOnNhd_id.mono (subset_univ _)).congr (e.symm ≫ₕ e).open_source
        fun w hw => (e.right_inv hw.1).symm
    rintro e (rfl | rfl) e' (rfl | rfl)
    · exact hdiag _
    · exact analyticOnNhd_inftyChart_affineChart.1
    · exact analyticOnNhd_inftyChart_affineChart.2
    · exact hdiag _
  exact ⟨(riemannSurface_iff_of_sigmaCompactSpace _).2 key, inferInstance, key.2.1⟩

/-- The coordinate of the sphere near `∞` is `1/z`: it vanishes at `∞` and takes the value
`z⁻¹` at a point `z ≠ 0` of the plane. -/
theorem chartAt_infty_onePoint :
    chartAt ℂ (OnePoint.infty : OnePoint ℂ) OnePoint.infty = 0 ∧
      ∀ z : ℂ, z ≠ 0 → chartAt ℂ (OnePoint.infty : OnePoint ℂ) (z : OnePoint ℂ) = z⁻¹ := by
  have h : chartAt ℂ (OnePoint.infty : OnePoint ℂ) = inftyChart := rfl
  rw [h]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [inftyChart_apply, sphereInv_infty, affineChart_coe]
  · rw [inftyChart_apply, sphereInv_coe hz, affineChart_coe]

end RiemannSurface.Sanity
