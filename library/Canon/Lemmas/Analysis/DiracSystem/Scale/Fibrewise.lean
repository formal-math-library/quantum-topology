/-
Maps of sections given fibre by fibre are bounded on the scale of an operator of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Bounded
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Fibrewise maps on the scale

A linear or bilinear map of smooth sections given by maps of the fibres is read in every chart
with smooth coefficients, as the images of constant vectors cut off near a point show.  So it is
bounded on the scale of every operator of Dirac type on the sections.

## Main results

* `DiracSystem.SectionCharts.isScaleBounded_of_fibrewise`: linear maps.
* `DiracSystem.SectionCharts.isScaleBounded₂_of_fibrewise`: bilinear maps.
-/

open MeasureTheory Module Set Filter
open scoped RealInnerProductSpace ContDiff Manifold Topology

noncomputable section

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (X : SectionCharts I M W F)

omit [FiniteDimensional ℝ F] in
/-- A vector cut off near a point of a chart is the value of a section. -/
theorem exists_section_reading_eq (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) (u : F) :
    ∃ p : X.sections, ∀ᶠ z in 𝓝 y, p.1 ((extChartAt I c).symm z) =
      X.vector c ((extChartAt I c).symm z) u := by
  obtain ⟨χ, hχ, hs, hsU, -, O, hO, hyO, hO1⟩ := exists_cutoff isCompact_singleton
    (isOpen_extChartAt_target c) (singleton_subset_iff.2 hy)
  have hsupp : tsupport (fun z => χ z • u) ⊆ (extChartAt I c).target :=
    (closure_mono fun z hz => by contrapose! hz; simp [Function.notMem_support.1 hz]).trans hsU
  refine ⟨⟨_, X.ofReading_mem c (hχ.smul contDiff_const) hs.smul_right hsupp⟩, ?_⟩
  filter_upwards [hO.mem_nhds (hyO rfl), (isOpen_extChartAt_target c).mem_nhds hy] with z hz hzt
  rw [ofReading, if_pos ((extChartAt I c).map_target hzt), (extChartAt I c).right_inv hzt]
  show X.vector c _ (χ z • u) = _
  rw [hO1 z hz, one_smul]

/-- The coefficient of a fibrewise linear map in a chart. -/
def fibreCoeff (b : ∀ x, W x →ₗ[ℝ] W x) (c : M) (y : E) : F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    (X.coord c ((extChartAt I c).symm y) ∘ₗ b ((extChartAt I c).symm y) ∘ₗ
      X.vector c ((extChartAt I c).symm y))

/-- The coefficient of a fibrewise bilinear map in a chart. -/
def fibreCoeff₂ (b : ∀ x, W x →ₗ[ℝ] W x →ₗ[ℝ] W x) (c : M) (y : E) : F →L[ℝ] F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        (X.coord c ((extChartAt I c).symm y) ∘ₗ
          b ((extChartAt I c).symm y) (X.vector c ((extChartAt I c).symm y) u) ∘ₗ
            X.vector c ((extChartAt I c).symm y))
      map_add' := fun u v => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', add_apply, LinearMap.comp_apply, map_add,
          LinearMap.add_apply]
      map_smul' := fun r u => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, LinearMap.comp_apply,
          map_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- The coefficient of a fibrewise linear map carrying sections to sections is smooth. -/
theorem contDiffOn_fibreCoeff {P : X.sections →ₗ[ℝ] X.sections} (b : ∀ x, W x →ₗ[ℝ] W x)
    (hP : ∀ p x, (P p).1 x = b x (p.1 x)) (c : M) :
    ContDiffOn ℝ ∞ (X.fibreCoeff b c) (extChartAt I c).target := by
  refine contDiffOn_clm_apply.2 fun u y hy => ?_
  obtain ⟨p, hp⟩ := X.exists_section_reading_eq c hy u
  refine (((P p).2.2 c y hy).congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hp] with z hz
    simp only [fibreCoeff, reading, hP, hz]
    rfl
  · simp only [fibreCoeff, reading, hP, hp.self_of_nhds]
    rfl

/-- The coefficient of a fibrewise bilinear map carrying sections to sections is smooth. -/
theorem contDiffOn_fibreCoeff₂ {B : X.sections →ₗ[ℝ] X.sections →ₗ[ℝ] X.sections}
    (b : ∀ x, W x →ₗ[ℝ] W x →ₗ[ℝ] W x) (hB : ∀ p q x, (B p q).1 x = b x (p.1 x) (q.1 x))
    (c : M) : ContDiffOn ℝ ∞ (X.fibreCoeff₂ b c) (extChartAt I c).target := by
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v y hy => ?_
  obtain ⟨p, hp⟩ := X.exists_section_reading_eq c hy u
  obtain ⟨q, hq⟩ := X.exists_section_reading_eq c hy v
  refine (((B p q).2.2 c y hy).congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hp.and hq)] with z hz
    simp only [fibreCoeff₂, reading, hB, hz.1, hz.2]
    rfl
  · simp only [fibreCoeff₂, reading, hB, hp.self_of_nhds, hq.self_of_nhds]
    rfl

variable [CompactSpace M] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E}

/-- **A fibrewise linear map is bounded in every order.** -/
theorem isScaleBounded_of_fibrewise :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (h : (X.readings μ).IsDirac bas T a a₀)
      (P : X.SmoothSection →ₗ[ℝ] X.SmoothSection) (b : ∀ x, W x →ₗ[ℝ] W x),
      (∀ p x, (P p).1 x = b x (p.1 x)) → ∀ m, h.solvableOperator.IsScaleBounded m m P := by
  intro T a a₀ h P b hP m
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  refine h.isScaleBounded_of_zeroOrder P (β := fun c => X.fibreCoeff b (c : M))
    (fun c => X.contDiffOn_fibreCoeff b hP c) (fun c p y hy => ?_) m
  show X.coord _ _ ((P p).1 _) = _
  simp only [fibreCoeff, hP, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  congr 2
  exact (X.vector_coord _ _ ((extChartAt I (c : M)).map_target hy) _ (p.2.1 _)).symm

/-- **A fibrewise bilinear map is bounded in every order from four on** in dimension four. -/
theorem isScaleBounded₂_of_fibrewise (hE : finrank ℝ E = 4) :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (h : (X.readings μ).IsDirac bas T a a₀)
      (B : X.SmoothSection →ₗ[ℝ] X.SmoothSection →ₗ[ℝ] X.SmoothSection)
      (b : ∀ x, W x →ₗ[ℝ] W x →ₗ[ℝ] W x), (∀ p q x, (B p q).1 x = b x (p.1 x) (q.1 x)) →
      ∀ m, 4 ≤ m → h.solvableOperator.IsScaleBounded₂ m m m B := by
  intro T a a₀ h B b hB m hm
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  refine h.isScaleBounded₂_of_zeroOrder hE B (β := fun c => X.fibreCoeff₂ b (c : M))
    (fun c => X.contDiffOn_fibreCoeff₂ b hB c) (fun c p q y hy => ?_) le_rfl le_rfl (by omega)
  show X.coord _ _ ((B p q).1 _) = _
  have hx := (extChartAt I (c : M)).map_target hy
  rw [hB, ← X.vector_coord _ _ hx _ (p.2.1 _), ← X.vector_coord _ _ hx _ (q.2.1 _)]
  rfl

end DiracSystem.SectionCharts
