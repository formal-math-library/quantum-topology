/-
Adjoints of fibrewise maps of sections, and fibrewise perturbations of operators of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Fibrewise
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fibrewise adjoints

A linear map of smooth sections given fibre by fibre has an adjoint of the same kind, the fibre
adjoints in the orthogonal coordinates of the charts.  So adding such a map and its adjoint to an
operator of Dirac type gives one again, with the same symbol.

## Main results

* `DiracSystem.SectionCharts.exists_adjoint_of_fibrewise`: the adjoint.
* `DiracSystem.Readings.IsDirac.add_of_read`: perturbation by a symmetric map of order zero.
* `DiracSystem.SectionCharts.exists_adjoint_isDirac`: the symmetrised perturbation.
-/

open MeasureTheory Module Set Filter
open scoped RealInnerProductSpace ContDiff Manifold Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A symmetric map of order zero added to an operator of Dirac type gives one again. -/
theorem Readings.IsDirac.add_of_read [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
    {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S} {v : ι → E}
    {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} (h : X.IsDirac v T a b) (C : End ℝ S)
    (hC : C.IsSymmetric) {e : κ → E → F →L[ℝ] F}
    (he : ∀ c, ContDiffOn ℝ ∞ (e c) (X.domain c))
    (hread : ∀ c p, ∀ x ∈ X.domain c, X.read c (C p) x = e c x (X.read c p x)) :
    X.IsDirac v (T + C) a fun c x => b c x + e c x where
  isSymmetric := h.isSymmetric.add hC
  contDiffOn_symbol := h.contDiffOn_symbol
  contDiffOn_zeroOrder c := (h.contDiffOn_zeroOrder c).add (he c)
  read_apply c p x hx := by
    rw [LinearMap.add_apply, map_add, Pi.add_apply, h.read_apply c p x hx, hread c p x hx,
      add_assoc]
    rfl
  exists_gram := h.exists_gram

namespace SectionCharts

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (X : SectionCharts I M W F) [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The adjoint of a map of a fibre in the coordinates of the chart at the point. -/
def fibreAdjoint (b : ∀ x, W x →ₗ[ℝ] W x) (x : M) : W x →ₗ[ℝ] W x :=
  X.vector x x ∘ₗ LinearMap.adjoint (X.coord x x ∘ₗ b x ∘ₗ X.vector x x) ∘ₗ X.coord x x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace E]
  [BorelSpace E] in
/-- The adjoint on a fibre is adjoint in every chart. -/
theorem inner_coord_fibreAdjoint {b : ∀ x, W x →ₗ[ℝ] W x}
    (hb : ∀ x, ∀ w ∈ X.fibre x, b x w ∈ X.fibre x) {c x : M} (hx : x ∈ (extChartAt I c).source)
    {w w' : W x} (hw : w ∈ X.fibre x) (hw' : w' ∈ X.fibre x) :
    ⟪X.coord c x (b x w), X.coord c x w'⟫ =
      ⟪X.coord c x w, X.coord c x (X.fibreAdjoint b x w')⟫ := by
  have hxx := mem_extChartAt_source (I := I) x
  rw [X.inner_coord c x x hx hxx _ (hb x w hw) _ hw',
    X.inner_coord c x x hx hxx _ hw (X.fibreAdjoint b x w') (X.vector_mem x x hxx _)]
  simp only [fibreAdjoint, LinearMap.comp_apply, X.coord_vector x x hxx,
    LinearMap.adjoint_inner_right, X.vector_coord x x hxx w hw]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] in
/-- In every chart the adjoint of a fibrewise map has the adjoint coefficient. -/
theorem coord_fibreAdjoint {b : ∀ x, W x →ₗ[ℝ] W x}
    (hb : ∀ x, ∀ w ∈ X.fibre x, b x w ∈ X.fibre x) (c : M) {y : E}
    (hy : y ∈ (extChartAt I c).target) {w : W ((extChartAt I c).symm y)}
    (hw : w ∈ X.fibre _) :
    X.coord c _ (X.fibreAdjoint b _ w) =
      ContinuousLinearMap.adjoint (X.fibreCoeff b c y) (X.coord c _ w) := by
  have hx := (extChartAt I c).map_target hy
  refine ext_inner_left ℝ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := X.inner_coord_fibreAdjoint hb hx (X.vector_mem c _ hx u) hw
  rw [X.coord_vector c _ hx] at h
  rw [← h]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace M] in
/-- The adjoints on the fibres carry smooth sections to smooth sections. -/
theorem fibreAdjoint_mem_sections {P : X.sections →ₗ[ℝ] X.sections} {b : ∀ x, W x →ₗ[ℝ] W x}
    (hb : ∀ x, ∀ w ∈ X.fibre x, b x w ∈ X.fibre x) (hP : ∀ p x, (P p).1 x = b x (p.1 x))
    (q : X.sections) : (fun x => X.fibreAdjoint b x (q.1 x)) ∈ X.sections := by
  refine ⟨fun x => X.vector_mem x x (mem_extChartAt_source x) _, fun c => ?_⟩
  refine ((ContinuousLinearMap.adjoint
      (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (X.contDiffOn_fibreCoeff b hP c)).clm_apply (q.2.2 c) |>.congr fun y hy => ?_
  exact X.coord_fibreAdjoint hb c hy (q.2.1 _)

/-- **A fibrewise map has a fibrewise adjoint.** -/
theorem exists_adjoint_of_fibrewise :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ (P : X.SmoothSection →ₗ[ℝ] X.SmoothSection) (b : ∀ x, W x →ₗ[ℝ] W x),
      (∀ x, ∀ w ∈ X.fibre x, b x w ∈ X.fibre x) → (∀ p x, (P p).1 x = b x (p.1 x)) →
        ∃ P' : X.SmoothSection →ₗ[ℝ] X.SmoothSection,
          (∀ q x, (P' q).1 x = X.fibreAdjoint b x (q.1 x)) ∧ ∀ p q, ⟪P p, q⟫ = ⟪p, P' q⟫ := by
  intro P b hb hP
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  refine ⟨{ toFun := fun q => ⟨_, X.fibreAdjoint_mem_sections hb hP q⟩
            map_add' := fun q r => Subtype.ext <| funext fun x => map_add _ _ _
            map_smul' := fun s q => Subtype.ext <| funext fun x => map_smul _ _ _ },
    fun q x => rfl, fun p q => ?_⟩
  show X.sectionInner μ _ _ = X.sectionInner μ _ _
  have he : X.innerDensity (P p).1 q.1 =
      X.innerDensity p.1 fun x => X.fibreAdjoint b x (q.1 x) := by
    funext x
    simp only [innerDensity, hP,
      X.inner_coord_fibreAdjoint hb (mem_extChartAt_source x) (p.2.1 x) (q.2.1 x)]
  exact congrArg (fun D => ∑ c ∈ chartIndex I M,
    Manifold.chartIntegral I μ D c ((Manifold.chartPartition I M).1 c)) he

variable {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E}

/-- **The symmetrised perturbation is of Dirac type.**  For an operator of Dirac type and a
fibrewise map `P` there is an adjoint `P'` of `P`, given by the adjoints on the fibres, such that
the sum of the three is an operator of Dirac type with the same symbol. -/
theorem exists_adjoint_isDirac :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (_ : (X.readings μ).IsDirac bas T a a₀)
      (P : X.SmoothSection →ₗ[ℝ] X.SmoothSection) (b : ∀ x, W x →ₗ[ℝ] W x),
      (∀ x, ∀ w ∈ X.fibre x, b x w ∈ X.fibre x) → (∀ p x, (P p).1 x = b x (p.1 x)) →
        ∃ P' : X.SmoothSection →ₗ[ℝ] X.SmoothSection,
          (∀ q x, (P' q).1 x = X.fibreAdjoint b x (q.1 x)) ∧ (∀ p q, ⟪P p, q⟫ = ⟪p, P' q⟫) ∧
          ∃ a₁, (X.readings μ).IsDirac bas (T + (P + P')) a a₁ := by
  intro T a a₀ h P b hb hP
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  obtain ⟨P', hP', hadj⟩ := X.exists_adjoint_of_fibrewise μ P b hb hP
  have hs : (P + P' : End ℝ X.SmoothSection).IsSymmetric := fun u v => by
    have h1 : ⟪P' u, v⟫ = ⟪u, P v⟫ := by rw [real_inner_comm, ← hadj, real_inner_comm]
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hadj, h1]
    ring
  refine ⟨P', hP', hadj, _, h.add_of_read (P + P') hs
    (e := fun c y => X.fibreCoeff b (c : M) y +
      ContinuousLinearMap.adjoint (X.fibreCoeff b (c : M) y))
    (fun c => (X.contDiffOn_fibreCoeff b hP c).add
      ((ContinuousLinearMap.adjoint
        (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (X.contDiffOn_fibreCoeff b hP c))) fun c p y hy => ?_⟩
  have hx := (extChartAt I (c : M)).map_target hy
  show X.coord _ _ ((P p).1 _ + (P' p).1 _) = _
  rw [map_add, hP, hP', X.coord_fibreAdjoint hb _ hy (p.2.1 _)]
  refine congrArg (· + _) ?_
  show _ = X.coord _ _ (b _ (X.vector _ _ (X.coord _ _ (p.1 _))))
  rw [X.vector_coord _ _ hx _ (p.2.1 _)]

end SectionCharts

end DiracSystem
