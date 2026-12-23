/-
Subsets of a manifold with smooth parametrisations are manifolds.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Subsets with smooth parametrisations

A subset `K` of a manifold `M`, which may have boundary or corners, is a manifold without
boundary as soon as near each of its points it is parametrised by an open subset of a normed
space `E`, by a smooth map with a smooth retraction defined on an open subset of `M`.  This is
the form of `Manifold.DomainChart` with a manifold in place of the ambient normed space.

## Main definitions

* `Manifold.ParamChart J E K`: such a parametrisation of a piece of `K`.
* `Manifold.ParamChart.chartedSpace h`: the atlas on `K` given by them.

## Main results

* `Manifold.ParamChart.isManifold`, `Manifold.ParamChart.contMDiff_val`,
  `Manifold.ParamChart.injective_mfderiv_val`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (J E) in
/-- A parametrisation of the piece `K ∩ source` of `K` by the open set `domain` of `E`, smooth,
with a smooth retraction. -/
structure ParamChart (K : Set M) where
  /-- The open subset of the manifold in which `K` is parametrised. -/
  source : Set M
  /-- The open set of parameters. -/
  domain : Set E
  /-- The retraction onto the parameters. -/
  coord : M → E
  /-- The parametrisation. -/
  param : E → M
  isOpen_source : IsOpen source
  isOpen_domain : IsOpen domain
  contMDiffOn_coord : ContMDiffOn J 𝓘(ℝ, E) ∞ coord source
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, E) J ∞ param domain
  coord_mem : ∀ x ∈ K ∩ source, coord x ∈ domain
  param_mem : ∀ z ∈ domain, param z ∈ K ∩ source
  param_coord : ∀ x ∈ K ∩ source, param (coord x) = x
  coord_param : ∀ z ∈ domain, coord (param z) = z

namespace ParamChart

variable {K : Set M}

open Classical in
/-- The chart of `K` given by a parametrisation, with a point of `K` as default value. -/
def chart (c : ParamChart J E K) (p : K) : OpenPartialHomeomorph K E where
  toFun x := c.coord x
  invFun y := if h : y ∈ c.domain then ⟨c.param y, (c.param_mem _ h).1⟩ else p
  source := {x | (x : M) ∈ c.source}
  target := c.domain
  map_source' x hx := c.coord_mem x ⟨x.2, hx⟩
  map_target' y hy := by
    rw [dif_pos hy]
    exact (c.param_mem _ hy).2
  left_inv' x hx := by
    rw [dif_pos (c.coord_mem x ⟨x.2, hx⟩)]
    exact Subtype.ext (c.param_coord x ⟨x.2, hx⟩)
  right_inv' y hy := by
    rw [dif_pos hy]
    exact c.coord_param _ hy
  open_source := c.isOpen_source.preimage continuous_subtype_val
  open_target := c.isOpen_domain
  continuousOn_toFun :=
    c.contMDiffOn_coord.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine c.contMDiffOn_param.continuousOn.congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos hy]

/-- The inverse of the chart is the parametrisation. -/
theorem chart_symm_val (c : ParamChart J E K) (p : K) {z : E} (hz : z ∈ c.domain) :
    ((c.chart p).symm z : M) = c.param z := by
  simp [chart, hz]

variable (h : ∀ x : K, ∃ c : ParamChart J E K, (x : M) ∈ c.source)

/-- The atlas on `K` of the charts given by parametrisations. -/
@[reducible]
def chartedSpace : ChartedSpace E K where
  atlas := {e | ∃ (c : ParamChart J E K) (p : K), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

/-- The atlas given by parametrisations is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold 𝓘(ℝ, E) ∞ K := by
  let _ := chartedSpace h
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ K ?_
  rintro e e' ⟨c, p, rfl⟩ ⟨c', p', rfl⟩
  have hs : ContDiffOn ℝ ∞ (c'.coord ∘ c.param) (c.domain ∩ c.param ⁻¹' c'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (c'.contMDiffOn_coord.comp (c.contMDiffOn_param.mono inter_subset_left) fun _ hz => hz.2)
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, inter_univ, preimage_id_eq, id_eq]
  refine (hs.mono ?_).congr ?_
  · rintro z ⟨hz1, hz2⟩
    exact ⟨hz1, show c.param z ∈ c'.source from c.chart_symm_val p hz1 ▸ hz2⟩
  · rintro z ⟨hz1, -⟩
    exact congrArg c'.coord (c.chart_symm_val p hz1)

/-- The inclusion of `K` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff 𝓘(ℝ, E) J ∞ (Subtype.val : K → M) := by
  let _ := chartedSpace h
  have := isManifold h
  intro x
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have hf : ∀ y : K, (y : M) ∈ c.source → c.param (c.chart x y) = y := fun y hy =>
    c.param_coord y ⟨y.2, hy⟩
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c.chart x) x :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c.chart x ∈ atlas E K from ⟨c, x, rfl⟩)) hxs
  have hp : ContMDiffAt 𝓘(ℝ, E) J ∞ c.param (c.chart x x) :=
    c.contMDiffOn_param.contMDiffAt (c.isOpen_domain.mem_nhds (c.coord_mem x ⟨x.2, hxs⟩))
  refine (hp.comp x hchart).congr_of_eventuallyEq ?_
  filter_upwards [(c.chart x).open_source.mem_nhds hxs] with y hy
  exact (hf y hy).symm

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : K) :
    letI := chartedSpace h
    Function.Injective (mfderiv 𝓘(ℝ, E) J (Subtype.val : K → M) x) := by
  let _ := chartedSpace h
  have := isManifold h
  have : IsManifold 𝓘(ℝ, E) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have heq : (extChartAt 𝓘(ℝ, E) x : K → E) =ᶠ[𝓝 x] c.coord ∘ (Subtype.val : K → M) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.isOpen_source.mem_nhds hxs)] with y _
    rfl
  have hG : MDifferentiableAt J 𝓘(ℝ, E) c.coord (x : M) :=
    (c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxs)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x =
      (mfderiv J 𝓘(ℝ, E) c.coord (x : M)).comp
        (mfderiv 𝓘(ℝ, E) J (Subtype.val : K → M) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG ((contMDiff_val h x).mdifferentiableAt (by simp))]
  obtain ⟨A, hA⟩ :=
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (mem_extChartAt_source x)
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x u := fun u => by
    rw [← hA]; rfl
  rw [h3, h3, hcomp]
  show mfderiv J 𝓘(ℝ, E) c.coord (x : M) (mfderiv 𝓘(ℝ, E) J (Subtype.val : K → M) x v) = _
  rw [hvw]
  rfl

end ParamChart

end Manifold

end
