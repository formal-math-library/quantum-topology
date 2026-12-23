import Canon.FactorizationHomology.Surface
import Canon.Lemmas.FactorizationHomology.QuadrantChart

/-!
# Surfaces with charts in several models

Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, Section 2, allow a surface
with corners to have charts in the plane, in half-planes and in quadrants at the same time.
`FactorizationHomology.Surface` has all its charts in one of these models. The two notions agree:
for a smooth atlas with charts in several models there is exactly one smooth structure over the
quadrant in which its charts are diffeomorphisms, and the charts of a surface are such an atlas.

## Main results

* `Checks.SurfaceModels.exists_isSmoothStructure`: the smooth structure over the quadrant.
* `Checks.SurfaceModels.contMDiff_id`: it is unique.
* `Checks.SurfaceModels.exists_localModels`: the atlas of a surface.
-/

open FactorizationHomology Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.SurfaceModels

/-- A smooth atlas on the space `X` whose charts take values in the subsets of the plane where the
coordinates in a set `σ i`, which depends on the chart, are nonnegative: the plane, the half-planes
and the quadrant. -/
structure LocalModels (X : Type u) [TopologicalSpace X] where
  /-- The index set of the charts. -/
  index : Type u
  /-- The coordinates that are nonnegative in a chart. -/
  σ : index → Finset (Fin 2)
  /-- The charts. -/
  chart : ∀ i, OpenPartialHomeomorph X (Orthant (σ i))
  /-- The charts cover the space. -/
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  /-- The changes of charts are smooth. -/
  smooth : ∀ i j, ContMDiffOn (orthantCorners (σ i)) (orthantCorners (σ j)) ∞
    ((chart i).symm ≫ₕ chart j) ((chart i).symm ≫ₕ chart j).source

variable {X : Type u} [TopologicalSpace X]

/-- `C` makes `X` a smooth manifold with charts in the quadrant for which all charts of the atlas
`𝒜` are diffeomorphisms onto open subsets of their models. -/
def IsSmoothStructure (𝒜 : LocalModels X) (C : ChartedSpace (Orthant Finset.univ) X) : Prop :=
  IsManifold (orthantCorners Finset.univ) ∞ X ∧ ∀ i,
    ContMDiffOn (orthantCorners Finset.univ) (orthantCorners (𝒜.σ i)) ∞ (𝒜.chart i)
      (𝒜.chart i).source ∧
    ContMDiffOn (orthantCorners (𝒜.σ i)) (orthantCorners Finset.univ) ∞ (𝒜.chart i).symm
      (𝒜.chart i).target

/-- A space with a smooth atlas in several models has a smooth structure with charts in the
quadrant for which the charts of the atlas are diffeomorphisms. -/
theorem exists_isSmoothStructure (𝒜 : LocalModels X) : ∃ C, IsSmoothStructure 𝒜 C := by
  let φ (i) := quadrantChart (orthantCorners (𝒜.σ i)) (range_orthantCorners _)
  have hφ (i) := contMDiffOn_quadrantChart (orthantCorners (𝒜.σ i)) (range_orthantCorners _)
  have hφ' (i) := contMDiffOn_quadrantChart_symm (orthantCorners (𝒜.σ i)) (range_orthantCorners _)
  let q (i) : OpenPartialHomeomorph X (Orthant Finset.univ) := 𝒜.chart i ≫ₕ φ i
  have hq (i) : (q i).source = (𝒜.chart i).source := by
    simp [q, φ, quadrantChart_source]
  let C : ChartedSpace (Orthant Finset.univ) X :=
    { atlas := range q
      chartAt := fun x => q (𝒜.covers x).choose
      mem_chart_source := fun x => by rw [hq]; exact (𝒜.covers x).choose_spec
      chart_mem_atlas := fun x => mem_range_self _ }
  have key (i j) : ContMDiffOn (orthantCorners Finset.univ) (orthantCorners Finset.univ) ∞
      ((q i).symm ≫ₕ q j) ((q i).symm ≫ₕ q j).source := by
    have h1 := ((𝒜.smooth i j).comp (t := _) ((hφ' i).mono fun y hy => hy.1.1) fun y hy =>
      ⟨hy.1.2, ((hq j).le hy.2 :)⟩ : ContMDiffOn _ _ ∞ _ ((q i).symm ≫ₕ q j).source)
    exact (hφ j).comp h1 fun y hy => mem_univ _
  have hM : IsManifold (orthantCorners Finset.univ) ∞ X := by
    have : HasGroupoid X (contDiffGroupoid ∞ (orthantCorners Finset.univ)) := by
      refine ⟨?_⟩
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      have hmax := ((q i).symm ≫ₕ q j).mem_maximalAtlas_of_contMDiffOn (key i j) (key j i)
      simpa using (contDiffGroupoid ∞ (orthantCorners Finset.univ)).compatible_of_mem_maximalAtlas
        (contDiffGroupoid ∞ (orthantCorners Finset.univ)).id_mem_maximalAtlas hmax
    exact IsManifold.mk' _ _ _
  have hqi (i) : q i ∈ IsManifold.maximalAtlas (orthantCorners Finset.univ) ∞ X :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  refine ⟨C, hM, fun i => ⟨?_, ?_⟩⟩
  · refine ((hφ' i).comp (contMDiffOn_of_mem_maximalAtlas (hqi i)) fun x hx =>
      ((q i).map_source hx).1).congr_mono (fun x _ => ?_) (hq i).ge
    exact ((φ i).left_inv (mem_univ _)).symm
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas (hqi i)).comp ((hφ i).mono (subset_univ _))
      fun y hy => ?_).congr fun y hy => ?_
    · refine ⟨(φ i).map_source (mem_univ _), ?_⟩
      change (φ i).symm (φ i y) ∈ (𝒜.chart i).target
      rwa [(φ i).left_inv (mem_univ _)]
    · exact congrArg (𝒜.chart i).symm ((φ i).left_inv (mem_univ _)).symm

/-- A map is smooth if near every point it is a chart followed by a smooth map. -/
theorem contMDiff_of_eqOn {Y : Type u} [TopologicalSpace Y] [ChartedSpace (Orthant Finset.univ) X]
    [ChartedSpace (Orthant Finset.univ) Y] {f : X → Y} (hf : ∀ x, ∃ (σ : Finset (Fin 2))
      (c : OpenPartialHomeomorph X (Orthant σ)) (g : Orthant σ → Y), x ∈ c.source ∧
      ContMDiffOn (orthantCorners Finset.univ) (orthantCorners σ) ∞ c c.source ∧
      ContMDiffOn (orthantCorners σ) (orthantCorners Finset.univ) ∞ g c.target ∧
      EqOn f (g ∘ c) c.source) :
    ContMDiff (orthantCorners Finset.univ) (orthantCorners Finset.univ) ∞ f := by
  intro x
  obtain ⟨σ, c, g, hx, hc, hg, h⟩ := hf x
  exact ((hg.comp hc fun y hy => c.map_source hy).congr h).contMDiffAt
    (c.open_source.mem_nhds hx)

/-- The smooth structure over the quadrant for which the charts of the atlas are diffeomorphisms is
unique: the identity is smooth from one such structure to another. -/
theorem contMDiff_id (𝒜 : LocalModels X) {C C' : ChartedSpace (Orthant Finset.univ) X}
    (h : IsSmoothStructure 𝒜 C) (h' : IsSmoothStructure 𝒜 C') :
    @ContMDiff ℝ _ _ _ _ _ _ (orthantCorners Finset.univ) X _ C _ _ _ _ _
      (orthantCorners Finset.univ) X _ C' ∞ id := by
  refine @contMDiff_of_eqOn X _ X _ C C' id fun x => ?_
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨𝒜.σ i, 𝒜.chart i, (𝒜.chart i).symm, hi, (h.2 i).1, (h'.2 i).2,
    fun y hy => ((𝒜.chart i).left_inv hy).symm⟩

/-- The charts of a surface in the sense of `FactorizationHomology.Surface`, as an atlas in the
models of the source: they are diffeomorphisms for the smooth structure of the surface. -/
theorem exists_localModels {s : Bool} (S : Surface.{u} s) : ∃ 𝒜 : LocalModels S, ∀ i,
    ContMDiffOn S.corners (orthantCorners (𝒜.σ i)) ∞ (𝒜.chart i) (𝒜.chart i).source ∧
    ContMDiffOn (orthantCorners (𝒜.σ i)) S.corners ∞ (𝒜.chart i).symm (𝒜.chart i).target := by
  obtain ⟨σ, hσ⟩ := S.range_corners
  have hmem (x : S.model) : ∀ i ∈ σ, 0 ≤ S.corners x i := by
    have := mem_range_self (f := S.corners) x
    rwa [hσ] at this
  let m : S.model ≃ₜ Orthant σ :=
    { toFun := fun x => ⟨S.corners x, hmem x⟩
      invFun := fun y => S.corners.symm y.val
      left_inv := fun x => S.corners.left_inv x
      right_inv := fun y => Subtype.ext (S.corners.right_inv (hσ ▸ y.2))
      continuous_toFun := S.corners.continuous.subtype_mk _
      continuous_invFun := S.corners.continuous_symm.comp Orthant.continuous_val }
  have hm : ContMDiffOn S.corners (orthantCorners σ) ∞ m univ :=
    Manifold.contMDiffOn_of_model_eq m.continuous.continuousOn contDiffOn_id (subset_univ _)
      fun _ _ => rfl
  have hm' : ContMDiffOn (orthantCorners σ) S.corners ∞ m.symm univ :=
    Manifold.contMDiffOn_of_model_eq m.symm.continuous.continuousOn contDiffOn_id (subset_univ _)
      fun y _ => S.corners.right_inv (hσ ▸ y.2)
  let c (x : S) : OpenPartialHomeomorph S (Orthant σ) :=
    (chartAt S.model x).trans m.toOpenPartialHomeomorph
  have hc (x : S) : ContMDiffOn S.corners (orthantCorners σ) ∞ (c x) (c x).source :=
    hm.comp (contMDiffOn_chart.mono fun y hy => hy.1) fun _ _ => mem_univ _
  have hc' (x : S) : ContMDiffOn (orthantCorners σ) S.corners ∞ (c x).symm (c x).target :=
    contMDiffOn_chart_symm.comp (hm'.mono (subset_univ _)) fun y hy => hy.2
  refine ⟨⟨S, fun _ => σ, c, fun x => ⟨x, ?_⟩, fun x y => ?_⟩, fun x => ⟨hc x, hc' x⟩⟩
  · exact ⟨mem_chart_source _ x, mem_univ _⟩
  · exact (hc y).comp ((hc' x).mono fun z hz => hz.1) fun z hz => hz.2

end Checks.SurfaceModels
