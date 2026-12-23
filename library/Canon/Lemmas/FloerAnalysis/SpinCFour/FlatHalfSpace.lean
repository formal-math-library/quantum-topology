/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.FloerAnalysis.SpinCFour.Quaternion
import Canon.Lemmas.Manifold.EtaleAtlas
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Quaternion structures on open subsets of the half-space

An open subset of the half-space `p₀ ≥ 0` of `ℝ⁴` is a four-manifold with boundary whose tangent
bundle is trivial, and left multiplication by a unit imaginary quaternion depending on the point
is a complex structure of positive orientation on it.  The whole half-space has as boundary the
space `p₀ = 0`, a copy of `ℝ³`; without the axis `(p₁, p₂, p₃) = 0` its boundary contains the
unit sphere of that copy.

## Main definitions

* `FloerAnalysis.FlatHalfSpace.orientation U`: the standard orientation of the open set `U`.
* `FloerAnalysis.FlatHalfSpace.field u`: left multiplication by the quaternion `u x` at `x`.
* `FloerAnalysis.FlatHalfSpace.boundaryIncl`: the inclusion `y ↦ (0, y)` of the boundary.
* `FloerAnalysis.FlatHalfSpace.punctured`, `equator`, `direction`: the half-space without its
  axis, the unit sphere in its boundary, and the field `(p₁, p₂, p₃) / |(p₁, p₂, p₃)|`.
* `FloerAnalysis.FlatHalfSpace.boundarySpace`, `puncturedIncl`: the boundary of that manifold, the
  space `ℝ³ ∖ 0`, with its inclusion and two of its fields.
* `FloerAnalysis.FlatHalfSpace.cubeIncl`: a homeomorphism of `ℝ³` with the boundary of the
  half-space that is not immersed.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter FloerAnalysis.QuaternionModel

noncomputable section

namespace FloerAnalysis.FlatHalfSpace

variable {U : TopologicalSpace.Opens (EuclideanHalfSpace 4)}

/-- The charts of an open subset are its inclusion. -/
theorem atlas_eq (U : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :
    ∀ e ∈ atlas (EuclideanHalfSpace 4) U, ⇑e = (Subtype.val : U → EuclideanHalfSpace 4) := by
  intro e he
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  rw [mem_singleton_iff.1 hx]
  rfl

/-- The standard orientation. -/
def orientation (U : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :
    Manifold.Orientation (𝓡∂ 4) U :=
  Manifold.orientationOfAtlasEq (atlas_eq U)
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)

/-- A tangent vector, read in the half-space, depends continuously on it. -/
theorem continuous_coord :
    Continuous fun v : TangentBundle (𝓡∂ 4) U => (v.2 : EuclideanSpace ℝ (Fin 4)) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h := (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 4))
    (fun w : TangentBundle (𝓡∂ 4) U => w) (x₀ := v)).1 continuousAt_id
  refine h.2.congr ?_
  filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanHalfSpace 4) v.proj)] with w hw
  exact Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) (atlas_eq U) hw w.2

/-- The tangent vector with given coordinates depends continuously on the point and them. -/
theorem continuous_vector :
    Continuous fun p : U × EuclideanSpace ℝ (Fin 4) =>
      (⟨p.1, p.2⟩ : TangentBundle (𝓡∂ 4) U) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, continuousAt_snd.congr ?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanHalfSpace 4) p.1)] with q hq
  exact (Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) (atlas_eq U) hq q.2).symm

/-- Left multiplication by the quaternion `u x` on the tangent space at `x`. -/
def field (u : U → Fin 3 → ℝ) (x : U) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  mulUnit (u x)

/-- A continuous family of quaternions acts continuously on the tangent bundle. -/
theorem continuous_field {u : U → Fin 3 → ℝ} (hu : Continuous u) :
    Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) U =>
      (⟨p.2.1, field u p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) U) := by
  have hπ : Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) U => p.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hu' : ∀ i, Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) U => u p.2.1 i := fun i =>
    (continuous_apply i).comp (hu.comp hπ)
  have hc := (continuous_coord (U := U)).comp (continuous_snd (X := ℝ))
  refine continuous_vector.comp (hπ.prodMk ?_)
  exact (((hu' 0).smul (mulI.continuous.comp hc)).add ((hu' 1).smul (mulJ.continuous.comp hc))).add
    ((hu' 2).smul (mulK.continuous.comp hc))

/-- A complex frame of such a field has the standard orientation. -/
theorem orientation_field (u : U → Fin 3 → ℝ) (x : U)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x))
    (h1 : b 1 = field u x (b 0)) (h3 : b 3 = field u x (b 2)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (orientation U).toFun x := by
  let B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b
  rw [Basis.orientation_reindex]
  change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) _
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  refine congrArg _ (?_ : B.orientation = _)
  have hne : det4 B ≠ 0 := isUnit_iff_ne_zero.1 <|
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
      ⟨B.linearIndependent, B.span_eq⟩
  exact ((Basis.orientation_eq_iff_det_pos _ _).2 (det4_pos _ B h1 h3 hne)).symm

/-- A point with first coordinate zero is a boundary point. -/
theorem not_isInteriorPoint (x : U) (hx : x.1.val 0 = 0) : ¬ (𝓡∂ 4).IsInteriorPoint x := by
  intro h
  change extChartAt (𝓡∂ 4) x x ∈ interior (Set.range (𝓡∂ 4)) at h
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    atlas_eq U _ (chart_mem_atlas (EuclideanHalfSpace 4) x)] at h
  exact lt_irrefl (0 : ℝ) (lt_of_lt_of_eq h hx)

/-- A point with first coordinate positive is an interior point. -/
theorem isInteriorPoint (x : U) (hx : 0 < x.1.val 0) : (𝓡∂ 4).IsInteriorPoint x := by
  change extChartAt (𝓡∂ 4) x x ∈ interior (Set.range (𝓡∂ 4))
  rwa [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt,
    OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    atlas_eq U _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]

/-- The vector `(0, y)` of `ℝ⁴`. -/
def embed : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[0, y 0, y 1, y 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The coordinates of `(0, y)`. -/
theorem embed_apply (y : EuclideanSpace ℝ (Fin 3)) : embed y = !₂[0, y 0, y 1, y 2] := rfl

/-- The inclusion `y ↦ (0, y)` of `ℝ³` as the boundary of the half-space. -/
def boundaryIncl (y : EuclideanSpace ℝ (Fin 3)) :
    (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :=
  ⟨⟨embed y, by simp [embed_apply]⟩, trivial⟩

/-- Its differential is `v ↦ (0, v)`. -/
theorem mfderiv_boundaryIncl (y : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl y = embed := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · exact ((embed.continuous.subtype_mk _).subtype_mk fun _ => trivial).continuousAt
  · have e : writtenInExtChartAt (𝓡 3) (𝓡∂ 4) y boundaryIncl = embed := by
      funext z
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) (boundaryIncl y))]
      simp [boundaryIncl, chartAt_self_eq]
    rw [e]
    exact embed.hasFDerivWithinAt

/-- A constant field of `ℝ³` other than zero is a relative vector field. -/
theorem isRelativeVectorField_const {c : EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => c) := by
  refine ⟨(tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
    (continuous_id.prodMk continuous_const), fun _ => hc, fun q hq => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
  exact absurd hq (Set.notMem_empty q)

/-- The last three coordinates of a vector of `ℝ⁴`. -/
def imagPart : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 1, x 2, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The coordinates of the imaginary part. -/
theorem imagPart_apply (x : EuclideanSpace ℝ (Fin 4)) : imagPart x = !₂[x 1, x 2, x 3] := rfl

/-- The half-space without its axis. -/
def punctured : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨{p | imagPart p.val ≠ 0},
    isOpen_ne_fun (imagPart.continuous.comp continuous_subtype_val) continuous_const⟩

/-- The point `(0, n)` over a point `n` of the unit sphere. -/
def equator (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : punctured :=
  ⟨⟨embed n, by simp [embed_apply]⟩, fun h => ne_zero_of_mem_unit_sphere n <| by
    have h' : imagPart (embed n.1) = (0 : EuclideanSpace ℝ (Fin 3)) := h
    ext i
    fin_cases i
    · simpa [imagPart_apply, embed_apply] using congrArg
        (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    · simpa [imagPart_apply, embed_apply] using congrArg
        (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    · simpa [imagPart_apply, embed_apply] using congrArg
        (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'⟩

/-- It depends continuously on the point of the sphere. -/
theorem continuous_equator : Continuous equator :=
  ((embed.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- It is a boundary point. -/
theorem not_isInteriorPoint_equator (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ (𝓡∂ 4).IsInteriorPoint (equator n) :=
  not_isInteriorPoint _ rfl

/-- The unit vector `v / |v|` at the point `(p₀, v)`. -/
def direction (x : punctured) : Fin 3 → ℝ :=
  fun i => imagPart x.1.val i / ‖imagPart x.1.val‖

/-- It has norm one. -/
theorem direction_norm (x : punctured) :
    direction x 0 ^ 2 + direction x 1 ^ 2 + direction x 2 ^ 2 = 1 := by
  have hne : ‖imagPart x.1.val‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  have h := EuclideanSpace.norm_sq_eq (imagPart x.1.val)
  rw [Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [direction, div_pow, ← add_div, ← h]
  exact div_self (pow_ne_zero 2 hne)

/-- It depends continuously on the point. -/
theorem continuous_direction : Continuous direction := by
  have hv : Continuous fun x : punctured => imagPart x.1.val :=
    imagPart.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact continuous_pi fun i => ((EuclideanSpace.proj i).continuous.comp hv).div hv.norm
    fun x => norm_ne_zero_iff.2 x.2

/-- Over a point of the sphere the direction is that point. -/
theorem direction_equator (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    direction (equator n) = fun i => n.1 i := by
  have h : imagPart (equator n).1.val = n.1 := by
    ext i
    fin_cases i <;> simp [imagPart_apply, equator, embed_apply]
  funext i
  simp only [direction, h, norm_eq_of_mem_sphere, div_one]

/-- The inclusion `y ↦ (1, y)` of `ℝ³` as a hyperplane in the interior of the half-space. -/
def innerIncl (y : EuclideanSpace ℝ (Fin 3)) :
    (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :=
  ⟨⟨EuclideanSpace.single 0 1 + embed y, by simp [embed_apply]⟩, trivial⟩

/-- Its differential is `v ↦ (0, v)`. -/
theorem mfderiv_innerIncl (y : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) innerIncl y = embed := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · exact (((embed.continuous.const_add _).subtype_mk _).subtype_mk
      fun _ => trivial).continuousAt
  · have e : writtenInExtChartAt (𝓡 3) (𝓡∂ 4) y innerIncl =
        fun z => EuclideanSpace.single 0 1 + embed z := by
      funext z
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) (innerIncl y))]
      simp [innerIncl, chartAt_self_eq]
    rw [e]
    exact (embed.hasFDerivAt.const_add _).hasFDerivWithinAt

/-- A point of the hyperplane is interior. -/
theorem isInteriorPoint_innerIncl (y : EuclideanSpace ℝ (Fin 3)) :
    (𝓡∂ 4).IsInteriorPoint (innerIncl y) :=
  isInteriorPoint _ (by simp [innerIncl, embed_apply])

/-- The space `ℝ³ ∖ 0`. -/
def boundarySpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The charts of `ℝ³ ∖ 0` are its inclusion. -/
theorem atlas_boundarySpace :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) boundarySpace,
      ⇑e = (Subtype.val : boundarySpace → EuclideanSpace ℝ (Fin 3)) := by
  intro e he
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  rw [mem_singleton_iff.1 hx]
  rfl

/-- The imaginary part of `(0, y)` is `y`. -/
theorem imagPart_embed (y : EuclideanSpace ℝ (Fin 3)) : imagPart (embed y) = y := by
  ext i
  fin_cases i <;> simp [imagPart_apply, embed_apply]

/-- The inclusion `y ↦ (0, y)` of `ℝ³ ∖ 0` as the boundary of the half-space without its axis. -/
def puncturedIncl (y : boundarySpace) : punctured :=
  ⟨⟨embed y.1, by simp [embed_apply]⟩, fun h => y.2 <| by
    have h' : imagPart (embed y.1) = 0 := h
    rwa [imagPart_embed] at h'⟩

/-- It is continuous. -/
theorem continuous_puncturedIncl : Continuous puncturedIncl :=
  ((embed.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- It is smooth. -/
theorem contMDiff_puncturedIncl : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ puncturedIncl := by
  refine contMDiff_iff.2 ⟨continuous_puncturedIncl, fun x y => ?_⟩
  refine embed.contDiff.contDiffOn.congr fun z hz => ?_
  simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
    atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]
  change embed ((extChartAt (𝓡 3) x).symm z).1 = embed z
  refine congrArg embed ?_
  have := (extChartAt (𝓡 3) x).right_inv hz.1
  simpa [atlas_boundarySpace _ (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x)] using this

/-- Its differential is `v ↦ (0, v)`. -/
theorem mfderiv_puncturedIncl (y : boundarySpace) :
    mfderiv (𝓡 3) (𝓡∂ 4) puncturedIncl y = embed := by
  refine HasMFDerivAt.mfderiv ⟨continuous_puncturedIncl.continuousAt, ?_⟩
  have e : writtenInExtChartAt (𝓡 3) (𝓡∂ 4) y puncturedIncl =ᶠ[𝓝[range (𝓡 3)] extChartAt (𝓡 3) y y]
      embed := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 3) y] with z hz
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) (puncturedIncl y))]
    change embed ((extChartAt (𝓡 3) y).symm z).1 = embed z
    refine congrArg embed ?_
    simpa [atlas_boundarySpace _ (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y)] using
      (extChartAt (𝓡 3) y).right_inv hz
  exact embed.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq e
    (e.self_of_nhdsWithin (mem_range_self _))

/-- Its image is the set of the points with first coordinate zero, which is closed. -/
theorem isClosedEmbedding_puncturedIncl : Topology.IsClosedEmbedding puncturedIncl := by
  have hr : range puncturedIncl = {x : punctured | x.1.val 0 = 0} := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      simp [puncturedIncl, embed_apply]
    · refine ⟨⟨imagPart x.1.val, x.2⟩, Subtype.ext (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> simp [puncturedIncl, embed_apply, imagPart_apply, show x.1.val 0 = 0 from hx]
  refine ⟨?_, hr ▸ isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)) continuous_const⟩
  exact Topology.IsEmbedding.of_comp continuous_puncturedIncl
    (imagPart.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
    ((funext fun y => imagPart_embed y.1 :
      (fun x : punctured => imagPart x.1.val) ∘ puncturedIncl = Subtype.val) ▸
        Topology.IsEmbedding.subtypeVal)

/-- A continuous map without zeros is a relative vector field of `ℝ³ ∖ 0`. -/
theorem isRelativeVectorField_boundarySpace {c : boundarySpace → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous c) (h0 : ∀ y, c y ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (M := boundarySpace) c := by
  refine ⟨continuous_iff_continuousAt.2 fun p => ?_, h0, fun q hq => ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, hc.continuousAt.congr ?_⟩
    filter_upwards [continuousAt_id.preimage_mem_nhds
      (chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) p)] with q hq
    exact (Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡 3) (π := Subtype.val)
      atlas_boundarySpace hq (c q)).symm
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (Set.notMem_empty q)

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EuclideanSpace ℝ (Fin 4)}

/-- A smooth map into `ℝ⁴` with values in the half-space is a smooth map into the half-space. -/
theorem contMDiff_mk (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, 0 ≤ f x 0) :
    ContMDiff 𝓘(ℝ, E) (𝓡∂ 4) ∞ fun x =>
      (⟨⟨f x, h0 x⟩, trivial⟩ : (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))) := by
  refine contMDiff_iff.2 ⟨(hf.continuous.subtype_mk _).subtype_mk fun _ => trivial, fun x y => ?_⟩
  refine hf.contDiffOn.congr fun z _ => ?_
  simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
    atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]
  simp [chartAt_self_eq]

/-- Its differential is that of the map into `ℝ⁴`. -/
theorem mfderiv_mk {f' : E →L[ℝ] EuclideanSpace ℝ (Fin 4)} {x : E} (hf : HasFDerivAt f f' x)
    (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x 0) :
    mfderiv 𝓘(ℝ, E) (𝓡∂ 4) (fun x =>
      (⟨⟨f x, h0 x⟩, trivial⟩ : (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)))) x = f' := by
  refine HasMFDerivAt.mfderiv ⟨((hc.subtype_mk _).subtype_mk fun _ => trivial).continuousAt, ?_⟩
  refine hf.hasFDerivWithinAt.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) ?_
  · simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) _)]
    simp [chartAt_self_eq]
  · simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) _)]
    simp [chartAt_self_eq]

end Maps

/-- The map `y ↦ (0, y₀³, y₁, y₂)`, a homeomorphism of `ℝ³` with the boundary of the half-space that
is not immersed. -/
def cubeIncl (y : EuclideanSpace ℝ (Fin 3)) :
    (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :=
  boundaryIncl !₂[y 0 ^ 3, y 1, y 2]

/-- It is smooth. -/
theorem contMDiff_cubeIncl : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ cubeIncl :=
  contMDiff_mk (embed.contDiff.comp
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- Its differential is `v ↦ (0, 3 y₀² v₀, v₁, v₂)`. -/
theorem mfderiv_cubeIncl (y v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) cubeIncl y v = embed !₂[3 * y 0 ^ 2 * v 0, v 1, v 2] := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[3 * y 0 ^ 2 * v 0, v 1, v 2]
      map_add' := fun x z => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hp (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasStrictFDerivAt (x := y)
  have hD : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => !₂[z 0 ^ 3, z 1, z 2]) D y := by
    refine (hasStrictFDerivAt_euclidean.2 fun i => ?_).hasFDerivAt
    fin_cases i
    · exact ((hp 0).pow 3).congr_fderiv (by ext v; simp [D])
    · exact (hp 1).congr_fderiv (by ext v; simp [D])
    · exact (hp 2).congr_fderiv (by ext v; simp [D])
  exact DFunLike.congr_fun (mfderiv_mk (embed.hasFDerivAt.comp y hD) (by fun_prop) _) v

end FloerAnalysis.FlatHalfSpace
