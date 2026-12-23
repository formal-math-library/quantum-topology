/-
Smooth manifolds by atlases of charts onto open subsets of a Euclidean space or of a half-space.
-/
import Canon.Lemmas.Checks.LastCoordinateCharts
import Canon.Lemmas.TopManifold.Boundary
import Canon.Skein.Relative.Surface

/-!
# Smooth atlases with charts of two types

The source calls a homeomorphism `Φ : U → V` from an open subset of `X` a chart if `V` is open in
`ℝⁿ` (type (i)), or if `V` is open in the half-space `xₙ ≥ 0` and meets the hyperplane `xₙ = 0`
(type (ii)).  A smooth manifold is a second countable Hausdorff space with charts which cover it
and whose changes of coordinates are smooth.  Mathlib charts a manifold with boundary over a
half-space alone, which is cut out by the first coordinate.  The notions are the same.

## Main results

* `Checks.SmoothAtlas.IsSmoothAtlas.exists_isManifold`: a smooth atlas of the source gives a smooth
  structure in Mathlib's sense for which its charts are diffeomorphisms onto their images.
* `Checks.SmoothAtlas.IsSmoothAtlas.contMDiff_id`: there is only one such structure.
* `Checks.SmoothAtlas.exists_isSmoothAtlas`: every smooth structure arises in this way.
* `Checks.SmoothAtlas.exists_isSurface_iff`, `Checks.SmoothAtlas.mem_boundary_iff`: surfaces and
  their boundary points in the source's form.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SmoothAtlas

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- A chart of the source: a homeomorphism from an open subset of `X` onto an open subset of `ℝⁿ`,
or onto an open subset of the half-space `xₙ ≥ 0` which meets the hyperplane `xₙ = 0`. -/
structure IsChart (e : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))) : Prop where
  isOpen_source : IsOpen e.source
  continuousOn : ContinuousOn e e.source
  continuousOn_symm : ContinuousOn e.symm e.target
  target : IsOpen e.target ∨
    (∃ W, IsOpen W ∧ e.target = W ∩ {y | 0 ≤ y (Fin.last m)}) ∧ ∃ y ∈ e.target, y (Fin.last m) = 0

/-- A smooth atlas of the source: charts which cover `X`, with smooth changes of coordinates. -/
structure IsSmoothAtlas (A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1))))) : Prop where
  isChart : ∀ e ∈ A, IsChart e
  exists_mem_source : ∀ x, ∃ e ∈ A, x ∈ e.source
  contDiffOn : ∀ e ∈ A, ∀ e' ∈ A,
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e '' (e.source ∩ e'.source))

/-- The charts of `A` are diffeomorphisms onto their images for the smooth structure `c`. -/
def IsCompatible (A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))))
    (_c : ChartedSpace (EuclideanHalfSpace (m + 1)) X) : Prop :=
  ∀ e ∈ A, ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ e.symm e.target

/-- The isometry of `ℝⁿ` which reverses the order of the coordinates. -/
def flip (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm

/-- The coordinates of `flip m y` are those of `y` in the opposite order. -/
theorem flip_apply (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    flip m y i = y i.rev := rfl

/-- The inverse of `flip m` reverses the order of the coordinates too. -/
theorem flip_symm_apply (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    (flip m).symm y i = y i.rev := by
  conv_rhs => rw [← (flip m).apply_symm_apply y, flip_apply, Fin.rev_rev]

/-- Near each point of its domain the chart `ψ` over the half-space is the chart `e` of the source
followed by the reversal of the coordinates and a translation. -/
def IsRead (e : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1))))
    (ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)))
    (c : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  ψ.source ⊆ e.source ∧ ∀ x ∈ ψ.source, (ψ x).1 = flip m (e x) + c

/-- The point of the half-space that belongs to a vector `y` with `0 ≤ y 0` is `y` itself. -/
theorem halfSpace_symm_val {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : 0 ≤ y 0) :
    ((𝓡∂ (m + 1)).symm y).1 = y :=
  (𝓡∂ (m + 1)).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy)

/-- Reading a chart of the source over the half-space. -/
theorem exists_isRead_of_isOpen {e : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))}
    (he : IsChart e) {N : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hN : IsOpen N)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : ∀ y ∈ e.target ∩ N, 0 ≤ (flip m y + c) 0)
    (hT : IsOpen {h : EuclideanHalfSpace (m + 1) | (flip m).symm (h.1 - c) ∈ e.target ∩ N}) :
    ∃ ψ, IsRead e ψ c ∧ ψ.source = e.source ∩ e ⁻¹' N := by
  have hval : ∀ x ∈ e.source ∩ e ⁻¹' N,
      ((𝓡∂ (m + 1)).symm (flip m (e x) + c)).1 = flip m (e x) + c := fun x hx =>
    halfSpace_symm_val (hc _ ⟨e.map_source hx.1, hx.2⟩)
  refine ⟨{ toFun := fun x => (𝓡∂ (m + 1)).symm (flip m (e x) + c)
            invFun := fun h => e.symm ((flip m).symm (h.1 - c))
            source := e.source ∩ e ⁻¹' N
            target := {h | (flip m).symm (h.1 - c) ∈ e.target ∩ N}
            map_source' := fun x hx => ?_
            map_target' := fun h hh => ⟨e.map_target hh.1, ?_⟩
            left_inv' := fun x hx => ?_
            right_inv' := fun h hh => ?_
            open_source := he.continuousOn.isOpen_inter_preimage he.isOpen_source hN
            open_target := hT
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, ⟨inter_subset_left, hval⟩, rfl⟩
  · rw [mem_ofPred_eq, hval x hx, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨e.map_source hx.1, hx.2⟩
  · rw [mem_preimage, e.right_inv hh.1]
    exact hh.2
  · rw [hval x hx, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply, e.left_inv hx.1]
  · refine Subtype.ext ?_
    rw [e.right_inv hh.1, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel,
      halfSpace_symm_val h.2]
  · exact (𝓡∂ (m + 1)).continuous_symm.comp_continuousOn
      (((flip m).continuous.comp_continuousOn (he.continuousOn.mono inter_subset_left)).add
        continuousOn_const)
  · exact he.continuousOn_symm.comp
      ((flip m).symm.continuous.comp (continuous_subtype_val.sub continuous_const)).continuousOn
      fun h hh => hh.1

/-- Every point in the domain of a chart of the source lies in the domain of a chart over the
half-space which reads it. -/
theorem exists_isRead {e : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))} (he : IsChart e)
    {x : X} (hx : x ∈ e.source) : ∃ ψ c, IsRead e ψ c ∧ x ∈ ψ.source := by
  have hcont : ∀ c : EuclideanSpace ℝ (Fin (m + 1)),
      Continuous fun h : EuclideanHalfSpace (m + 1) => (flip m).symm (h.1 - c) := fun c =>
    (flip m).symm.continuous.comp (continuous_subtype_val.sub continuous_const)
  rcases he.target with ho | ⟨⟨W, hW, hWt⟩, -⟩
  · let c : EuclideanSpace ℝ (Fin (m + 1)) :=
      EuclideanSpace.single 0 (1 - e x (Fin.last m))
    have hN : IsOpen {y : EuclideanSpace ℝ (Fin (m + 1)) | e x (Fin.last m) - 1 < y (Fin.last m)} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)
    obtain ⟨ψ, hψ, hs⟩ := exists_isRead_of_isOpen he hN (c := c) (fun y hy => by
      have h1 : e x (Fin.last m) - 1 < y (Fin.last m) := hy.2
      have h2 : (flip m y + c) 0 = y (Fin.last m) + (1 - e x (Fin.last m)) := by
        simp [c, flip_apply]
      rw [h2]; linarith) ((ho.inter hN).preimage (hcont c))
    exact ⟨ψ, c, hψ, hs ▸ ⟨hx, by simp⟩⟩
  · obtain ⟨ψ, hψ, hs⟩ := exists_isRead_of_isOpen he isOpen_univ (c := 0) (fun y hy => by
      have h1 : 0 ≤ y (Fin.last m) := (hWt ▸ hy.1 : y ∈ W ∩ {y | 0 ≤ y (Fin.last m)}).2
      simpa [flip_apply] using h1) (by
      have h2 : {h : EuclideanHalfSpace (m + 1) | (flip m).symm (h.1 - 0) ∈ e.target ∩ univ} =
          (fun h : EuclideanHalfSpace (m + 1) => (flip m).symm (h.1 - 0)) ⁻¹' W := by
        ext h
        have h3 : 0 ≤ ((flip m).symm (h.1 - 0)) (Fin.last m) := by
          simpa [flip_symm_apply] using h.2
        rw [mem_ofPred_eq, hWt, inter_univ]
        exact ⟨fun h => h.1, fun h => ⟨h, h3⟩⟩
      rw [h2]
      exact hW.preimage (hcont 0))
    exact ⟨ψ, 0, hψ, hs ▸ ⟨hx, mem_univ _⟩⟩

/-- A chart read over the half-space, seen from the chart of the source. -/
theorem IsRead.symm_apply {e : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))}
    {ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1))} (h : IsRead e ψ c) {x : X} (hx : x ∈ ψ.source) :
    (flip m).symm ((ψ x).1 - c) = e x := by
  rw [h.2 x hx, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]

/-- A map is smooth if near each point it is a smooth map to `ℝⁿ` followed by a smooth map. -/
theorem contMDiff_of_forall_exists {Y : Type*} [TopologicalSpace Y]
    (c : ChartedSpace (EuclideanHalfSpace (m + 1)) X)
    (c' : ChartedSpace (EuclideanHalfSpace (m + 1)) Y) {f : X → Y}
    (h : ∀ x, ∃ (e : X → EuclideanSpace ℝ (Fin (m + 1))) (g : EuclideanSpace ℝ (Fin (m + 1)) → Y)
      (U : Set X) (V : Set (EuclideanSpace ℝ (Fin (m + 1)))), U ∈ 𝓝 x ∧ MapsTo e U V ∧
        ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ e U ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ g V ∧
        ∀ z ∈ U, f z = g (e z)) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f := fun x => by
  obtain ⟨e, g, U, V, hU, hm, he, hg, hf⟩ := h x
  exact ((hg.comp he hm).contMDiffAt hU).congr_of_eventuallyEq (by filter_upwards [hU] using hf)

namespace IsSmoothAtlas

variable {A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1))))} (hA : IsSmoothAtlas A)

include hA in
/-- Every point lies in the domain of a chart over the half-space which reads a chart of the atlas.
-/
theorem exists_chart (x : X) :
    ∃ ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)),
      x ∈ ψ.source ∧ ∃ e ∈ A, ∃ c, IsRead e ψ c := by
  obtain ⟨e, he, hx⟩ := hA.exists_mem_source x
  obtain ⟨ψ, c, hψ, hxψ⟩ := exists_isRead (hA.isChart e he) hx
  exact ⟨ψ, hxψ, e, he, c, hψ⟩

/-- The charts over the half-space which read a smooth atlas of the source. -/
abbrev chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) X where
  atlas := {ψ | ∃ e ∈ A, ∃ c, IsRead e ψ c}
  chartAt x := (hA.exists_chart x).choose
  mem_chart_source x := (hA.exists_chart x).choose_spec.1
  chart_mem_atlas x := (hA.exists_chart x).choose_spec.2

/-- The charts over the half-space make `X` a smooth manifold. -/
theorem isManifold :
    letI := hA.chartedSpace
    IsManifold (𝓡∂ (m + 1)) ∞ X := by
  let _ := hA.chartedSpace
  refine isManifold_of_contDiffOn (𝓡∂ (m + 1)) ∞ X ?_
  rintro ψ ψ' ⟨e, he, c, hψ⟩ ⟨e', he', c', hψ'⟩
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) => (flip m).symm (y - c) :=
    (flip m).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) => flip m y + c' :=
    (flip m).contDiff.add contDiff_const
  have key : ∀ y ∈ (𝓡∂ (m + 1)).symm ⁻¹' (ψ.symm ≫ₕ ψ').source ∩ range (𝓡∂ (m + 1)),
      ∃ x ∈ ψ.source ∩ ψ'.source, (flip m).symm (y - c) = e x ∧
        ((𝓡∂ (m + 1)) ∘ ψ.symm ≫ₕ ψ' ∘ (𝓡∂ (m + 1)).symm) y = flip m (e' x) + c' := by
    rintro y ⟨hy, z, rfl⟩
    rw [mem_preimage, (𝓡∂ (m + 1)).left_inv, OpenPartialHomeomorph.trans_source] at hy
    refine ⟨ψ.symm z, ⟨ψ.map_target hy.1, hy.2⟩, ?_, ?_⟩
    · rw [← hψ.symm_apply (ψ.map_target hy.1), ψ.right_inv hy.1]
      rfl
    · rw [← hψ'.2 _ hy.2]
      simp only [Function.comp_apply, (𝓡∂ (m + 1)).left_inv]
      rfl
  refine (h2.comp_contDiffOn ((hA.contDiffOn e he e' he').comp h1.contDiffOn fun y hy => ?_)).congr
    fun y hy => ?_
  · obtain ⟨x, hx, h, -⟩ := key y hy
    exact ⟨x, ⟨hψ.1 hx.1, hψ'.1 hx.2⟩, h.symm⟩
  · obtain ⟨x, hx, h, h'⟩ := key y hy
    rw [h']
    show _ = flip m (e' (e.symm ((flip m).symm (y - c)))) + c'
    rw [h, e.left_inv (hψ.1 hx.1)]

/-- For this smooth structure the charts of the atlas are diffeomorphisms onto their images. -/
theorem isCompatible : IsCompatible A hA.chartedSpace := by
  let _ := hA.chartedSpace
  have := hA.isManifold
  intro e he
  have hread : ∀ x ∈ e.source, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ X, ∃ c,
      IsRead e ψ c ∧ x ∈ ψ.source := fun x hx => by
    obtain ⟨ψ, c, hψ, hxψ⟩ := exists_isRead (hA.isChart e he) hx
    exact ⟨ψ, IsManifold.subset_maximalAtlas ⟨e, he, c, hψ⟩, c, hψ, hxψ⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨ψ, hm, c, hψ, hxψ⟩ := hread x hx
    have h1 : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun z => (𝓡∂ (m + 1)) (ψ z)) x :=
      (𝓡∂ (m + 1)).contMDiff.contMDiffAt.comp x
        ((contMDiffOn_of_mem_maximalAtlas hm).contMDiffAt (ψ.open_source.mem_nhds hxψ))
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) => (flip m).symm (y - c) :=
      (flip m).symm.contDiff.comp (contDiff_id.sub contDiff_const)
    refine ((h2.contMDiff.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [ψ.open_source.mem_nhds hxψ] with z hz
    exact (hψ.symm_apply hz).symm
  · obtain ⟨ψ, hm, c, hψ, hxψ⟩ := hread _ (e.map_target hy)
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) => flip m y + c :=
      (flip m).contDiff.add contDiff_const
    have hT : e.target ∩ e.symm ⁻¹' ψ.source ∈ 𝓝[e.target] y :=
      Filter.inter_mem self_mem_nhdsWithin
        ((hA.isChart e he).continuousOn_symm y hy (ψ.open_source.mem_nhds hxψ))
    have hv : ∀ z ∈ e.target ∩ e.symm ⁻¹' ψ.source,
        (𝓡∂ (m + 1)) (ψ (e.symm z)) = flip m z + c := fun z hz =>
      (hψ.2 _ hz.2).trans (by rw [e.right_inv hz.1])
    have h3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞
        (fun z => ψ.symm ((𝓡∂ (m + 1)).symm (flip m z + c))) (e.target ∩ e.symm ⁻¹' ψ.source) := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
        ((𝓡∂ (m + 1)).contMDiffOn_symm.comp h2.contMDiff.contMDiffOn fun z hz => ?_) fun z hz => ?_
      · exact ⟨_, hv z hz⟩
      · rw [mem_preimage, ← hv z hz, (𝓡∂ (m + 1)).left_inv]
        exact ψ.map_source hz.2
    refine (((h3 y ⟨hy, hxψ⟩).congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin hT)
    · rw [← hv z hz, (𝓡∂ (m + 1)).left_inv, ψ.left_inv hz.2]
    · rw [← hv y ⟨hy, hxψ⟩, (𝓡∂ (m + 1)).left_inv, ψ.left_inv hxψ]

include hA in
/-- **A smooth atlas of the source gives a smooth structure over the half-space**, for which its
charts are diffeomorphisms onto their images. -/
theorem exists_isManifold :
    ∃ c : ChartedSpace (EuclideanHalfSpace (m + 1)) X,
      IsManifold (𝓡∂ (m + 1)) ∞ X ∧ IsCompatible A c :=
  ⟨hA.chartedSpace, hA.isManifold, hA.isCompatible⟩

include hA in
/-- **There is only one such smooth structure**: the identity is smooth from one to another. -/
theorem contMDiff_id {c c' : ChartedSpace (EuclideanHalfSpace (m + 1)) X}
    (h : IsCompatible A c) (h' : IsCompatible A c') :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡∂ (m + 1)) X _ c _ _ _ _ _ (𝓡∂ (m + 1)) X _ c' ∞ id := by
  refine contMDiff_of_forall_exists c c' fun x => ?_
  obtain ⟨e, he, hx⟩ := hA.exists_mem_source x
  exact ⟨e, e.symm, e.source, e.target, (hA.isChart e he).isOpen_source.mem_nhds hx,
    fun z hz => e.map_source hz, (h e he).1, (h' e he).2, fun z hz => (e.left_inv hz).symm⟩

end IsSmoothAtlas

/-- Charts which are diffeomorphisms onto their images for one smooth structure have smooth changes
of coordinates. -/
theorem IsCompatible.contDiffOn {A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1))))}
    {c : ChartedSpace (EuclideanHalfSpace (m + 1)) X} (h : IsCompatible A c)
    {e e' : PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))} (he : e ∈ A) (he' : e' ∈ A) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e '' (e.source ∩ e'.source)) := by
  refine contMDiffOn_iff_contDiffOn.1 ((h e' he').1.comp ((h e he).2.mono ?_) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, e.left_inv hx.1]
    exact hx.2

/-- A chart over the half-space, as a chart of the source. -/
def toPartialEquiv (ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) :
    PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1))) :=
  (ψ.extend (𝓡∂ (m + 1))).trans (flip m).symm.toEquiv.toPartialEquiv

/-- Read as a chart of the source, a chart over the half-space keeps its domain. -/
theorem toPartialEquiv_source (ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) :
    (toPartialEquiv ψ).source = ψ.source := by
  simp [toPartialEquiv]

/-- The image of this chart consists of the vectors with `0 ≤ xₙ` which the reversal of the
coordinates carries into the image of `ψ`. -/
theorem mem_toPartialEquiv_target (ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    y ∈ (toPartialEquiv ψ).target ↔
      (𝓡∂ (m + 1)).symm (flip m y) ∈ ψ.target ∧ 0 ≤ y (Fin.last m) := by
  have h : flip m y ∈ range (𝓡∂ (m + 1)) ↔ 0 ≤ y (Fin.last m) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact Iff.rfl
  rw [← h]
  simp [toPartialEquiv, and_comm]

/-- A chart over the half-space, read in this way, is a chart of the source. -/
theorem isChart_toPartialEquiv (ψ : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) :
    IsChart (toPartialEquiv ψ) where
  isOpen_source := toPartialEquiv_source ψ ▸ ψ.open_source
  continuousOn := by
    rw [toPartialEquiv_source]
    have h := ψ.continuousOn_extend (I := 𝓡∂ (m + 1))
    rw [ψ.extend_source] at h
    exact (flip m).symm.continuous.comp_continuousOn h
  continuousOn_symm := ψ.continuousOn_extend_symm.comp (flip m).continuous.continuousOn
    fun y hy => by simpa [toPartialEquiv] using hy
  target := by
    have hW : IsOpen {y | (𝓡∂ (m + 1)).symm (flip m y) ∈ ψ.target} :=
      ψ.open_target.preimage ((𝓡∂ (m + 1)).continuous_symm.comp (flip m).continuous)
    by_cases h0 : ∃ y ∈ (toPartialEquiv ψ).target, y (Fin.last m) = 0
    · exact Or.inr ⟨⟨_, hW, ext fun y => mem_toPartialEquiv_target ψ y⟩, h0⟩
    · have h : (toPartialEquiv ψ).target =
          {y | (𝓡∂ (m + 1)).symm (flip m y) ∈ ψ.target} ∩ {y | 0 < y (Fin.last m)} := by
        ext y
        refine ⟨fun hy => ?_, fun hy => (mem_toPartialEquiv_target ψ y).2 ⟨hy.1, hy.2.le⟩⟩
        have hy' := (mem_toPartialEquiv_target ψ y).1 hy
        exact ⟨hy'.1, hy'.2.lt_of_ne fun h => h0 ⟨y, hy, h.symm⟩⟩
      rw [h]
      exact Or.inl (hW.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)))

/-- **Every smooth structure over the half-space comes from a smooth atlas of the source.** -/
theorem exists_isSmoothAtlas [c : ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [IsManifold (𝓡∂ (m + 1)) ∞ X] :
    ∃ A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin (m + 1)))),
      IsSmoothAtlas A ∧ IsCompatible A c := by
  have h : IsCompatible (toPartialEquiv '' atlas (EuclideanHalfSpace (m + 1)) X) c := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have hm : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ X := IsManifold.subset_maximalAtlas hψ
    constructor
    · rw [toPartialEquiv_source]
      exact (flip m).symm.contDiff.contMDiff.comp_contMDiffOn (ψ.contMDiffOn_extend hm)
    · refine (contMDiffOn_extend_symm hm).comp (flip m).contDiff.contMDiff.contMDiffOn
        fun y hy => ?_
      have hy' := (mem_toPartialEquiv_target ψ y).1 hy
      exact ⟨_, hy'.1, (𝓡∂ (m + 1)).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact hy'.2)⟩
  refine ⟨_, ⟨?_, fun x => ⟨_, mem_image_of_mem _ (chart_mem_atlas _ x), ?_⟩,
    fun e he e' he' => h.contDiffOn he he'⟩, h⟩
  · rintro _ ⟨ψ, -, rfl⟩
    exact isChart_toPartialEquiv ψ
  · rw [toPartialEquiv_source]
    exact mem_chart_source _ x

/-- **Surfaces in the source's form**: a space carries the structure of a surface if and only if
it is second countable and Hausdorff and has a smooth atlas with charts of both types. -/
theorem exists_isSurface_iff :
    (∃ _ : ChartedSpace (EuclideanHalfSpace 2) X, FurtherTheory.IsSurface X) ↔
      SecondCountableTopology X ∧ T2Space X ∧
        ∃ A : Set (PartialEquiv X (EuclideanSpace ℝ (Fin 2))), IsSmoothAtlas A := by
  constructor
  · rintro ⟨_, h⟩
    have : IsManifold (𝓡∂ (1 + 1)) ∞ X := h.toIsManifold
    obtain ⟨A, hA, -⟩ := exists_isSmoothAtlas (X := X) (m := 1)
    exact ⟨h.toSecondCountableTopology, h.toT2Space, A, hA⟩
  · rintro ⟨_, _, A, hA⟩
    obtain ⟨c, hc, -⟩ := hA.exists_isManifold
    exact ⟨c, {}⟩

/-- **Boundary points in the source's form**: the points which a homeomorphism from an open
neighbourhood onto an open subset of the half-space `xₙ ≥ 0` sends to the hyperplane `xₙ = 0`. -/
theorem mem_boundary_iff [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {x : X} :
    x ∈ (𝓡∂ (m + 1)).boundary X ↔
      ∃ (U : Set X) (hx : x ∈ U)
        (V : Set {y : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ y (Fin.last m)}) (Φ : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧ (Φ ⟨x, hx⟩).1.1 (Fin.last m) = 0 :=
  TopManifold.boundary_eq_modelBoundary (n := m + 1) (X := X) ▸
    LastCoordinateCharts.mem_boundary_iff

end Checks.SmoothAtlas

end
