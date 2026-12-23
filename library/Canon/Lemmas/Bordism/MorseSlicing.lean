/-
Every adapted Morse function on a two-dimensional bordism has a slicing.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Calculus.Implicit

/-!
# Slicings of adapted Morse functions

An adapted Morse function on a two-dimensional bordism has finitely many critical points, on
pairwise distinct levels strictly between `0` and `1`.  Levels chosen between consecutive critical
values cut the bordism into slabs with one critical point each, and each of these levels, being
regular, is a compact set which is locally connected, so that it has finitely many connected
components.  Together with the description of the components of the two ends, this gives a
slicing of the function for any enumerations of the components of the ends.

## Main results

* `Manifold.eventually_not_isCriticalPoint`: non-degenerate critical points in the interior of a
  manifold are isolated.
* `Manifold.exists_isOpen_inter_preimage_subset_connectedComponentIn`: a regular level set is
  locally connected (implicit function theorem).
* `Manifold.finite_setOf_eq_connectedComponentIn`: a compact set which is locally connected in
  this sense has finitely many components.
* `Manifold.injective_and_range_image_collar_zero`: the components of the end of a collar are the
  images of the components of the end manifold.
* `BordismB.AdaptedMorseFunction.finite_setOf_isCriticalPoint`: finitely many critical points.
* `BordismB.AdaptedMorseFunction.finite_setOf_connectedComponentIn`: finitely many components of a
  regular level.
* `BordismB.AdaptedMorseFunction.exists_slicing_of_levels`: given regular levels which separate
  the critical points are the levels of a slicing.
* `BordismB.AdaptedMorseFunction.nonempty_slicing`: every adapted Morse function has a slicing.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

section Isolated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverse of the interior chart at a point is a local diffeomorphism at every point of the
target of the interior chart. -/
theorem isLocalDiffeomorphAt_interiorChartAt_symm (x : M) {y : E}
    (hy : y ∈ (interiorChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ (interiorChartAt I x).symm
      (interiorChartAt I x).symm.source :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  have h2 : ContMDiffOn I 𝓘(ℝ, E) ∞ (interiorChartAt I x).symm.symm
      (interiorChartAt I x).symm.target :=
    contMDiffOn_extChartAt.mono fun z hz => by simpa using hz.1
  exact isLocalDiffeomorphAt_of_contMDiffOn h1 h2 hy

/-- A real function which is smooth near an interior point `x` is, read in the preferred chart
at `x`, smooth near the image of `x`. -/
theorem eventually_contDiffAt_comp_extChartAt_symm {f : M → ℝ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) (hx : I.IsInteriorPoint x) :
    ∀ᶠ y in 𝓝 (extChartAt I x x), ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) y := by
  have hxψ : x ∈ (interiorChartAt I x).source := mem_interiorChartAt_source_self hx
  have hy₀ : extChartAt I x x ∈ (interiorChartAt I x).target :=
    (interiorChartAt I x).map_source hxψ
  have hc : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) :=
    tendsto_extChartAt_symm x
  filter_upwards [(interiorChartAt I x).open_target.mem_nhds hy₀, hc.eventually hf] with y hy hfy
  have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      (mem_of_superset ((interiorChartAt I x).open_target.mem_nhds hy) inter_subset_left)
  exact (hfy.comp y h1).contDiffAt

/-- **Non-degenerate critical points are isolated.**  Near a non-degenerate critical point in
the interior of a manifold, a smooth real function has no other critical point. -/
theorem eventually_not_isCriticalPoint [FiniteDimensional ℝ E] {f : M → ℝ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) (hx : I.IsInteriorPoint x)
    (hnd : IsNondegenerateCriticalPointB I f x) :
    ∀ᶠ y in 𝓝[≠] x, ¬ IsCriticalPoint I f y := by
  have hxψ : x ∈ (interiorChartAt I x).source := mem_interiorChartAt_source_self hx
  have hy₀ : extChartAt I x x ∈ (interiorChartAt I x).target :=
    (interiorChartAt I x).map_source hxψ
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = f ∘ (extChartAt I x).symm := ⟨_, rfl⟩
  have hgsm : ∀ᶠ y in 𝓝 (extChartAt I x x), ContDiffAt ℝ ∞ g y := by
    rw [hg]
    exact eventually_contDiffAt_comp_extChartAt_symm hf hx
  have hg0 : ContDiffAt ℝ ∞ g (extChartAt I x x) := hgsm.self_of_nhds
  have hnd' := (isNondegenerateCriticalPoint_iff_of_eventuallyEq (I := I) (f := f) (x := x)
    (g := g) hx (hg0.of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hg])).1 hnd
  -- the derivative of `g` is locally injective at the image of `x`
  have hG : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (extChartAt I x x))
      (extChartAt I x x) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) (extChartAt I x x) :=
      hg0.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hker : LinearMap.ker
      (fderiv ℝ (fderiv ℝ g) (extChartAt I x x) : E →ₗ[ℝ] E →L[ℝ] ℝ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    by_contra hne
    obtain ⟨v, hv⟩ := hnd'.2 u hne
    have hu' : fderiv ℝ (fderiv ℝ g) (extChartAt I x x) u = 0 := hu
    exact hv (by rw [hu']; rfl)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hne : ∀ᶠ z in 𝓝[≠] (extChartAt I x x), fderiv ℝ g z ≠ 0 :=
    hG.eventually_ne ⟨K, hK⟩
  -- transfer to the manifold
  have htend : Tendsto (extChartAt I x) (𝓝[≠] x) (𝓝[≠] (extChartAt I x x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_extChartAt (I := I) x).tendsto.mono_left nhdsWithin_le_nhds) ?_
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ (extChartAt I x).source :=
      nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) x)
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyx
    intro h2
    exact hyx ((extChartAt I x).injOn hy (mem_extChartAt_source x) h2)
  have hsrc : ∀ᶠ y in 𝓝[≠] x, y ∈ (interiorChartAt I x).source :=
    nhdsWithin_le_nhds ((interiorChartAt I x).open_source.mem_nhds hxψ)
  have hf' : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y := nhdsWithin_le_nhds hf
  filter_upwards [htend.eventually hne, hsrc, hf'] with y hy hys hfy hcrit
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x y) :=
    isLocalDiffeomorphAt_interiorChartAt_symm x ((interiorChartAt I x).map_source hys)
  have hyy : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hys.1
  have h1 := (isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt (f := f) hld
    (by rw [hyy]; exact hfy.mdifferentiableAt (by simp))).1 (by rw [hyy]; exact hcrit)
  rw [← hg] at h1
  exact hy h1.2

end Isolated

section LevelSet

/-- If a real function on a space is the first coordinate of a chart with values in the product
of the real line with a normed space, its level sets are locally connected: every point of the
source of the chart has a neighbourhood whose part on the level of the point lies in one
connected component of the level set. -/
theorem exists_isOpen_inter_preimage_subset_of_chart {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : OpenPartialHomeomorph X (ℝ × F))
    {f : X → ℝ} (hχ : ∀ y ∈ χ.source, (χ y).1 = f y) {x : X} (hx : x ∈ χ.source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      U ∩ f ⁻¹' {f x} ⊆ connectedComponentIn (f ⁻¹' {f x}) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 χ.open_target (χ x) (χ.map_source hx)
  have hχx : χ x = (f x, (χ x).2) := Prod.ext (hχ x hx) rfl
  have hsub : (fun v : F => (f x, v)) '' Metric.ball (χ x).2 r ⊆ χ.target := by
    rintro _ ⟨v, hv, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, hχx, Prod.dist_eq]
    simpa using hv
  have hpre : IsPreconnected (χ.symm '' ((fun v : F => (f x, v)) '' Metric.ball (χ x).2 r)) :=
    ((convex_ball (χ x).2 r).isPreconnected.image _
      (Continuous.prodMk_right (f x)).continuousOn).image _ (χ.continuousOn_symm.mono hsub)
  have hxK : x ∈ χ.symm '' ((fun v : F => (f x, v)) '' Metric.ball (χ x).2 r) := by
    refine ⟨(f x, (χ x).2), ⟨(χ x).2, Metric.mem_ball_self hr, rfl⟩, ?_⟩
    rw [← hχx]
    exact χ.left_inv hx
  have hKsub : χ.symm '' ((fun v : F => (f x, v)) '' Metric.ball (χ x).2 r) ⊆ f ⁻¹' {f x} := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt : z ∈ χ.target := hsub hz
    obtain ⟨v, -, rfl⟩ := hz
    have h1 := hχ (χ.symm (f x, v)) (χ.map_target hzt)
    rw [χ.right_inv hzt] at h1
    exact h1.symm
  refine ⟨χ.source ∩ χ ⁻¹' Metric.ball (χ x) r, χ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hr⟩, fun y hy => ?_⟩
  refine hpre.subset_connectedComponentIn hxK hKsub ?_
  obtain ⟨⟨hys, hyb⟩, hyf⟩ := hy
  have hyf' : f y = f x := hyf
  refine ⟨χ y, ⟨(χ y).2, ?_, ?_⟩, χ.left_inv hys⟩
  · have h1 : dist (χ y) (χ x) < r := hyb
    rw [Prod.dist_eq] at h1
    exact lt_of_le_of_lt (le_max_right _ _) h1
  · exact Prod.ext (by rw [hχ y hys, hyf']) rfl

/-- A compact set each of whose points has a neighbourhood whose trace on the set lies in one
connected component of the set has finitely many connected components. -/
theorem finite_setOf_eq_connectedComponentIn {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsCompact L)
    (h : ∀ x ∈ L, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ L ⊆ connectedComponentIn L x) :
    {S : Set X | ∃ x ∈ L, S = connectedComponentIn L x}.Finite := by
  choose! U hUo hxU hUsub using h
  obtain ⟨t, htL, htfin, hcover⟩ := hL.elim_finite_subcover_image (b := L) (c := U)
    (fun x hx => hUo x hx) (fun x hx => mem_biUnion hx (hxU x hx))
  refine (htfin.image (connectedComponentIn L)).subset ?_
  rintro S ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
  exact ⟨y, hy, connectedComponentIn_eq (hUsub y (htL hy) ⟨hxy, hx⟩)⟩

/-- An inducing map carries the connected component of a point onto the connected component of
its image in the range of the map. -/
theorem image_connectedComponent_eq_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : Y → X} (he : Topology.IsInducing e) (y : Y) :
    e '' connectedComponent y = connectedComponentIn (range e) (e y) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponent.image e he.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem e mem_connectedComponent)
        (image_subset_range e _)
  · have hsub : connectedComponentIn (range e) (e y) ⊆ range e := connectedComponentIn_subset _ _
    have himg : e '' (e ⁻¹' connectedComponentIn (range e) (e y)) =
        connectedComponentIn (range e) (e y) := image_preimage_eq_of_subset hsub
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn (range e) (e y)) := by
      rw [← he.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hy : y ∈ e ⁻¹' connectedComponentIn (range e) (e y) :=
      mem_connectedComponentIn (mem_range_self y)
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponent hy)

/-- **The components of the end of a collar.**  Let `c` be a continuous injective map of the
product of the half line with a compact space `Y` into a Hausdorff space, and let the connected
components of `Y` be enumerated by `o`.  The images under `c` of the sets `{0} × K`, for the
components `K` of `Y` in the order of `o`, are pairwise distinct, and they are exactly the
connected components of the image of `{0} × Y`. -/
theorem injective_and_range_image_collar_zero {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] {c : EuclideanHalfSpace 1 × Y → X} (hc : Continuous c)
    (hinj : Function.Injective c) {p : ℕ} (o : Fin p ≃ ConnectedComponents Y) :
    Function.Injective
        (fun a : Fin p => c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o a}) ∧
      range (fun a : Fin p => c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o a}) =
        {S : Set X | ∃ x ∈ c '' {z | z.1.1 0 = 0},
          S = connectedComponentIn (c '' {z | z.1.1 0 = 0}) x} := by
  obtain ⟨e, he⟩ : ∃ e : Y → X, e = fun y => c (halfLineMk 0, y) := ⟨_, rfl⟩
  have hecont : Continuous e := by
    rw [he]
    exact hc.comp (Continuous.prodMk_right _)
  have heinj : Function.Injective e := by
    intro y y' h
    rw [he] at h
    exact (Prod.ext_iff.1 (hinj h)).2
  have hind : Topology.IsInducing e := (hecont.isClosedEmbedding heinj).isInducing
  have hzero : ∀ s : EuclideanHalfSpace 1, s.1 0 = 0 ↔ s = halfLineMk 0 := by
    intro s
    constructor
    · intro h
      refine halfLine_ext ?_
      rw [halfLineCoord_mk, max_self]
      exact h
    · rintro rfl
      have h := halfLineCoord_mk 0
      rw [max_self] at h
      exact h
  have hrange : c '' {z | z.1.1 0 = 0} = range e := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2, ?_⟩
      rw [he]
      change c (halfLineMk 0, z.2) = c z
      rw [← (hzero z.1).1 hz]
    · rintro ⟨y, rfl⟩
      rw [he]
      exact ⟨(halfLineMk 0, y), (hzero _).2 rfl, rfl⟩
  have hcirc : ∀ K : ConnectedComponents Y,
      c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = K} =
        e '' (ConnectedComponents.mk ⁻¹' {K}) := by
    intro K
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
      refine ⟨z.2, hK, ?_⟩
      rw [he]
      change c (halfLineMk 0, z.2) = c z
      rw [← (hzero z.1).1 hz]
    · rintro ⟨y, hy, rfl⟩
      rw [he]
      exact ⟨(halfLineMk 0, y), ⟨(hzero _).2 rfl, hy⟩, rfl⟩
  have hcomp : ∀ y : Y, e '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y}) =
      connectedComponentIn (range e) (e y) := by
    intro y
    rw [connectedComponents_preimage_singleton]
    exact image_connectedComponent_eq_connectedComponentIn hind y
  constructor
  · intro a a' h
    have h' : c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o a} =
        c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o a'} := h
    rw [hcirc, hcirc] at h'
    have h2 := heinj.image_injective h'
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (o a)
    have h3 : y ∈ ConnectedComponents.mk ⁻¹' {o a} := hy
    rw [h2] at h3
    have h4 : ConnectedComponents.mk y = o a' := h3
    exact o.injective (hy.symm.trans h4)
  · ext S
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (o a)
      refine ⟨e y, ?_, ?_⟩
      · rw [hrange]
        exact mem_range_self y
      · change c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o a} = _
        rw [hcirc, hrange, ← hy]
        exact hcomp y
    · rintro ⟨x, hx, rfl⟩
      rw [hrange] at hx ⊢
      obtain ⟨y, rfl⟩ := hx
      refine ⟨o.symm (ConnectedComponents.mk y), ?_⟩
      change c '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = o (o.symm _)} = _
      rw [o.apply_symm_apply, hcirc]
      exact hcomp y

end LevelSet

section Implicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Regular level sets are locally connected.**  A point of the interior of a manifold which
is not a critical point of a smooth real function has a neighbourhood whose part on the level of
the point lies in one connected component of the level set. -/
theorem exists_isOpen_inter_preimage_subset_connectedComponentIn {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hx : I.IsInteriorPoint x)
    (hcrit : ¬ IsCriticalPoint I f x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      U ∩ f ⁻¹' {f x} ⊆ connectedComponentIn (f ⁻¹' {f x}) x := by
  have hxψ : x ∈ (interiorChartAt I x).source := mem_interiorChartAt_source_self hx
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = f ∘ (extChartAt I x).symm := ⟨_, rfl⟩
  have hg0 : ContDiffAt ℝ ∞ g (extChartAt I x x) := by
    rw [hg]
    exact contDiffAt_comp_extChartAt_symm hf hx
  have hne : fderiv ℝ g (extChartAt I x x) ≠ 0 := fun h0 =>
    hcrit ((isCriticalPoint_iff_of_eventuallyEq (I := I) (f := f) (x := x) (g := g)
      (hg0.differentiableAt (by simp)) (by rw [hg])).2 h0)
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g (extChartAt I x x)) (extChartAt I x x) :=
    hg0.hasStrictFDerivAt (by simp)
  have hrange : (fderiv ℝ g (extChartAt I x x)).range = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g (extChartAt I x x) v ≠ 0 := by
      by_contra hall
      exact hne (ContinuousLinearMap.ext fun v => not_not.1 fun hv => hall ⟨v, hv⟩)
    refine LinearMap.range_eq_top.2 fun c => ⟨(c / fderiv ℝ g (extChartAt I x x) v) • v, ?_⟩
    change fderiv ℝ g (extChartAt I x x) ((c / fderiv ℝ g (extChartAt I x x) v) • v) = c
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  obtain ⟨χ, hχ⟩ : ∃ χ : OpenPartialHomeomorph M (ℝ × (fderiv ℝ g (extChartAt I x x)).ker),
      χ = (interiorChartAt I x).trans (hstrict.implicitToOpenPartialHomeomorph g _ hrange) :=
    ⟨_, rfl⟩
  have hxχ : x ∈ χ.source := by
    rw [hχ]
    exact ⟨hxψ, hstrict.mem_implicitToOpenPartialHomeomorph_source hrange⟩
  refine exists_isOpen_inter_preimage_subset_of_chart χ (fun y hy => ?_) hxχ
  rw [hχ] at hy ⊢
  have hys : y ∈ (interiorChartAt I x).source := hy.1
  change (hstrict.implicitToOpenPartialHomeomorph g _ hrange (extChartAt I x y)).1 = f y
  rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst, hg, Function.comp_apply,
    (extChartAt I x).left_inv hys.1]

end Implicit

end Manifold

namespace BordismB

/-- **Levels between finitely many values.**  For a strictly increasing family of `k + 1` real
numbers `w 0 < ⋯ < w k` in the open unit interval there are levels
`0 = t₀ < t₁ < ⋯ < t_{k+1} = 1` with `tᵢ < w i < tᵢ₊₁` for every `i`. -/
theorem exists_strictMono_levels {k : ℕ} (w : Fin (k + 1) → ℝ) (hw : StrictMono w)
    (h01 : ∀ i, w i ∈ Ioo (0 : ℝ) 1) :
    ∃ level : Fin (k + 1 + 1) → ℝ, StrictMono level ∧ level 0 = 0 ∧
      level (Fin.last (k + 1)) = 1 ∧
      ∀ i : Fin (k + 1), level i.castSucc < w i ∧ w i < level i.succ := by
  obtain ⟨mid, hmid⟩ : ∃ mid : Fin k → ℝ, mid = fun i => (w i.castSucc + w i.succ) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨level, hlevel⟩ : ∃ level : Fin (k + 1 + 1) → ℝ,
      level = Fin.cons 0 (Fin.snoc mid 1 : Fin (k + 1) → ℝ) := ⟨_, rfl⟩
  have hlt : ∀ j : Fin k, w j.castSucc < w j.succ := fun j => hw Fin.castSucc_lt_succ
  have hkey : ∀ i : Fin (k + 1), level i.castSucc < w i ∧ w i < level i.succ := by
    intro i
    constructor
    · induction i using Fin.cases with
      | zero =>
        rw [hlevel, Fin.castSucc_zero, Fin.cons_zero]
        exact (h01 0).1
      | succ j =>
        rw [hlevel, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc, hmid]
        have := hlt j
        change (w j.castSucc + w j.succ) / 2 < w j.succ
        linarith
    · induction i using Fin.lastCases with
      | last =>
        rw [hlevel, Fin.cons_succ, Fin.snoc_last]
        exact (h01 _).2
      | cast j =>
        rw [hlevel, Fin.cons_succ, Fin.snoc_castSucc, hmid]
        have := hlt j
        change w j.castSucc < (w j.castSucc + w j.succ) / 2
        linarith
  refine ⟨level, Fin.strictMono_iff_lt_succ.2 fun i => (hkey i).1.trans (hkey i).2, ?_, ?_, hkey⟩
  · rw [hlevel, Fin.cons_zero]
  · rw [hlevel, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

namespace AdaptedMorseFunction

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- The points at which an adapted Morse function takes a value strictly between `0` and `1`
are interior points of the bordism. -/
theorem isInteriorPoint_of_mem_Ioo (f : AdaptedMorseFunction W) {x : W.carrier}
    (hx : f.toFun x ∈ Ioo (0 : ℝ) 1) : (𝓡∂ 2).IsInteriorPoint x := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · exact hi
  · have hb' : x ∈ (𝓡∂ 2).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with hb' | hb'
    · rw [← f.preimage_zero] at hb'
      exact absurd hb' hx.1.ne'
    · rw [← f.preimage_one] at hb'
      exact absurd hb' hx.2.ne

/-- The critical values of an adapted Morse function lie strictly between `0` and `1`. -/
theorem apply_mem_Ioo_of_isCriticalPoint (f : AdaptedMorseFunction W) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) : f.toFun x ∈ Ioo (0 : ℝ) 1 := by
  have hint : (𝓡∂ 2).IsInteriorPoint x := f.isInteriorPoint x hx
  have hnb : x ∉ (𝓡∂ 2).boundary W.carrier := fun hb =>
    Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := W.carrier)) hint hb
  rw [W.boundary_eq] at hnb
  have hIcc := f.mem_Icc x
  refine ⟨lt_of_le_of_ne hIcc.1 fun h0 => hnb (Or.inl ?_), lt_of_le_of_ne hIcc.2 fun h1 =>
    hnb (Or.inr ?_)⟩
  · rw [← f.preimage_zero]
    exact h0.symm
  · rw [← f.preimage_one]
    exact h1

/-- An adapted Morse function on a two-dimensional bordism has finitely many critical points. -/
theorem finite_setOf_isCriticalPoint (f : AdaptedMorseFunction W) :
    {x : W.carrier | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x}.Finite := by
  have hclosed : IsClosed {x : W.carrier | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} :=
    Manifold.isClosed_setOf_isCriticalPoint (f.contMDiff_toFun.of_le (by simp))
  refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  have hev := Manifold.eventually_not_isCriticalPoint (I := 𝓡∂ 2) (f := f.toFun) (x := x)
    (Eventually.of_forall fun y => f.contMDiff_toFun.contMDiffAt) (f.isInteriorPoint x hx)
    (f.nondegenerate x hx)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨U, hUo, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyc⟩
    by_contra hne
    exact hU hyU hne hyc
  · rintro rfl
    exact ⟨hxU, hx⟩

/-- The level sets of an adapted Morse function are compact. -/
theorem isCompact_preimage (f : AdaptedMorseFunction W) (t : ℝ) :
    IsCompact (f.toFun ⁻¹' {t}) :=
  (isClosed_singleton.preimage f.contMDiff_toFun.continuous).isCompact

/-- **A regular level of an adapted Morse function has finitely many components.**  If `t` lies
strictly between `0` and `1` and is not a critical value, the level set at `t` has finitely many
connected components. -/
theorem finite_setOf_connectedComponentIn (f : AdaptedMorseFunction W) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x → f.toFun x ≠ t) :
    {S : Set W.carrier |
      ∃ x, f.toFun x = t ∧ S = connectedComponentIn (f.toFun ⁻¹' {t}) x}.Finite := by
  refine Manifold.finite_setOf_eq_connectedComponentIn (f.isCompact_preimage t) fun x hx => ?_
  have hxt : f.toFun x = t := hx
  have h := Manifold.exists_isOpen_inter_preimage_subset_connectedComponentIn (I := 𝓡∂ 2)
    (f := f.toFun) (x := x) f.contMDiff_toFun.contMDiffAt
    (f.isInteriorPoint_of_mem_Ioo (by rw [hxt]; exact ht)) fun hc => hreg x hc hxt
  rw [hxt] at h
  exact h

/-- An adapted Morse function has a slicing with given levels: strictly increasing levels from
`0` to `1` which avoid the critical values and separate the critical points are the levels of a
slicing, for any enumerations of the components of the two ends. -/
theorem exists_slicing_of_levels (f : AdaptedMorseFunction W) {p q : ℕ}
    (oin : Fin p ≃ ConnectedComponents M.carrier) (oout : Fin q ≃ ConnectedComponents N.carrier)
    {n : ℕ} (level : Fin (n + 1 + 1) → ℝ) (hmono : StrictMono level) (h0 : level 0 = 0)
    (h1 : level (Fin.last (n + 1)) = 1)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x → ∀ i, f.toFun x ≠ level i)
    (hex : ∀ i : Fin (n + 1),
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Set.Ioo (level i.castSucc) (level i.succ)) ∨
      (n + 1 = 1 ∧ ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)) :
    ∃ (s : f.Slicing oin oout) (h : s.slabs = n + 1),
      ∀ i, s.level i = level (Fin.cast (congrArg (· + 1) h) i) := by
  have hlast0 : (0 : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
  have key : ∀ i : Fin (n + 1 + 1), ∃ (c : ℕ) (circ : Fin c → Set W.carrier),
      Function.Injective circ ∧
      Set.range circ = {S | ∃ x, f.toFun x = level i ∧
        S = connectedComponentIn (f.toFun ⁻¹' {level i}) x} ∧
      (i = 0 → ∃ h : c = p, ∀ a : Fin p, circ (Fin.cast h.symm a) =
        W.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a}) ∧
      (i = Fin.last (n + 1) → ∃ h : c = q, ∀ b : Fin q, circ (Fin.cast h.symm b) =
        W.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b}) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨hinj, hrange⟩ := Manifold.injective_and_range_image_collar_zero
        (c := W.inCollar) W.continuous_inCollar W.injective_inCollar oin
      refine ⟨p, _, hinj, ?_, fun _ => ⟨rfl, fun a => rfl⟩, fun h => absurd h hlast0⟩
      rw [hrange, h0, f.preimage_zero]
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← f.preimage_zero] at hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [← f.preimage_zero]
        exact hx
    by_cases hil : i = Fin.last (n + 1)
    · subst hil
      obtain ⟨hinj, hrange⟩ := Manifold.injective_and_range_image_collar_zero
        (c := W.outCollar) W.continuous_outCollar W.injective_outCollar oout
      refine ⟨q, _, hinj, ?_, fun h => absurd h.symm hlast0, fun _ => ⟨rfl, fun b => rfl⟩⟩
      rw [hrange, h1, f.preimage_one]
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← f.preimage_one] at hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [← f.preimage_one]
        exact hx
    · have ht : level i ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · rw [← h0]
          exact hmono (Fin.pos_of_ne_zero hi0)
        · rw [← h1]
          exact hmono (lt_of_le_of_ne (Fin.le_last i) hil)
      have hfin := f.finite_setOf_connectedComponentIn ht fun x hx => hreg x hx i
      obtain ⟨c, ⟨e⟩⟩ : ∃ c : ℕ, Nonempty ({S : Set W.carrier // ∃ x, f.toFun x = level i ∧
          S = connectedComponentIn (f.toFun ⁻¹' {level i}) x} ≃ Fin c) := by
        have : Finite {S : Set W.carrier // ∃ x, f.toFun x = level i ∧
            S = connectedComponentIn (f.toFun ⁻¹' {level i}) x} := hfin.to_subtype
        exact Finite.exists_equiv_fin _
      refine ⟨c, fun a => (e.symm a).1, Subtype.val_injective.comp e.symm.injective, ?_,
        fun h => absurd h hi0, fun h => absurd h hil⟩
      ext S
      constructor
      · rintro ⟨a, rfl⟩
        exact (e.symm a).2
      · intro hS
        exact ⟨e ⟨S, hS⟩, by simp⟩
  choose count circle hinj hrange hzero hlast using key
  refine ⟨{
    slabs := n + 1
    level := level
    strictMono_level := hmono
    level_zero := h0
    level_last := h1
    regular := hreg
    existsUnique_critical := hex
    count := count
    circle := circle
    injective_circle := hinj
    range_circle := hrange
    count_zero := (hzero 0 rfl).choose
    count_last := (hlast _ rfl).choose
    circle_zero := (hzero 0 rfl).choose_spec
    circle_last := (hlast _ rfl).choose_spec }, rfl, fun i => rfl⟩

/-- An adapted Morse function has a slicing for given levels: strictly increasing levels from
`0` to `1` which avoid the critical values and separate the critical points can be completed,
for any enumerations of the components of the two ends, by enumerations of the components of the
level sets. -/
theorem nonempty_slicing_of_levels (f : AdaptedMorseFunction W) {p q : ℕ}
    (oin : Fin p ≃ ConnectedComponents M.carrier) (oout : Fin q ≃ ConnectedComponents N.carrier)
    {n : ℕ} (level : Fin (n + 1 + 1) → ℝ) (hmono : StrictMono level) (h0 : level 0 = 0)
    (h1 : level (Fin.last (n + 1)) = 1)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x → ∀ i, f.toFun x ≠ level i)
    (hex : ∀ i : Fin (n + 1),
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Set.Ioo (level i.castSucc) (level i.succ)) ∨
      (n + 1 = 1 ∧ ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)) :
    Nonempty (f.Slicing oin oout) :=
  ⟨(f.exists_slicing_of_levels oin oout level hmono h0 h1 hreg hex).choose⟩

/-- **Every adapted Morse function has a slicing.**  For an adapted Morse function on a
two-dimensional bordism and any enumerations of the components of the two ends there are regular
levels `0 = t₀ < ⋯ < tₙ = 1` cutting the bordism into slabs with one critical point each (one
slab when there is no critical point), and every level set has finitely many components, which
can be enumerated, those of the two ends in the given orders. -/
theorem nonempty_slicing (f : AdaptedMorseFunction W) {p q : ℕ}
    (oin : Fin p ≃ ConnectedComponents M.carrier)
    (oout : Fin q ≃ ConnectedComponents N.carrier) : Nonempty (f.Slicing oin oout) := by
  have hfin := f.finite_setOf_isCriticalPoint
  by_cases hC : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x
  · -- no critical point: one slab
    refine f.nonempty_slicing_of_levels oin oout (n := 0) ![0, 1] ?_ rfl rfl
      (fun x hx => absurd hx (hC x)) fun i => Or.inr ⟨rfl, hC⟩
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  · obtain ⟨x₀, hx₀⟩ := not_forall.1 hC
    have hx₀' : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x₀ := not_not.1 hx₀
    obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, V = hfin.toFinset.image f.toFun := ⟨_, rfl⟩
    have hmemV : ∀ v, v ∈ V ↔ ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ f.toFun x = v := by
      intro v
      rw [hV, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hfin.mem_toFinset.1 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hfin.mem_toFinset.2 hx, rfl⟩
    have hVne : V.Nonempty := ⟨f.toFun x₀, (hmemV _).2 ⟨x₀, hx₀', rfl⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 :=
      ⟨V.card - 1, (Nat.succ_pred_eq_of_pos hVne.card_pos).symm⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin (k + 1) → ℝ, w = V.orderEmbOfFin hk := ⟨_, rfl⟩
    have hwmono : StrictMono w := by
      rw [hw]
      exact (V.orderEmbOfFin hk).strictMono
    have hwmem : ∀ i, w i ∈ V := by
      intro i
      rw [hw]
      exact V.orderEmbOfFin_mem hk i
    have hwsurj : ∀ v ∈ V, ∃ i, w i = v := by
      intro v hv
      have hv' : v ∈ Set.range (V.orderEmbOfFin hk) := by
        rw [V.range_orderEmbOfFin hk]
        exact hv
      rw [hw]
      exact hv'
    have hw01 : ∀ i, w i ∈ Ioo (0 : ℝ) 1 := by
      intro i
      obtain ⟨x, hx, hxv⟩ := (hmemV _).1 (hwmem i)
      rw [← hxv]
      exact f.apply_mem_Ioo_of_isCriticalPoint hx
    obtain ⟨level, hmono, h0, h1, hkey⟩ := exists_strictMono_levels w hwmono hw01
    have hsep : ∀ (j : Fin (k + 1)) (i : Fin (k + 1 + 1)), w j ≠ level i := by
      intro j i
      rcases le_or_gt i j.castSucc with h | h
      · exact (lt_of_le_of_lt (hmono.monotone h) (hkey j).1).ne'
      · exact (lt_of_lt_of_le (hkey j).2
          (hmono.monotone (Fin.castSucc_lt_iff_succ_le.1 h))).ne
    refine f.nonempty_slicing_of_levels oin oout (n := k) level hmono h0 h1 ?_ ?_
    · intro x hx i
      obtain ⟨j, hj⟩ := hwsurj _ ((hmemV _).2 ⟨x, hx, rfl⟩)
      rw [← hj]
      exact hsep j i
    · intro i
      left
      obtain ⟨x, hx, hxv⟩ := (hmemV _).1 (hwmem i)
      refine ⟨x, ⟨hx, by rw [hxv]; exact hkey i⟩, ?_⟩
      rintro x' ⟨hx', hx'I⟩
      obtain ⟨j, hj⟩ := hwsurj _ ((hmemV _).2 ⟨x', hx', rfl⟩)
      have hji : j = i := by
        rcases lt_trichotomy j i with h | h | h
        · exfalso
          have h2 : level j.succ ≤ level i.castSucc := hmono.monotone
            (Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2 h))
          have h3 := (hkey j).2
          rw [hj] at h3
          linarith [hx'I.1]
        · exact h
        · exfalso
          have h2 : level i.succ ≤ level j.castSucc := hmono.monotone
            (Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2 h))
          have h3 := (hkey j).1
          rw [hj] at h3
          linarith [hx'I.2]
      refine f.injOn hx' hx ?_
      rw [← hj, hji, hxv]

end AdaptedMorseFunction

end BordismB
