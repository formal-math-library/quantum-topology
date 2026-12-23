import Canon.Lemmas.AdditionalLemmas.Analysis.AxisNormal
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Straight coordinates along a curve on a surface

A four-manifold contains a surface, a curve on it and a normal field of the surface along the curve.
Coordinates near a point of the curve are straight if the surface lies in the plane of the first two
coordinates, the curve in the first axis, and the field is the third unit vector.

## Main definitions

* `AdditionalLemmas.IsFrameAt`: straight coordinates near a point.

## Main results

* `AdditionalLemmas.exists_isFrameAt_of_chart`: straight coordinates from a chart.
* `AdditionalLemmas.IsFrameAt.exists_isStraightAt`: the change of straight coordinates.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

open NormalDiscs (E₄)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The components of `f` are coordinates near the point `x` of a four-manifold in which the surface
`S`, the curve `A` on it and the field `V` along the curve are straight: `S` lies in the plane of
the first two coordinates, `A` in the first axis, and `V` is the third unit vector. -/
structure IsFrameAt (S A : Set W) (V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x) (f : W → E₄) (x : W) :
    Prop where
  contMDiffAt : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y
  surface : ∀ᶠ y in 𝓝 x, y ∈ S → f y 2 = 0 ∧ f y 3 = 0
  curve : ∀ᶠ y in 𝓝 x, y ∈ A → f y = axisPoint (f y 0)
  field : ∀ᶠ y in 𝓝 x, y ∈ A →
    mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y (V y) = EuclideanSpace.single (2 : Fin (3 + 1)) (1 : ℝ)
  injective : Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x)

variable {S A : Set W} {V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x} {f g : W → E₄} {x : W}

/-- The notion depends on the germ of the coordinates only. -/
theorem IsFrameAt.congr (hf : IsFrameAt S A V f x) (h : g =ᶠ[𝓝 x] f) : IsFrameAt S A V g x where
  contMDiffAt := by
    filter_upwards [hf.contMDiffAt, h.eventuallyEq_nhds] with y h1 h2
    exact h1.congr_of_eventuallyEq h2
  surface := by
    filter_upwards [hf.surface, h] with y h1 h2 hy
    rw [h2]
    exact h1 hy
  curve := by
    filter_upwards [hf.curve, h] with y h1 h2 hy
    rw [h2]
    exact h1 hy
  field := by
    filter_upwards [hf.field, h.eventuallyEq_nhds] with y h1 h2 hy
    rw [h2.mfderiv_eq]
    exact h1 hy
  injective := by
    rw [h.mfderiv_eq]
    exact hf.injective

/-- Straight coordinates stay straight after a straight map. -/
theorem IsFrameAt.comp (hf : IsFrameAt S A V f x) (hxA : x ∈ A) {G : E₄ → E₄}
    (hG : IsStraightAt G (f x 0)) : IsFrameAt S A V (fun y => G (f y)) x := by
  have hfx := hf.curve.self_of_nhds hxA
  have hft : Tendsto f (𝓝 x) (𝓝 (axisPoint (f x 0))) := by
    rw [← hfx]
    exact hf.contMDiffAt.self_of_nhds.continuousAt
  have hft0 : Tendsto (fun y => f y 0) (𝓝 x) (𝓝 (f x 0)) := by
    have h : Continuous fun y : E₄ => y 0 := by fun_prop
    exact (h.tendsto (f x)).comp hf.contMDiffAt.self_of_nhds.continuousAt
  have hd : ∀ᶠ y in 𝓝 x, mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => G (f y)) y =
      (fderiv ℝ G (f y)).comp (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y) := by
    filter_upwards [hf.contMDiffAt, hft.eventually hG.contDiffAt] with y h1 h2
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (h2.contMDiffAt.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf.contMDiffAt, hft.eventually hG.contDiffAt] with y h1 h2
    exact h2.contMDiffAt.comp y h1
  · filter_upwards [hf.surface, hft.eventually hG.plane] with y h1 h2 hy
    exact h2 (h1 hy).1 (h1 hy).2
  · filter_upwards [hf.curve, hft.eventually hG.plane, hft0.eventually hG.axis] with y h1 h2 h3 hy
    have h4 := h1 hy
    have h5 := h2 (by rw [h4]; simp [axisPoint]) (by rw [h4]; simp [axisPoint])
    rw [← h4] at h3
    ext i
    fin_cases i <;> simp [axisPoint, h3, h5]
  · filter_upwards [hf.curve, hf.field, hd, hft0.eventually hG.fderiv_single] with y h1 h2 h3 h4 hy
    rw [h3]
    rw [← h1 hy] at h4
    exact (congrArg (fderiv ℝ G (f y)) (h2 hy)).trans h4
  · rw [hd.self_of_nhds]
    have h : Function.Injective (fderiv ℝ G (f x)) := by
      rw [hfx]
      exact hG.injective
    exact h.comp hf.injective

section Chart

variable {E : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}

/-- The coordinates of a chart are smooth functions. -/
theorem contMDiffAt_coe_chart (hE : E ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W)
    (hx : x ∈ E.source) :
    ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ (fun y => (E y).1) x :=
  (𝓡∂ (3 + 1)).contMDiff.contMDiffAt.comp x
    ((contMDiffOn_of_mem_maximalAtlas hE).contMDiffAt (E.open_source.mem_nhds hx))

/-- The differential of the coordinates of a chart is injective. -/
theorem injective_mfderiv_coe_chart (hE : E ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W)
    (hx : x ∈ E.source) :
    Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) x) := by
  have hEd : E.MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) hE) hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) hE) hy).mdifferentiableWithinAt⟩
  have h := ((𝓡∂ (3 + 1)).hasMFDerivAt (x := E x)).comp x (hEd.mdifferentiableAt hx).hasMFDerivAt
  intro v w hvw
  refine hEd.mfderiv_injective hx ?_
  have h1 : mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) x = _ := h.mfderiv
  rw [h1] at hvw
  exact hvw

/-- **Straight coordinates from a chart.**  If the surface and the curve are straight in a chart
near a point of the curve, and the field along the curve is not tangent to the surface, then
straight coordinates arise from those of the chart.  They exist near the whole slice of the chart
through the point, and agree there with the given ones if the field is right at the point. -/
theorem exists_isFrameAt_of_chart (hE : E ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W)
    (hx : x ∈ E.source) (hS : ∀ᶠ y in 𝓝 x, y ∈ S → (E y).1 2 = 0 ∧ (E y).1 3 = 0)
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A → (E y).1 = axisPoint ((E y).1 0)) {c : ℝ → E₄} (hc : ContDiff ℝ ∞ c)
    (hcV : ∀ᶠ y in 𝓝 x, (E y).1 = axisPoint ((E y).1 0) →
      mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) y (V y) = c ((E y).1 0))
    (hcx : c ((E x).1 0) 2 ^ 2 + c ((E x).1 0) 3 ^ 2 ≠ 0) :
    ∃ f : W → E₄, IsFrameAt S A V f x ∧
      (∀ y ∈ E.source, (E y).1 0 = (E x).1 0 →
        (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f z) ∧
          Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y)) ∧
      (c ((E x).1 0) = EuclideanSpace.single 2 1 → ∀ y ∈ E.source, (E y).1 0 = (E x).1 0 →
        f y = (E y).1 ∧ ∀ᶠ z in 𝓝 y, |f z 0 - (E z).1 0| ≤ |(E z).1 0 - (E x).1 0| / 2) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_axisNormal hc hcx
  have hcont (y) (hy : y ∈ E.source) : Tendsto (fun y => (E y).1) (𝓝 y) (𝓝 (E y).1) :=
    (contMDiffAt_coe_chart hE hy).continuousAt
  have hd (y) (hy : y ∈ E.source) (hΦ : ContDiffAt ℝ ∞ Φ (E y).1) :
      mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => Φ (E y).1) y = (fderiv ℝ Φ (E y).1).comp
        (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (hΦ.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiffAt_coe_chart hE hy).mdifferentiableAt (by simp))
  have hs (y) (hy : y ∈ E.source) (hy0 : (E y).1 0 = (E x).1 0) :
      (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ (fun y => Φ (E y).1) z) ∧
        Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => Φ (E y).1) y) := by
    constructor
    · filter_upwards [(hcont y hy).eventually (h1 _ hy0).1, E.open_source.mem_nhds hy] with z hz hzE
      exact hz.contMDiffAt.comp z (contMDiffAt_coe_chart hE hzE)
    · rw [hd y hy (h1 _ hy0).1.self_of_nhds]
      exact (h1 _ hy0).2.comp (injective_mfderiv_coe_chart hE hy)
  refine ⟨fun y => Φ (E y).1, ⟨(hs x hx rfl).1, ?_, ?_, ?_, (hs x hx rfl).2⟩, hs,
    fun hcx y hy hy0 => ⟨(h5 hcx).1 _ hy0, (hcont y hy).eventually ((h5 hcx).2 _ hy0)⟩⟩
  · exact hS.mono fun y hy hyS => h2 _ (hy hyS).1 (hy hyS).2
  · filter_upwards [hA] with y hy hyA
    rw [hy hyA, h3]
    simp [axisPoint]
  · have h0 : Continuous fun y : E₄ => y 0 := by fun_prop
    filter_upwards [hA, hcV, ((h0.tendsto _).comp (hcont x hx)).eventually h4,
      (hcont x hx).eventually (h1 _ rfl).1, E.open_source.mem_nhds hx] with y e1 e2 e3 e4 e5 hyA
    have e6 : fderiv ℝ Φ (E y).1 (c ((E y).1 0)) = EuclideanSpace.single 2 1 := by
      rw [e1 hyA]
      simpa [axisPoint] using e3
    rw [hd y e5 e4]
    exact (congrArg (fderiv ℝ Φ (E y).1) (e2 (e1 hyA))).trans e6

end Chart

section Change

/-- The differential of straight coordinates is bijective. -/
theorem IsFrameAt.bijective (hf : IsFrameAt S A V f x) :
    Function.Bijective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x) := by
  let L : E₄ →L[ℝ] E₄ := mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x
  exact ⟨hf.injective, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hf.injective⟩

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W]

/-- Straight coordinates at a point are straight at the points nearby. -/
theorem IsFrameAt.eventually (hf : IsFrameAt S A V f x) : ∀ᶠ y in 𝓝 x, IsFrameAt S A V f y := by
  have : IsManifold (𝓡∂ (3 + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  filter_upwards [hf.contMDiffAt.eventually_nhds, hf.surface.eventually_nhds,
    hf.curve.eventually_nhds, hf.field.eventually_nhds,
    Manifold.eventually_bijective_mfderiv (hf.contMDiffAt.self_of_nhds.of_le (by simp))
      hf.bijective] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5.1⟩

/-- **Change of coordinates.**  At an interior point of the curve two systems of straight
coordinates differ by a straight map. -/
theorem IsFrameAt.exists_isStraightAt (hf : IsFrameAt S A V f x) (hg : IsFrameAt S A V g x)
    (hx : (𝓡∂ (3 + 1)).IsInteriorPoint x) (hxA : x ∈ A)
    (hZ : ∀ᶠ y in 𝓝 x, g y 2 = 0 → g y 3 = 0 → y ∈ S ∧ (g y 1 = 0 → y ∈ A)) :
    ∃ F : E₄ → E₄, IsStraightAt F (g x 0) ∧ f =ᶠ[𝓝 x] fun y => F (g y) := by
  obtain ⟨Ψ, hxΨ, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    hg.contMDiffAt hg.bijective
  have hgx := hg.curve.self_of_nhds hxA
  have hΨx : Ψ x = axisPoint (g x 0) := by
    rw [← hgx]
    exact (hΨ hxΨ).symm
  have hr (y) (hy : y ∈ Ψ.target) : g (Ψ.symm y) = y :=
    (hΨ (Ψ.map_target' hy)).trans (Ψ.right_inv' hy)
  have ht : ∀ᶠ y in 𝓝 (axisPoint (g x 0)), y ∈ Ψ.target := by
    rw [← hΨx]
    exact Ψ.open_target.mem_nhds (Ψ.map_source' hxΨ)
  have hΨs (y) (hy : y ∈ Ψ.target) : ContMDiffAt (𝓡 (3 + 1)) (𝓡∂ (3 + 1)) ∞ Ψ.symm y :=
    Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hy)
  have hts : Tendsto Ψ.symm (𝓝 (axisPoint (g x 0))) (𝓝 x) := by
    have h1 := (hΨs _ ht.self_of_nhds).continuousAt
    rw [ContinuousAt, ← hΨx] at h1
    have h2 : Ψ.symm (Ψ x) = x := Ψ.left_inv' hxΨ
    rwa [h2, hΨx] at h1
  have hax : Tendsto axisPoint (𝓝 (g x 0)) (𝓝 (axisPoint (g x 0))) :=
    contDiff_axisPoint.continuous.tendsto _
  -- the change of coordinates
  have hF (y) (hy : y ∈ Ψ.source) : f y = f (Ψ.symm (g y)) := by
    rw [hΨ hy]
    exact congrArg f (Ψ.left_inv' hy).symm
  have hFs (y) (hy : y ∈ Ψ.target) (hfy : ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f (Ψ.symm y)) :
      ContDiffAt ℝ ∞ (fun y => f (Ψ.symm y)) y :=
    contMDiffAt_iff_contDiffAt.1 (hfy.comp y (hΨs y hy))
  have hd (y) (hy : y ∈ Ψ.source) (hfy : ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y)
      (hgy : ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ g y) :
      mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y = (fderiv ℝ (fun y => f (Ψ.symm y)) (g y)).comp
        (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) g y) := by
    have h1 : f =ᶠ[𝓝 y] fun y => f (Ψ.symm (g y)) := mem_of_superset (Ψ.open_source.mem_nhds hy) hF
    have h2 : ContDiffAt ℝ ∞ (fun y => f (Ψ.symm y)) (g y) := by
      have h3 : Ψ.symm (g y) = y := by
        rw [hΨ hy]
        exact Ψ.left_inv' hy
      refine hFs _ ?_ (by rwa [h3])
      rw [hΨ hy]
      exact Ψ.map_source' hy
    rw [h1.mfderiv_eq, ← mfderiv_eq_fderiv]
    exact mfderiv_comp y (h2.contMDiffAt.mdifferentiableAt (by simp))
      (hgy.mdifferentiableAt (by simp))
  have hs : ∀ᶠ v in 𝓝 (g x 0), g (Ψ.symm (axisPoint v)) = axisPoint v ∧
      Ψ.symm (axisPoint v) ∈ A := by
    filter_upwards [hax.eventually ht, (hts.comp hax).eventually hZ] with v h1 h2
    have h3 := hr _ h1
    simp only [Function.comp_apply, h3] at h2
    exact ⟨h3, (h2 (by simp [axisPoint]) (by simp [axisPoint])).2 (by simp [axisPoint])⟩
  refine ⟨fun y => f (Ψ.symm y), ⟨?_, ?_, ?_, ?_, ?_⟩,
    mem_of_superset (Ψ.open_source.mem_nhds hxΨ) hF⟩
  · filter_upwards [ht, hts.eventually hf.contMDiffAt] with y h1 h2
    exact hFs y h1 h2
  · filter_upwards [ht, hts.eventually hf.surface, hts.eventually hZ] with y h1 h2 h3 h4 h5
    exact h2 (h3 (by rwa [hr y h1]) (by rwa [hr y h1])).1
  · filter_upwards [(hts.comp hax).eventually hf.curve, hs] with v h1 h2
    have h3 := congrArg (fun y : E₄ => y 1) (h1 h2.2)
    simpa [axisPoint] using h3
  · filter_upwards [(hts.comp hax).eventually (Ψ.open_source.mem_nhds hxΨ),
      (hts.comp hax).eventually hf.contMDiffAt, (hts.comp hax).eventually hg.contMDiffAt,
      (hts.comp hax).eventually hf.field, (hts.comp hax).eventually hg.field, hs]
      with v h1 h2 h3 h4 h5 h6
    have h7 := DFunLike.congr_fun (hd _ h1 h2 h3) (V (Ψ.symm (axisPoint v)))
    rw [← h6.1]
    have h8 := congrArg (fderiv ℝ (fun y => f (Ψ.symm y)) (g (Ψ.symm (axisPoint v)))) (h5 h6.2)
    exact (h8.symm.trans h7.symm).trans (h4 h6.2)
  · have h1 := hd x hxΨ hf.contMDiffAt.self_of_nhds hg.contMDiffAt.self_of_nhds
    rw [← hgx]
    intro v w hvw
    obtain ⟨v', rfl⟩ := hg.bijective.2 v
    obtain ⟨w', rfl⟩ := hg.bijective.2 w
    rw [hf.injective ((DFunLike.congr_fun h1 v').trans (hvw.trans (DFunLike.congr_fun h1 w').symm))]

end Change

end AdditionalLemmas
