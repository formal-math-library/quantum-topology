import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# Vector fields along a coordinate axis

In a chart of a manifold with boundary the first coordinate axis starts at the boundary.  The
coordinates of a smooth vector field along this axis are the values of a smooth function on the
line.

## Main results

* `AdditionalLemmas.exists_contDiff_field_axis`: this function.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- **A vector field along an axis.**  Near a point of the first axis of a chart, the coordinates of
a smooth vector field at the points of this axis are a smooth function of the first coordinate. -/
theorem exists_contDiff_field_axis {E : OpenPartialHomeomorph W (EuclideanHalfSpace n)}
    (hE : E ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ W) {x : W} (hx : x ∈ E.source)
    (hx0 : (E x).1 = EuclideanSpace.single 0 ((E x).1 0)) {V : ∀ y : W, TangentSpace (𝓡∂ n) y}
    (hV : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) W)) y) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c ∧ ∀ᶠ y in 𝓝 x,
      (E y).1 = EuclideanSpace.single 0 ((E y).1 0) →
        mfderiv (𝓡∂ n) (𝓡 n) (fun y => (E y).1) y (V y) = c ((E y).1 0) := by
  -- the coordinates of the field
  have hE1 (y : W) (hy : y ∈ E.source) : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ (fun y => (E y).1) y :=
    ((𝓡∂ n).contMDiff (n := ∞) _).comp y
      ((contMDiffOn_of_mem_maximalAtlas hE).contMDiffAt (E.open_source.mem_nhds hy))
  let q (i : Fin n) (y : W) : ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ) (fun y => (E y).1 i) y (V y)
  have hq : ∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt (𝓡∂ n) 𝓘(ℝ) ∞ (q i) y := by
    filter_upwards [hV, E.open_source.mem_nhds hx] with y h1 h2 i
    exact Manifold.contMDiffAt_mfderiv_apply
      ((contDiff_piLp_apply 2 (i := i)).contMDiff.contMDiffAt.comp y (hE1 y h2)) h1
  -- the axis
  let a (t : ℝ) : EuclideanHalfSpace n := ⟨max t 0 • EuclideanSpace.single 0 1, by simp⟩
  have ha : Continuous a :=
    ((continuous_id.max continuous_const).smul continuous_const).subtype_mk _
  have ha1 : ContMDiffOn 𝓘(ℝ) (𝓡∂ n) ∞ a (Ici 0) := by
    refine Manifold.contMDiffOn_of_model_comp ?_
    have h1 : ContDiff ℝ ∞ fun t : ℝ =>
        t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) :=
      contDiff_id.smul contDiff_const
    exact h1.contMDiff.contMDiffOn.congr fun t ht => by
      change max t 0 • _ = _
      rw [max_eq_left ht]
  have hax (y : W) (hy : (E y).1 = EuclideanSpace.single 0 ((E y).1 0)) :
      a ((E y).1 0) = E y := by
    apply Subtype.ext
    change max ((E y).1 0) 0 • _ = _
    rw [max_eq_left (E y).2]
    refine Eq.trans ?_ hy.symm
    ext i
    simp
  -- the coordinates are smooth along the axis
  obtain ⟨ε, hε, hU⟩ : ∃ ε > 0, ∀ t, |t - (E x).1 0| ≤ ε → a t ∈ E.target ∧
      ∀ i, ContMDiffAt (𝓡∂ n) 𝓘(ℝ) ∞ (q i) (E.symm (a t)) := by
    have h1 : ∀ᶠ z in 𝓝 (E x), z ∈ E.target ∧ ∀ i, ContMDiffAt (𝓡∂ n) 𝓘(ℝ) ∞ (q i) (E.symm z) := by
      refine (E.open_target.eventually_mem (E.map_source hx)).and ?_
      have h2 := E.continuousAt_symm (E.map_source hx)
      rw [ContinuousAt, E.left_inv hx] at h2
      exact h2.eventually hq
    have h2 := ha.tendsto ((E x).1 0)
    rw [hax x hx0] at h2
    obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h2.eventually h1)
    exact ⟨ε, hε, fun t ht => h3 (by rwa [Metric.mem_closedBall, Real.dist_eq])⟩
  have hab : max 0 ((E x).1 0 - ε) < (E x).1 0 + ε :=
    max_lt (add_pos_of_nonneg_of_pos (E x).2 hε) (by linarith)
  have hc (i : Fin n) := Skein.KRel.exists_contDiff_extension_Icc hab
    (f := fun t => q i (E.symm (a t))) (by
      rw [← contMDiffOn_iff_contDiffOn]
      intro t ht
      have h1 := hU t (abs_le.2 ⟨by linarith [(le_max_right _ _).trans ht.1], by linarith [ht.2]⟩)
      have h2 : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ n) ∞ a (Icc (max 0 ((E x).1 0 - ε)) ((E x).1 0 + ε)) t :=
        (ha1 t ((le_max_left _ _).trans ht.1)).mono fun s hs => (le_max_left _ _).trans hs.1
      have h3 : ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ E.symm (a t) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hE).contMDiffAt (E.open_target.mem_nhds h1.1)
      exact ((h1.2 i).comp (a t) h3).comp_contMDiffWithinAt t h2)
  choose c hc hcq using hc
  refine ⟨fun t => WithLp.toLp 2 fun i => c i t, contDiff_piLp' 2 fun i => hc i, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, |(E y).1 0 - (E x).1 0| ≤ ε := by
    have h2 : ContinuousAt (fun y => (E y).1 0) x :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.comp (hE1 x hx).continuousAt
    filter_upwards [h2.eventually (Metric.closedBall_mem_nhds _ hε)] with y h3
    rwa [← Real.dist_eq]
  filter_upwards [h1, E.open_source.mem_nhds hx] with y h1 h2 h3
  refine PiLp.ext fun i => ?_
  have h4 := hcq i ((E y).1 0) ⟨max_le (E y).2 (by linarith [(abs_le.1 h1).1]),
    by linarith [(abs_le.1 h1).2]⟩
  rw [hax y h3, E.left_inv h2] at h4
  have h5 : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ) (fun y => (E y).1 i) y
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (mfderiv (𝓡∂ n) (𝓡 n) (fun y => (E y).1) y)) :=
    (EuclideanSpace.proj i).hasMFDerivAt.comp y
      ((hE1 y h2).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (h4.trans (congr_arg (fun A => A (V y)) h5.mfderiv)).symm

end AdditionalLemmas
