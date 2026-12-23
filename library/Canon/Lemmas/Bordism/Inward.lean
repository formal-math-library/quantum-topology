import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Vectors that point into a manifold with corners

A function with its least value at a point increases in the directions that point into the
manifold, and decreases strictly in those that point out of it if its differential is not zero.

## Main results

* `Bordism.IsInwardAt.mfderiv_nonneg`, `Manifold.IsOutwardPointing.mfderiv_neg_of_corners`: the
  statements above.
* `Bordism.IsInwardAt.map_quadrant`: a differentiable map carries such vectors to such vectors.
* `Bordism.isInwardAt_of_mfderiv_nonneg`: the converse of the first statement on a half-space.
-/

open Filter Module Set Topology
open scoped Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}
  {f : M → ℝ}

namespace Bordism

/-- All short steps in an inward direction stay in the model. -/
theorem IsInwardAt.eventually_mem_range {v : TangentSpace I x} (hv : IsInwardAt I x v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • @id E v ∈ range I := by
  obtain ⟨τ, hτ, h⟩ := hv
  filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
  have := I.convex_range.add_smul_mem (mem_range_self _) h (t := t / τ)
    ⟨(div_pos ht.1 hτ).le, (div_le_one hτ).2 ht.2.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ hτ.ne'] at this

/-- At an interior point every vector points into the manifold. -/
theorem isInwardAt_of_isInteriorPoint (hx : I.IsInteriorPoint x) (v : TangentSpace I x) :
    IsInwardAt I x v := by
  have h : Tendsto (fun t : ℝ => extChartAt I x x + t • @id E v) (𝓝[>] 0)
      (𝓝 (extChartAt I x x + (0 : ℝ) • @id E v)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [zero_smul, add_zero] at h
  obtain ⟨t, ht, h0⟩ := ((h.eventually_mem (mem_interior_iff_mem_nhds.1 hx)).and
    self_mem_nhdsWithin).exists
  exact ⟨t, h0, ht⟩

/-- A function with its least value at a point does not decrease in the inward directions. -/
theorem IsInwardAt.mfderiv_nonneg (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hmin : ∀ y, f x ≤ f y)
    {v : TangentSpace I x} (hv : IsInwardAt I x v) : 0 ≤ @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f x v) := by
  obtain ⟨-, hlim⟩ :=
    Manifold.tendsto_slope_writtenInExtChartAt hf (@id E v) hv.eventually_mem_range
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hmin _))

/-- A differentiable map to a manifold with corners on quadrants carries inward vectors to inward
vectors. -/
theorem IsInwardAt.map_quadrant {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanQuadrant n) W] {g : M → W}
    (hg : MDifferentiableAt I (modelWithCornersEuclideanQuadrant n) g x) {v : TangentSpace I x}
    (hv : IsInwardAt I x v) : IsInwardAt (modelWithCornersEuclideanQuadrant n) (g x)
      (mfderiv I (modelWithCornersEuclideanQuadrant n) g x v) := by
  have hr : range (modelWithCornersEuclideanQuadrant n) = {z | ∀ i, 0 ≤ z i} :=
    range_euclideanQuadrant n
  obtain ⟨hmem, hlim⟩ :=
    Manifold.tendsto_slope_writtenInExtChartAt hg (@id E v) hv.eventually_mem_range
  let y : EuclideanSpace ℝ (Fin n) :=
    extChartAt (modelWithCornersEuclideanQuadrant n) (g x) (g x)
  let u : EuclideanSpace ℝ (Fin n) := mfderiv I (modelWithCornersEuclideanQuadrant n) g x v
  have hy : ∀ i, 0 ≤ y i := hr.le (mem_range_self _)
  have hu : ∀ i, y i = 0 → 0 ≤ u i := fun i hi => by
    refine ge_of_tendsto (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto u).comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := hr.le (hmem t) i
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hi.trans_le h1))
  have h : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ y i + t * u i := fun i => by
    rcases (hy i).eq_or_lt with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [← hi, zero_add]
      exact mul_nonneg ht.le (hu i hi.symm)
    · have h1 : Tendsto (fun t : ℝ => y i + t * u i) (𝓝[>] 0) (𝓝 (y i + 0 * u i)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at h1
      exact (h1.eventually_const_lt hi).mono fun t ht => ht.le
  obtain ⟨t, ht, h0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨t, h0, hr.ge ht⟩

/-- On a manifold modelled on a half-space, let a function have its least value at a point and its
differential not be zero there.  The directions in which it does not decrease are inward. -/
theorem isInwardAt_of_mfderiv_nonneg {m : ℕ} [NeZero m] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace m) N] {x : N} {f : N → ℝ}
    (hf : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, ℝ) f x) (hmin : ∀ y, f x ≤ f y)
    (hne : mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f x ≠ 0) {v : TangentSpace (𝓡∂ m) x}
    (hv : 0 ≤ @id ℝ (mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f x v)) : IsInwardAt (𝓡∂ m) x v := by
  by_cases hx : (𝓡∂ m).IsInteriorPoint x
  · exact isInwardAt_of_isInteriorPoint hx v
  let z : EuclideanSpace ℝ (Fin m) := extChartAt (𝓡∂ m) x x
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f x
  have hr := range_modelWithCornersEuclideanHalfSpace m
  have hz : 0 ≤ z 0 := hr.le (mem_range_self _)
  have hin : ∀ u : EuclideanSpace ℝ (Fin m), 0 ≤ u 0 → IsInwardAt (𝓡∂ m) x u := fun u hu =>
    ⟨1, one_pos, hr.ge (show 0 ≤ z 0 + 1 * u 0 by rw [one_mul]; exact add_nonneg hz hu)⟩
  have hL : ∀ u : EuclideanSpace ℝ (Fin m), 0 ≤ u 0 → 0 ≤ L u := fun u hu =>
    (hin u hu).mfderiv_nonneg hf hmin
  have hL0 : ∀ u : EuclideanSpace ℝ (Fin m), u 0 = 0 → L u = 0 := fun u hu =>
    le_antisymm (neg_nonneg.1 (by simpa using hL (-u) (by simp [hu]))) (hL u hu.ge)
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
  have hLe : ∀ u : EuclideanSpace ℝ (Fin m), L u = u 0 * L e := fun u => by
    have := hL0 (u - u 0 • e) (by simp [e])
    rwa [map_sub, map_smul, sub_eq_zero] at this
  have he : 0 < L e := (hL e (by simp [e])).lt_of_ne' fun h => hne
    (ContinuousLinearMap.ext fun u => (hLe u).trans (by rw [h, mul_zero]; rfl))
  exact hin v (nonneg_of_mul_nonneg_left (hv.trans_eq (hLe v)) he)

/-- Let a manifold modelled on a half-space be embedded in a vector space and immersed at a point.
The velocity of a curve that starts at the point and runs in the image is inward. -/
theorem isInwardAt_of_hasDerivWithinAt {m : ℕ} [NeZero m] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace m) N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : N → V} {x : N} (hj : IsEmbedding j) (hjx : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, V) j x)
    (hd : Function.Injective (mfderiv (𝓡∂ m) 𝓘(ℝ, V) j x)) {γ : ℝ → V} (h0 : γ 0 = j x)
    (hr : ∀ᶠ s in 𝓝[≥] (0 : ℝ), γ s ∈ range j) {v : TangentSpace (𝓡∂ m) x}
    (hγ : HasDerivWithinAt γ (mfderiv (𝓡∂ m) 𝓘(ℝ, V) j x v) (Ici 0) 0) :
    IsInwardAt (𝓡∂ m) x v := by
  have : Nonempty N := ⟨x⟩
  choose! p hp using fun s (hs : γ s ∈ range j) => hs
  obtain rfl : p 0 = x := hj.injective ((hp 0 ⟨x, h0.symm⟩).trans h0)
  let φ := extChartAt (𝓡∂ m) (p 0)
  have hrange := range_modelWithCornersEuclideanHalfSpace m
  have hpos : ∀ y, 0 ≤ φ y 0 := fun y => hrange.le (mem_range_self _)
  rcases (hpos (p 0)).eq_or_lt with h | h
  · have hlim : Tendsto p (𝓝[≥] 0) (𝓝 (p 0)) := by
      refine hj.tendsto_nhds_iff.2 (Tendsto.congr' (hr.mono fun s hs => (hp s hs).symm) ?_)
      rw [← h0]
      exact hγ.continuousWithinAt
    let D : EuclideanSpace ℝ (Fin m) →L[ℝ] V := mfderiv (𝓡∂ m) 𝓘(ℝ, V) j (p 0)
    let u : EuclideanSpace ℝ (Fin m) := v
    -- the velocity of the curve in the chart
    have hq : HasFDerivWithinAt (fun s => φ (p s)) (.toSpanSingleton ℝ u) (Ici 0) 0 := by
      refine HasFDerivWithinAt.of_comp_of_isEmbedding (t := range (𝓡∂ m))
        (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt (p 0)).tendsto.comp hlim,
          .of_forall fun s => mem_range_self _⟩) hjx.hasMFDerivAt.2
        (D.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hd)).isEmbedding
        (h := γ) ?_ ?_ self_mem_Ici
      · exact (D.comp_toSpanSingleton u).symm ▸ hγ
      · filter_upwards [hr, hlim.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ m) (p 0))]
          with s hs hs'
        exact (congrArg j (φ.left_inv hs')).trans (hp s hs)
    have hu : 0 ≤ u 0 := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin m)).hasFDerivAt.comp_hasFDerivWithinAt 0 hq
      have hmin : IsLocalMinOn (fun s => φ (p s) 0) (Ici 0) 0 :=
        IsMinOn.localize fun s _ => h.symm.trans_le (hpos _)
      have := hmin.hasFDerivWithinAt_nonneg h1 (y := 1) (mem_posTangentConeAt_of_segment_subset
        ((convex_Ici 0).segment_subset self_mem_Ici (by simp)))
      simpa using this
    refine ⟨1, one_pos, hrange.ge ?_⟩
    show 0 ≤ φ (p 0) 0 + 1 * u 0
    rwa [← h, zero_add, one_mul]
  · exact isInwardAt_of_isInteriorPoint
      ((interior_range_modelWithCornersEuclideanHalfSpace m).ge h) v

end Bordism

/-- A function with its least value at a point and with differential not zero there decreases
strictly in the outward directions, on every manifold with corners. -/
theorem Manifold.IsOutwardPointing.mfderiv_neg_of_corners (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hmin : ∀ y, f x ≤ f y) (hne : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {v : TangentSpace I x}
    (hv : IsOutwardPointing I x v) : @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f x v) < 0 := by
  obtain ⟨-, ε, hε, hin⟩ := hv
  let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  -- all vectors near `-v` point into the manifold
  have h : ∀ᶠ u in 𝓝 (-@id E v), 0 ≤ L u := by
    have h1 : Tendsto (fun u : E => extChartAt I x x + (ε / 2) • u) (𝓝 (-@id E v))
        (𝓝 (extChartAt I x x + (ε / 2) • -@id E v)) :=
      (continuous_const.add (continuous_id.const_smul _)).tendsto _
    rw [smul_neg, ← sub_eq_add_neg] at h1
    filter_upwards [h1.eventually_mem
      (isOpen_interior.mem_nhds (hin (ε / 2) (by positivity) (by linarith)))] with u hu
    exact Bordism.IsInwardAt.mfderiv_nonneg (v := u) hf hmin
      ⟨ε / 2, by positivity, interior_subset hu⟩
  by_contra! h0
  have hL : L (-@id E v) = 0 :=
    le_antisymm (by rw [map_neg]; exact neg_nonpos.2 h0) h.self_of_nhds
  have key : ∀ w : E, 0 ≤ L w := fun w => by
    have h1 : Tendsto (fun t : ℝ => -@id E v + t • w) (𝓝[>] 0) (𝓝 (-@id E v + (0 : ℝ) • w)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [zero_smul, add_zero] at h1
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
    rw [map_add, hL, zero_add, map_smul] at ht
    exact nonneg_of_mul_nonneg_right ht ht0
  exact hne (ContinuousLinearMap.ext fun (w : E) => show L w = 0 from
    le_antisymm (neg_nonneg.1 ((key (-w)).trans_eq (map_neg L w))) (key w))
