/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.PL.LinkCone
import Canon.Lemmas.Triangulation.Purity

/-!
# Fans of triangulations of class `C¹` of manifolds with boundary

Let `B` be the vertices of a triangulation of class `C¹` of a manifold with boundary such that the
points of the boundary are the points supported in `B`. At a vertex `v` the differentials give
vectors at the neighbours of `v`. Off `B` they form a complete fan. In `B` their cones fill the
half space, with the simplices on vertices in `B` over its boundary: this is the complete fan
obtained by adding the mirror image.

* `DefectTQFT.exists_boundarySetFan`: the fan at a vertex of the boundary, any boundary complex.
* `DefectTQFT.exists_halfSpaceFan`: the same for a boundary on a full set of vertices.
* `DefectTQFT.exists_innerFan`: the fan at a vertex off the boundary.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace DefectTQFT

/-- A function with non-negative values and value zero at the left end has non-negative
derivative there. -/
theorem nonneg_of_hasDerivWithinAt_Icc {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivWithinAt g g' (Icc 0 1) 0) (h0 : g 0 = 0)
    (hpos : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 ≤ g c) : 0 ≤ g' := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsWithin_mono _ fun c hc => ⟨Ioo_subset_Icc_self hc, ne_of_gt hc.1⟩
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 hg).mono_left hsub) ?_
  filter_upwards [hpos, eventually_mem_nhdsWithin] with c hc hc0
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg hc (le_of_lt hc0)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) 1 M] {T : TriangulationB M}

/-- Boundary points are those with first coordinate zero in any chart. -/
theorem isBoundaryPoint_iff_extChartAt {p z : M}
    (hz : z ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source) :
    (𝓡∂ (m + 1)).IsBoundaryPoint z ↔ extChartAt (𝓡∂ (m + 1)) p z 0 = 0 := by
  have h : (𝓡∂ (m + 1)).IsInteriorPoint z ↔
      extChartAt (𝓡∂ (m + 1)) p z ∈ interior (range (𝓡∂ (m + 1))) :=
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas _ p) hz).trans
      ⟨fun h => (chartAt _ p).interior_extend_target_subset_interior_range h,
        fun h => (chartAt _ p).mem_interior_extend_target ((chartAt _ p).map_source hz) h⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h0 : extChartAt (𝓡∂ (m + 1)) p z ∈ range (𝓡∂ (m + 1)) := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at h0
  rw [(𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint, h]
  exact ⟨fun hn => le_antisymm (not_lt.1 hn) h0,
    fun he hlt => absurd he (ne_of_gt (show 0 < extChartAt (𝓡∂ (m + 1)) p z 0 from hlt))⟩

omit [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- The first coordinate of a chart is not negative. -/
theorem extChartAt_zero_nonneg (p z : M) : 0 ≤ extChartAt (𝓡∂ (m + 1)) p z 0 := by
  have : extChartAt (𝓡∂ (m + 1)) p z ∈ range (𝓡∂ (m + 1)) := mem_range_self _
  rwa [range_modelWithCornersEuclideanHalfSpace] at this

/-- The direction from `v` with coordinates `z` at the other vertices. -/
def direction {N : ℕ} (v : Fin N) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i => z i - (Pi.single v 1 : Fin N → ℝ) i * ∑ j, z j

/-- A direction is the sum of those to the single vertices. -/
theorem direction_eq_sum {N : ℕ} (v : Fin N) (z : Fin N → ℝ) :
    direction v z = ∑ i, z i • (Pi.single i 1 - Pi.single v 1) := by
  funext l
  simp [direction, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]

/-- Off `v` a direction has the given coordinates. -/
theorem direction_of_ne {N : ℕ} {v i : Fin N} (h : i ≠ v) (z : Fin N → ℝ) :
    direction v z i = z i := by
  simp [direction, h]

/-- The coordinates of a direction sum to zero. -/
theorem sum_direction {N : ℕ} (v : Fin N) (z : Fin N → ℝ) : ∑ i, direction v z i = 0 := by
  simp [direction, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- The point at parameter `c` along a direction from the vertex. -/
def along {N : ℕ} (v : Fin N) (z : Fin N → ℝ) (c : ℝ) : Fin N → ℝ :=
  Pi.single v 1 + c • direction v z

/-- A short move from a vertex along non-negative coordinates stays in the simplex. -/
theorem along_mem_closedFace {N : ℕ} {v : Fin N} {t : Finset (Fin N)} (hv : v ∈ t)
    {z : Fin N → ℝ} (h0 : ∀ i, 0 ≤ z i) (hz : ∀ i ∉ t.erase v, z i = 0) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c * ∑ i, z i ≤ 1) : along v z c ∈ closedFace t := by
  have hzv : z v = 0 := hz v (Finset.notMem_erase v t)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · rcases eq_or_ne i v with rfl | h
    · simp [along, direction, hzv]
      linarith
    · simp [along, direction_of_ne h, h]
      exact mul_nonneg hc (h0 i)
  · simp [along, Finset.sum_add_distrib, ← Finset.mul_sum, sum_direction]
  · have h : i ≠ v := fun e => hi (e ▸ hv)
    simp [along, direction_of_ne h, h, hz i fun hh => hi (Finset.mem_of_mem_erase hh)]

/-- The vectors `a` at the neighbours of `v` give, in the chart at `v`, the differential of each
simplex through `v`, which is injective on the directions of the simplex. -/
def IsVertexVectors (T : TriangulationB M) (v : Fin T.numVertices)
    (a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  ∀ t ∈ T.complex.faces, v ∈ t →
    ∃ (G : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))
      (L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ), 0 < δ ∧
    (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace t →
      G y = extChartAt (𝓡∂ (m + 1)) (T.toHomeomorph (T.complex.vertex v)) (T.toHomeomorph y)) ∧
    (∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace t ∩ Metric.ball (Pi.single v 1) δ →
        T.toHomeomorph y ∈ (chartAt (EuclideanHalfSpace (m + 1))
          (T.toHomeomorph (T.complex.vertex v))).source) ∧
    ContDiffOn ℝ 1 G (closedFace t ∩ Metric.ball (Pi.single v 1) δ) ∧
    HasFDerivWithinAt G L (closedFace t) (Pi.single v 1) ∧
    ∀ z : Fin T.numVertices → ℝ, (∀ i ∉ t.erase v, z i = 0) →
      L (direction v z) = ∑ i, z i • a i ∧ (∑ i, z i • a i = 0 → z = 0)

/-- The vectors at the neighbours of a vertex: in the chart at the vertex the differential of
each simplex through it is given by them, and is injective on its directions. -/
theorem exists_vertexVectors (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) (v : Fin T.numVertices) :
    ∃ a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1)), IsVertexVectors T v a := by
  classical
  set x := T.complex.vertex v
  have hx : (x : Fin T.numVertices → ℝ) = Pi.single v 1 := T.complex.coe_vertex v
  have hxt : ∀ {t}, v ∈ t → (x : Fin T.numVertices → ℝ) ∈ closedFace t :=
    fun h => hx ▸ single_mem_closedFace h
  choose G L δ hδ hsrc hG hC hd hinj using
    fun t : {t // t ∈ T.complex.faces ∧ v ∈ t} => hT.exists_chartFun x t.2.1 (hxt t.2.2)
  let a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1)) := fun w =>
    if h : {v, w} ∈ T.complex.faces then
      L ⟨{v, w}, h, Finset.mem_insert_self v _⟩ (Pi.single w 1 - Pi.single v 1) else 0
  refine ⟨a, fun t ht hv => ⟨G ⟨t, ht, hv⟩, L ⟨t, ht, hv⟩, δ ⟨t, ht, hv⟩, hδ _, hG ⟨t, ht, hv⟩,
    hx ▸ hsrc ⟨t, ht, hv⟩, hx ▸ hC ⟨t, ht, hv⟩, hx ▸ hd ⟨t, ht, hv⟩, fun z hz => ?_⟩⟩
  have key : L ⟨t, ht, hv⟩ (direction v z) = ∑ i, z i • a i := by
    rw [direction_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ t.erase v
    · have hit := Finset.mem_of_mem_erase hi
      have he : {v, i} ∈ T.complex.faces := (T.complex.isRelLowerSet_faces ht).2
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hit)) (Finset.insert_nonempty _ _)
      rw [map_smul]
      refine congrArg (z i • ·) ?_
      simp only [a, dif_pos he]
      refine (TriangulationB.fderiv_eq_on_common (hd _) (hd _) (fun y hy => ?_)
        (hxt (Finset.mem_insert_self v _)) (hxt hv) ?_ ?_).symm
      · exact (hG _ ⟨y, mem_biUnion he hy.1⟩ hy.1).trans (hG _ ⟨y, mem_biUnion ht hy.2⟩ hy.2).symm
      all_goals rw [hx, add_sub_cancel]
      exacts [single_mem_closedFace (by simp), single_mem_closedFace hit]
    · simp [hz i hi]
  refine ⟨key, fun h0 => ?_⟩
  have hsupp : ∀ i, i ∉ t → direction v z i = 0 := fun i hi => by
    rw [direction_of_ne (show i ≠ v by rintro rfl; exact hi hv),
      hz i fun h => hi (Finset.mem_of_mem_erase h)]
  have h := hinj ⟨t, ht, hv⟩ _ hsupp (sum_direction v z) (key.trans h0)
  funext i
  rcases eq_or_ne i v with rfl | hi
  · exact hz i (Finset.notMem_erase i t)
  · rw [← direction_of_ne hi z, h]

omit [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- The interior directions of a simplex of top dimension at a vertex are met by points inside
the simplex, in the chart at the vertex. -/
theorem eventually_exists_point_of_direction {v : Fin T.numVertices}
    {a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1))} {t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.complex.faces) (hv : v ∈ t) (hcard : t.card = m + 2)
    {G : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin (m + 1))}
    {L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace t →
      G y = extChartAt (𝓡∂ (m + 1)) (T.toHomeomorph (T.complex.vertex v)) (T.toHomeomorph y))
    (hsrc : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace t ∩ Metric.ball (Pi.single v 1) δ →
        T.toHomeomorph y ∈ (chartAt (EuclideanHalfSpace (m + 1))
          (T.toHomeomorph (T.complex.vertex v))).source)
    (hC : ContDiffOn ℝ 1 G (closedFace t ∩ Metric.ball (Pi.single v 1) δ))
    (hd : HasFDerivWithinAt G L (closedFace t) (Pi.single v 1))
    (hlin : ∀ z : Fin T.numVertices → ℝ, (∀ i ∉ t.erase v, z i = 0) →
      L (direction v z) = ∑ i, z i • a i ∧ (∑ i, z i • a i = 0 → z = 0))
    {z : Fin T.numVertices → ℝ} (hz : ∀ i ∈ t.erase v, 0 < z i)
    (hz0 : ∀ i ∉ t.erase v, z i = 0) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ Y : T.complex.stdRealization,
      T.toHomeomorph Y ∈ (chartAt (EuclideanHalfSpace (m + 1))
        (T.toHomeomorph (T.complex.vertex v))).source ∧
      extChartAt (𝓡∂ (m + 1)) (T.toHomeomorph (T.complex.vertex v)) (T.toHomeomorph Y) =
        extChartAt (𝓡∂ (m + 1)) (T.toHomeomorph (T.complex.vertex v))
          (T.toHomeomorph (T.complex.vertex v)) + c • ∑ i, z i • a i ∧
      ∀ i, i ∈ t ↔ 0 < (Y : Fin T.numVertices → ℝ) i := by
  classical
  set p := T.toHomeomorph (T.complex.vertex v)
  set X : Fin T.numVertices → ℝ := Pi.single v 1
  -- coordinates at the vertices other than `v`
  let ext : (t.erase v → ℝ) →ₗ[ℝ] Fin T.numVertices → ℝ :=
    { toFun := fun u i => if h : i ∈ t.erase v then u ⟨i, h⟩ else 0
      map_add' := fun u u' => funext fun i => by
        by_cases h : i ∈ t.erase v <;>
          simp only [Pi.add_apply, dif_pos, dif_neg, h, not_false_iff, add_zero]
      map_smul' := fun c u => funext fun i => by
        by_cases h : i ∈ t.erase v <;>
          simp only [Pi.smul_apply, RingHom.id_apply, dif_pos, dif_neg, h, not_false_iff,
            smul_zero] }
  have hext : ∀ u, ∀ i ∉ t.erase v, ext u i = 0 := fun u i hi => dif_neg hi
  have hext' : ∀ u (i : t.erase v), ext u i = u i := fun u i => dif_pos i.2
  have hsum : ∀ u, ∑ i, ext u i = ∑ i, u i := fun u => by
    rw [← Finset.sum_subset (Finset.subset_univ (t.erase v)) fun i _ hi => hext u i hi,
      ← Finset.sum_coe_sort (t.erase v)]
    exact Finset.sum_congr rfl fun i _ => hext' u i
  let j : (t.erase v → ℝ) →ₗ[ℝ] Fin T.numVertices → ℝ :=
    { toFun := fun u => direction v (ext u)
      map_add' := fun u u' => by
        funext i
        simp [direction, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun c u => by
        funext i
        simp [direction, ← Finset.mul_sum]
        ring }
  let j' := j.toContinuousLinearMap
  have hLj : ∀ u, L (j' u) = ∑ i, ext u i • a i := fun u => (hlin _ (hext u)).1
  let e : (t.erase v → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L.comp j').toLinearMap
      ((injective_iff_map_eq_zero _).2 fun u hu => funext fun i => by
        rw [← hext' u i, (hlin _ (hext u)).2 ((hLj u).symm.trans hu)]
        rfl)
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hv,
        hcard, finrank_euclideanSpace_fin]; rfl)).toContinuousLinearEquiv
  let u₀ : t.erase v → ℝ := fun i => z i
  have hu₀ : ext u₀ = z := funext fun i => by
    by_cases h : i ∈ t.erase v
    · exact hext' u₀ ⟨i, h⟩
    · rw [hext u₀ i h, hz0 i h]
  obtain ⟨ρ, hρ, hρpos⟩ : ∃ ρ > 0, ∀ u ∈ Metric.closedBall u₀ ρ, ∀ i, 0 < u i := by
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (show ∀ᶠ u in 𝓝 u₀, ∀ i, 0 < u i from eventually_all.2 fun i =>
        ((continuous_apply i).tendsto u₀).eventually_const_lt (hz i i.2))
    exact ⟨ρ, hρ, fun u hu => h hu⟩
  -- the simplex near the vertex, in these coordinates
  let D : Set (t.erase v → ℝ) :=
    {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} ∩ j' ⁻¹' Metric.ball 0 δ
  have hmaps : MapsTo (fun u => X + j' u) D (closedFace t ∩ Metric.ball X δ) := fun u hu => by
    refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm] using hu.2⟩
    have := along_mem_closedFace hv (z := ext u) (fun i => ?_) (hext u) zero_le_one
      (by rw [one_mul, hsum]; exact hu.1.2)
    · simpa [along, j', j] using this
    · by_cases h : i ∈ t.erase v
      · exact (hext' u ⟨i, h⟩).ge.trans' (hu.1.1 _)
      · exact (hext u i h).ge
  have hDc : Convex ℝ D := by
    refine Convex.inter ?_ ((convex_ball 0 δ).linear_preimage j'.toLinearMap)
    intro u hu u' hu' s s' hs hs' hss
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hu.1 i)) (mul_nonneg hs' (hu'.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc s * ∑ i, u i + s' * ∑ i, u' i ≤ s * 1 + s' * 1 := by gcongr <;> [exact hu.2; exact hu'.2]
      _ = 1 := by rw [mul_one, mul_one, hss]
  have h0D : (0 : t.erase v → ℝ) ∈ D := ⟨⟨fun _ => le_rfl, by simp⟩, by simpa using hδ⟩
  -- small multiples of the ball lie in it
  have hsmall : ∀ η > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ Metric.closedBall u₀ ρ,
      c • u ∈ D ∩ Metric.ball 0 η ∧ ∑ i, c * u i < 1 := by
    intro η hη
    have h : ∀ᶠ u in 𝓝 (0 : t.erase v → ℝ),
        j' u ∈ Metric.ball 0 δ ∧ u ∈ Metric.ball 0 η ∧ ∑ i, u i < 1 := by
      refine ((j'.continuous.tendsto 0).eventually (by
        rw [map_zero]; exact Metric.ball_mem_nhds _ hδ)).and
        (Filter.Eventually.and (Metric.ball_mem_nhds _ hη) ?_)
      exact (Continuous.tendsto (continuous_finsetSum _ fun i _ => continuous_apply i)
        0).eventually_lt_const (by simp)
    obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff.1 h
    have hc : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * (‖u₀‖ + ρ) < r :=
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_id.mul continuous_const).tendsto (0 : ℝ)).eventually_lt_const (by simpa))
    filter_upwards [hc, eventually_mem_nhdsWithin] with c hc (hc0 : (0 : ℝ) < c) u hu
    have hn : dist (c • u) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc0.le]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc0.le) hc
      have : ‖u - u₀‖ ≤ ρ := by simpa [dist_eq_norm] using hu
      linarith [norm_le_norm_add_norm_sub' u u₀]
    obtain ⟨h1, h2, h3⟩ := hrh hn
    refine ⟨⟨⟨⟨fun i => mul_nonneg hc0.le (hρpos u hu i).le, h3.le⟩, h1⟩, h2⟩, ?_⟩
    simpa using h3
  have hball : ∀ {c : ℝ}, 0 < c →
      Metric.closedBall (c • u₀) (c * ρ) = (c • ·) '' Metric.closedBall u₀ ρ := fun {c} hc => by
    have h := smul_closedBall c u₀ hρ.le
    rw [Real.norm_of_nonneg hc.le] at h
    exact h.symm
  have hDint : (interior D).Nonempty := by
    obtain ⟨c, hc, hc0⟩ := ((hsmall 1 one_pos).and eventually_mem_nhdsWithin).exists
    refine ⟨c • u₀, mem_interior_iff_mem_nhds.2 (mem_of_superset
      (Metric.closedBall_mem_nhds _ (mul_pos (mem_Ioi.1 hc0) hρ)) ?_)⟩
    rw [hball (mem_Ioi.1 hc0)]
    rintro _ ⟨u, hu, rfl⟩
    exact (hc u hu).1.1
  let f : (t.erase v → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun u => G (X + j' u)
  have hfC : ContDiffOn ℝ 1 f D :=
    hC.comp (contDiff_const.add j'.contDiff).contDiffOn hmaps
  have hfd : HasFDerivWithinAt f (e : (t.erase v → ℝ) →L[ℝ] _) D 0 := by
    have h1 : HasFDerivWithinAt (fun u => X + j' u) j' D 0 := j'.hasFDerivWithinAt.const_add X
    exact (show HasFDerivWithinAt G L (closedFace t) (X + j' 0) by simpa using hd).comp
      (0 : t.erase v → ℝ) h1 fun u hu => (hmaps hu).1
  -- near the vertex the simplex is close to its differential
  set κ := ‖(e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (t.erase v → ℝ))‖₊ + 1 with hκ
  have hκ0 : (0 : ℝ) < κ := by simp [hκ]; positivity
  let rinv : (e : (t.erase v → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).NonlinearRightInverse :=
    { toFun := e.symm
      nnnorm := κ
      bound' := fun w =>
        ((e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (t.erase v → ℝ)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (show
          ‖(e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (t.erase v → ℝ))‖ ≤ (κ : ℝ) by
            rw [hκ, NNReal.coe_add, coe_nnnorm]; simp) (norm_nonneg w))
      right_inv' := e.apply_symm_apply }
  have hεpos : (0 : ℝ) < ρ / (κ * (‖u₀‖ + ρ)) :=
    div_pos hρ (mul_pos hκ0 (by linarith [norm_nonneg u₀]))
  set ε : NNReal := ⟨ρ / (κ * (‖u₀‖ + ρ)), hεpos.le⟩
  obtain ⟨η, hη, happ⟩ : ∃ η > 0, ApproximatesLinearOn f (e : (t.erase v → ℝ) →L[ℝ] _)
      (D ∩ Metric.ball 0 η) ε := by
    have hud : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDc hDint
    have hc := (hfC.continuousOn_fderivWithin hud le_rfl) 0 h0D
    rw [ContinuousWithinAt, hfd.fderivWithin (hud 0 h0D), Metric.tendsto_nhdsWithin_nhds] at hc
    obtain ⟨η, hη, h⟩ := hc ε hεpos
    refine ⟨η, hη, fun u hu u' hu' => ?_⟩
    refine (hDc.inter (convex_ball 0 η)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => ((hfC.differentiableOn one_ne_zero) w hw.1).hasFDerivWithinAt.mono
        inter_subset_left) (fun w hw => ?_) hu' hu
    rw [← dist_eq_norm]
    exact (h hw.1 hw.2).le
  filter_upwards [hsmall η hη, eventually_mem_nhdsWithin] with c hc (hc0 : (0 : ℝ) < c)
  have hsub : Metric.closedBall (c • u₀) (c * ρ) ⊆ D ∩ Metric.ball 0 η := by
    rw [hball hc0]
    rintro _ ⟨u, hu, rfl⟩
    exact (hc u hu).1
  have hf0 : f 0 = extChartAt (𝓡∂ (m + 1)) p p := by
    have := hG (T.complex.vertex v) (by rw [T.complex.coe_vertex]; exact single_mem_closedFace hv)
    rw [T.complex.coe_vertex] at this
    simp only [f, map_zero, add_zero]
    exact this
  have hmem : extChartAt (𝓡∂ (m + 1)) p p + c • ∑ i, z i • a i ∈
      Metric.closedBall (f (c • u₀)) (((κ : ℝ)⁻¹ - ε) * (c * ρ)) := by
    have h := happ (c • u₀) (hsub (Metric.mem_closedBall_self (mul_nonneg hc0.le hρ.le)))
      0 ⟨h0D, Metric.mem_ball_self hη⟩
    rw [sub_zero, map_smul, hf0, show (e : (t.erase v → ℝ) →L[ℝ] _) u₀ = ∑ i, z i • a i from
      (hLj u₀).trans (by rw [hu₀]), norm_smul, Real.norm_of_nonneg hc0.le] at h
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, ← sub_sub]
    refine h.trans ?_
    have hεeq : (ε : ℝ) * (‖u₀‖ + ρ) = ρ / κ := by
      change ρ / (κ * (‖u₀‖ + ρ)) * (‖u₀‖ + ρ) = ρ / κ
      have : ‖u₀‖ + ρ ≠ 0 := (by linarith [norm_nonneg u₀] : (0 : ℝ) < ‖u₀‖ + ρ).ne'
      field_simp
    rw [show (ε : ℝ) * (c * ‖u₀‖) = c * ((ε : ℝ) * (‖u₀‖ + ρ) - ε * ρ) by ring, hεeq]
    exact le_of_eq (by ring)
  obtain ⟨u', hu', hfu⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse rinv
    (mul_nonneg hc0.le hρ.le) hsub hmem
  obtain ⟨u, hu, rfl⟩ := (hball hc0).subset hu'
  obtain ⟨⟨hD, -⟩, hlt⟩ := hc u hu
  have hY := hmaps hD
  refine ⟨⟨_, mem_biUnion ht hY.1⟩, hsrc _ hY, (hG ⟨_, mem_biUnion ht hY.1⟩ hY.1).symm.trans hfu,
    fun i => ⟨fun hi => ?_, fun hi => by_contra fun h => hi.ne' (hY.1.2 i h)⟩⟩
  show 0 < X i + direction v (ext (c • u)) i
  rcases eq_or_ne i v with rfl | hiv
  · simp only [direction, hext _ _ (Finset.notMem_erase i t), X, Pi.single_eq_same, zero_sub,
      one_mul, hsum, Pi.smul_apply, smul_eq_mul]
    linarith
  · have hi' := Finset.mem_erase.2 ⟨hiv, hi⟩
    rw [direction_of_ne hiv, hext' _ ⟨i, hi'⟩, show X i = 0 from Pi.single_eq_of_ne hiv _, zero_add]
    exact mul_pos hc0 (hρpos u hu _)

variable (T) in
/-- The boundary consists of the points supported in `B`. -/
def IsBoundaryVertexSet (B : Finset (Fin T.numVertices)) : Prop :=
  ∀ y : T.complex.stdRealization, (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph y) ↔
    ∀ i, (y : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ B

variable (T) in
/-- The boundary consists of the points whose supports are in the set of faces `Bd`, which need
not be full. -/
def IsBoundarySet (Bd : Set (Finset (Fin T.numVertices))) : Prop :=
  ∀ y : T.complex.stdRealization, (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph y) ↔
    Finset.univ.filter (fun i => (y : Fin T.numVertices → ℝ) i ≠ 0) ∈ Bd

omit [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- A boundary on a full set of vertices is given by the faces inside the set. -/
theorem IsBoundaryVertexSet.isBoundarySet {B : Finset (Fin T.numVertices)}
    (hB : IsBoundaryVertexSet (m := m) T B) : IsBoundarySet (m := m) T {s | s ⊆ B} := fun y =>
  (hB y).trans ⟨fun h i hi => h i (Finset.mem_filter.1 hi).2,
    fun h i hi => h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩

/-- The faces of a face in the boundary are in the boundary. -/
theorem IsBoundarySet.mem_of_subset {Bd : Set (Finset (Fin T.numVertices))}
    (hB : IsBoundarySet (m := m) T Bd) {t s : Finset (Fin T.numVertices)}
    (ht : t ∈ T.complex.faces) (htB : t ∈ Bd) (hst : s ⊆ t) (hs : s.Nonempty) : s ∈ Bd := by
  classical
  obtain ⟨x, hx, hxpos, -⟩ := TriangulationB.exists_barycentre ht
  obtain ⟨y, hy, hypos, -⟩ :=
    TriangulationB.exists_barycentre ((T.complex.isRelLowerSet_faces ht).2 hst hs)
  let γ : ℝ → Fin T.numVertices → ℝ := fun c => (1 - c) • y.1 + c • x.1
  have hseg : ∀ c ∈ Icc (0 : ℝ) 1, γ c ∈ closedFace t := fun c hc =>
    convex_closedFace t (closedFace_mono hst hy) hx (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)
  let Γ : Icc (0 : ℝ) 1 → T.complex.stdRealization := fun c =>
    ⟨γ c, mem_biUnion ht (hseg c c.2)⟩
  have hΓ : Continuous Γ := Continuous.subtype_mk (by fun_prop) _
  have hsupp : ∀ {u : T.complex.stdRealization} {r : Finset (Fin T.numVertices)},
      (u : Fin T.numVertices → ℝ) ∈ closedFace r → (∀ i ∈ r, 0 < u.1 i) →
      Finset.univ.filter (fun i => u.1 i ≠ 0) = r := fun hu hpos => Finset.ext fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by_contra fun hn => h (hu.2 i hn), fun h => (hpos i h).ne'⟩
  have hbd : ∀ c : Icc (0 : ℝ) 1, (c : ℝ) ≠ 0 →
      (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph (Γ c)) := fun c hc => by
    rw [hB, hsupp (hseg c c.2) fun i hi => ?_]
    · exact htB
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 c.2.2) (hy.1.1 i))
        (mul_pos (lt_of_le_of_ne c.2.1 (Ne.symm hc)) (hxpos i hi))
  have hclosed : IsClosed {c | (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph (Γ c))} :=
    ((𝓡∂ (m + 1)).isClosed_boundary (M := M) one_ne_zero).preimage
      (T.toHomeomorph.continuous.comp hΓ)
  let c₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h0 : (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph (Γ c₀)) := by
    let u : ℕ → Icc (0 : ℝ) 1 := fun n => ⟨1 / (n + 1), by positivity,
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    refine hclosed.mem_of_tendsto (tendsto_subtype_rng.2 ?_ : Tendsto u atTop (𝓝 c₀))
      (Eventually.of_forall fun n => hbd _ (by simp [u]; positivity))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Γ c₀ = y := Subtype.ext (by simp [Γ, γ, c₀])
  rwa [he, hB, hsupp hy hypos] at h0

variable {B : Finset (Fin T.numVertices)} {Bd : Set (Finset (Fin T.numVertices))}
  {v : Fin T.numVertices}
  {a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1))}

/-- The simplices of top dimension at `v`, without `v`. -/
def topLink (T : TriangulationB M) (v : Fin T.numVertices) :
    Finset (Finset (Fin T.numVertices)) := by
  classical
  exact (Finset.univ.filter fun t => t ∈ T.complex.faces ∧ t.card = m + 2 ∧ v ∈ t).image
    (·.erase v)

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- Membership in the link of top simplices. -/
theorem mem_topLink {q : Finset (Fin T.numVertices)} :
    q ∈ topLink (m := m) T v ↔
      ∃ t ∈ T.complex.faces, t.card = m + 2 ∧ v ∈ t ∧ t.erase v = q := by
  simp [topLink, and_assoc]

/-- Every simplex at `v` lies in a top one. -/
theorem exists_topLink_superset (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) {t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.complex.faces) (hv : v ∈ t) : ∃ q ∈ topLink (m := m) T v, t.erase v ⊆ q := by
  obtain ⟨t', ht', hc, hsub⟩ := hT.exists_top_containing ht
  rw [finrank_euclideanSpace_fin] at hc
  exact ⟨_, mem_topLink.2 ⟨t', ht', hc, hsub hv, rfl⟩, Finset.erase_subset_erase v hsub⟩

omit [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- The cone vectors of different top simplices at `v` differ inside. -/
theorem topLink_disjoint
    (ha : IsVertexVectors T v a)
    {q r : Finset (Fin T.numVertices)} (hq : q ∈ topLink (m := m) T v)
    (hr : r ∈ topLink (m := m) T v) {y z : Fin T.numVertices → ℝ} (hy : ∀ i ∈ q, 0 < y i)
    (hy0 : ∀ i ∉ q, y i = 0) (hz : ∀ i ∈ r, 0 < z i) (hz0 : ∀ i ∉ r, z i = 0)
    (h : ∑ i, y i • a i = ∑ i, z i • a i) : q = r := by
  obtain ⟨t, ht, hc, hv, rfl⟩ := mem_topLink.1 hq
  obtain ⟨t', ht', hc', hv', rfl⟩ := mem_topLink.1 hr
  obtain ⟨G, L, δ, hδ, hG, hs, hC, hd, hl⟩ := ha t ht hv
  obtain ⟨G', L', δ', hδ', hG', hs', hC', hd', hl'⟩ := ha t' ht' hv'
  obtain ⟨c, ⟨Y, hY, hYc, hYt⟩, ⟨Z, hZ, hZc, hZt⟩⟩ :=
    ((eventually_exists_point_of_direction ht hv hc hδ hG hs hC hd hl hy hy0).and
      (eventually_exists_point_of_direction ht' hv' hc' hδ' hG' hs' hC' hd' hl' hz hz0)).exists
  have : T.toHomeomorph Y = T.toHomeomorph Z :=
    (extChartAt (𝓡∂ (m + 1)) (T.toHomeomorph (T.complex.vertex v))).injOn
      (by rwa [extChartAt_source]) (by rwa [extChartAt_source]) (by rw [hYc, hZc, h])
  have e : t = t' := Finset.ext fun i => by rw [hYt, hZt, T.toHomeomorph.injective this]
  rw [e]

/-- A ridge at `v` that is not on the boundary lies in a second top simplex. -/
theorem exists_topLink_mate (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hB : IsBoundarySet (m := m) T Bd) {q : Finset (Fin T.numVertices)}
    (hq : q ∈ topLink (m := m) T v) {i : Fin T.numVertices} (hi : i ∈ q)
    (hout : insert v (q.erase i) ∉ Bd) :
    ∃ r ∈ topLink (m := m) T v, r ≠ q ∧ q.erase i ⊆ r := by
  obtain ⟨t, ht, hc, hv, rfl⟩ := mem_topLink.1 hq
  obtain ⟨hiv, hit⟩ := Finset.mem_erase.1 hi
  have hr : insert v ((t.erase v).erase i) = t.erase i := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, -, h2⟩)
      exacts [⟨hiv.symm, hv⟩, ⟨h1, h2⟩]
    · rintro ⟨h1, h2⟩
      tauto
  rw [hr] at hout
  obtain ⟨x, hx, hxpos, hxs⟩ := TriangulationB.exists_barycentre
    ((T.complex.isRelLowerSet_faces ht).2 (Finset.erase_subset i t)
      ⟨v, Finset.mem_erase.2 ⟨hiv.symm, hv⟩⟩)
  have hint : (𝓡∂ (m + 1)).IsInteriorPoint (T.toHomeomorph x) :=
    ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => hout <| by
      convert (hB x).1 hb using 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hl => (hxpos l hl).ne', fun hl => by_contra fun hn => hl (hx.2 l hn)⟩
  have hc1 : t.card = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) + 1 := by
    rw [finrank_euclideanSpace_fin, hc]
  obtain ⟨τ, hτ, hτc, hne, hsub⟩ := hT.exists_ridge_mate_of_isInteriorPoint ht hc1 hit x hint hx hxs
  have hvτ : v ∈ τ := hsub (Finset.mem_erase.2 ⟨hiv.symm, hv⟩)
  refine ⟨_, mem_topLink.2 ⟨τ, hτ, hτc.trans (hc1.symm.trans hc), hvτ, rfl⟩, fun he => hne ?_,
    fun l hl => ?_⟩
  · rw [← Finset.insert_erase hvτ, he, Finset.insert_erase hv]
  · obtain ⟨hli, hl⟩ := Finset.mem_erase.1 hl
    exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hl,
      hsub (Finset.mem_erase.2 ⟨hli, Finset.mem_of_mem_erase hl⟩)⟩

/-- They are those supported in the top simplices of the link. -/
theorem linkCone_eq (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) :
    linkCone T.complex v = {z | (∀ i, 0 ≤ z i) ∧ ∃ q ∈ topLink (m := m) T v, ∀ i ∉ q, z i = 0} := by
  ext z
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hv, hz⟩ => ?_, fun ⟨q, hq, hz⟩ => ?_⟩
  · obtain ⟨q, hq, hsub⟩ := exists_topLink_superset hT ht hv
    exact ⟨q, hq, fun i hi => hz i fun h => hi (hsub h)⟩
  · obtain ⟨t, ht, -, hv, rfl⟩ := mem_topLink.1 hq
    exact ⟨t, ht, hv, hz⟩

/-- The fan at a vertex off the boundary is complete. -/
theorem exists_innerFan (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hB : IsBoundarySet (m := m) T Bd) (hv : {v} ∉ Bd) :
    ∃ a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1)),
      InjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) ∧
      SurjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) univ := by
  classical
  obtain ⟨a, ha⟩ := exists_vertexVectors hT v
  refine ⟨a, ?_⟩
  rw [linkCone_eq hT]
  obtain ⟨q₀, hq₀, -⟩ := exists_topLink_superset hT (T.complex.singleton_mem v)
    (Finset.mem_singleton_self v)
  refine Fan.injOn_and_surjOn_of_ridges a (topLink (m := m) T v) ⟨q₀, hq₀⟩ (fun q hq => ?_)
    (fun q hq z hz => ?_) (fun q hq r hr y z hy hy0 hz hz0 h =>
      topLink_disjoint ha hq hr hy hy0 hz hz0 h)
    (fun q hq i hi => exists_topLink_mate hT hB hq hi fun h => ?_)
  · obtain ⟨t, -, hc, hvt, rfl⟩ := mem_topLink.1 hq
    rw [Finset.card_erase_of_mem hvt, hc, finrank_euclideanSpace_fin]
    rfl
  · obtain ⟨t, ht, -, hvt, rfl⟩ := mem_topLink.1 hq
    obtain ⟨G, L, δ, -, -, -, -, -, hl⟩ := ha t ht hvt
    exact (hl z hz).2
  · obtain ⟨t, ht, -, hvt, rfl⟩ := mem_topLink.1 hq
    refine hv (hB.mem_of_subset ?_ h (by simp) (Finset.singleton_nonempty v))
    exact (T.complex.isRelLowerSet_faces ht).2 (Finset.insert_subset hvt
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) (Finset.insert_nonempty _ _)

/-- At a vertex of the boundary the vectors of the neighbours point inwards, those of neighbours
in `B` along the boundary. -/
theorem coord_zero_nonneg (hB : IsBoundarySet (m := m) T Bd) (hv : {v} ∈ Bd)
    (ha : IsVertexVectors T v a)
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces) (hvt : v ∈ t)
    {z : Fin T.numVertices → ℝ} (h0 : ∀ i, 0 ≤ z i) (hz : ∀ i ∉ t.erase v, z i = 0) :
    0 ≤ (∑ i, z i • a i) 0 ∧
      (insert v (Finset.univ.filter fun i => z i ≠ 0) ∈ Bd → (∑ i, z i • a i) 0 = 0) := by
  classical
  obtain ⟨G, L, δ, hδ, hG, hs, -, hd, hl⟩ := ha t ht hvt
  rw [← (hl z hz).1]
  set w := direction v z
  set X : Fin T.numVertices → ℝ := Pi.single v 1
  let g : ℝ → ℝ := fun c => G (along v z c) 0
  -- the curve stays in the simplex and in the chart
  have hstay : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧
      c * ∑ i, z i < 1 ∧ along v z c ∈ closedFace t ∩ Metric.ball X δ := by
    have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * ∑ i, z i < 1 := eventually_nhdsWithin_of_eventually_nhds
      (((continuous_id.mul continuous_const).tendsto (0 : ℝ)).eventually_lt_const (by simp))
    have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), along v z c ∈ Metric.ball X δ :=
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ) :
          Tendsto (along v z) (𝓝 0) (𝓝 (along v z 0))).eventually
          (Metric.isOpen_ball.mem_nhds (by simpa [along, X] using hδ)))
    filter_upwards [h1, h2, eventually_mem_nhdsWithin] with c hc1 hc2 (hc0 : (0 : ℝ) < c)
    exact ⟨hc0, hc1, along_mem_closedFace hvt h0 hz hc0.le hc1.le, hc2⟩
  have hXt : X ∈ closedFace t := single_mem_closedFace hvt
  have hb : (𝓡∂ (m + 1)).IsBoundaryPoint (T.toHomeomorph (T.complex.vertex v)) :=
    (hB _).2 <| by
      convert hv using 1
      ext i
      simp [T.complex.coe_vertex, Pi.single_apply]
  have hg0 : g 0 = 0 := by
    show G (along v z 0) 0 = 0
    rw [show along v z 0 = ((T.complex.vertex v : T.complex.stdRealization) :
      Fin T.numVertices → ℝ) by simp [along, T.complex.coe_vertex],
      hG _ (by rw [T.complex.coe_vertex]; exact hXt)]
    exact (isBoundaryPoint_iff_extChartAt (mem_chart_source _ _)).1 hb
  -- the derivative along the curve
  obtain ⟨s, hs0, hs1, hseg⟩ : ∃ s > 0, s ≤ 1 ∧ ∀ c ∈ Icc (0 : ℝ) s, c * ∑ i, z i ≤ 1 := by
    have hS : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => h0 i
    refine ⟨1 / (1 + ∑ i, z i), by positivity, (div_le_one (by positivity)).2 (by linarith),
      fun c hc => ?_⟩
    refine (mul_le_mul_of_nonneg_right hc.2 hS).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hder : HasDerivWithinAt g (L w 0) (Icc 0 1) 0 := by
    have hγ : HasDerivWithinAt (along v z) w (Icc 0 s) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add X).hasDerivWithinAt (s := Icc 0 s)
      rw [one_smul] at h
      exact h
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) (hd.comp_hasDerivWithinAt_of_eq 0 hγ
        (fun c hc => along_mem_closedFace hvt h0 hz hc.1 (hseg c hc)) (by simp [along, X]))
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hs0))
      fun c hc => ⟨hc.1.1, le_of_lt hc.2⟩
  refine ⟨nonneg_of_hasDerivWithinAt_Icc hder hg0 ?_, fun hzB => ?_⟩
  · filter_upwards [hstay] with c ⟨_, _, hc⟩
    show 0 ≤ G (along v z c) 0
    rw [hG ⟨_, mem_biUnion ht hc.1⟩ hc.1]
    exact extChartAt_zero_nonneg _ _
  · have hzero : ∀ᶠ c in 𝓝[>] (0 : ℝ), g c = 0 := by
      filter_upwards [hstay] with c ⟨hc0, hc1, hc⟩
      show G (along v z c) 0 = 0
      rw [hG ⟨_, mem_biUnion ht hc.1⟩ hc.1, ← isBoundaryPoint_iff_extChartAt (hs _ hc), hB]
      convert hzB using 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rcases eq_or_ne i v with rfl | hiv
      · have : along i z c i = 1 - c * ∑ j, z j := by
          simp [along, direction, hz i (Finset.notMem_erase i t)]
          ring
        simp only [this, true_or, iff_true, ne_eq]
        linarith
      · simp [along, direction_of_ne hiv, hiv, hc0.ne']
    refine le_antisymm ?_ (nonneg_of_hasDerivWithinAt_Icc hder hg0 (hzero.mono fun c hc => hc.ge))
    have := nonneg_of_hasDerivWithinAt_Icc hder.neg (by simp [hg0])
      (hzero.mono fun c hc => by simp [hc])
    linarith

/-- The reflection in the boundary of the half space. -/
def mirror : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.id - (2 : ℝ) •
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).toLinearMap.smulRight
      (EuclideanSpace.single 0 1)

/-- The mirror image has the opposite height. -/
theorem mirror_apply_zero (w : EuclideanSpace ℝ (Fin (m + 1))) : mirror w 0 = -w 0 := by
  simp [mirror]
  ring

/-- The boundary is fixed by the mirror. -/
theorem mirror_of_zero {w : EuclideanSpace ℝ (Fin (m + 1))} (h : w 0 = 0) : mirror w = w := by
  simp [mirror, h]

/-- Two reflections undo each other. -/
theorem mirror_mirror (w : EuclideanSpace ℝ (Fin (m + 1))) : mirror (mirror w) = w := by
  ext i
  rcases eq_or_ne i 0 with rfl | h <;> simp [mirror, *]
  all_goals ring

/-- The copy of a vertex on a side, the vertices in `B` being shared. -/
def side (B : Finset (Fin T.numVertices)) (b : Bool) (i : Fin T.numVertices) :
    Fin T.numVertices × Bool :=
  (i, b && decide (i ∉ B))

omit [IsManifold (𝓡∂ (m + 1)) 1 M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] in
/-- A copy keeps different vertices apart. -/
theorem side_injective (b : Bool) : Function.Injective (side B b) := fun _ _ h =>
  congrArg Prod.fst h

omit [IsManifold (𝓡∂ (m + 1)) 1 M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] in
/-- The two copies of a set differ unless it lies in `B`. -/
theorem image_side_eq_iff {q r : Finset (Fin T.numVertices)} {b b' : Bool}
    (h : q.image (side B b) = r.image (side B b')) : q = r ∧ (b ≠ b' → q ⊆ B) := by
  have hq : q = r := by
    have := congrArg (Finset.image Prod.fst) h
    simpa [Finset.image_image, Function.comp_def, side] using this
  refine ⟨hq, fun hne i hi => by_contra fun hiB => hne ?_⟩
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (h.subset (Finset.mem_image_of_mem _ hi))
  obtain rfl : l = i := congrArg Prod.fst hl
  simpa [side, hiB] using (congrArg Prod.snd hl).symm

/-- The coefficients of one side, read on the two copies. -/
def onSide (B : Finset (Fin T.numVertices)) (b : Bool) (z : Fin T.numVertices → ℝ) :
    Fin T.numVertices × Bool → ℝ :=
  fun p => if p = side B b p.1 then z p.1 else 0

omit [IsManifold (𝓡∂ (m + 1)) 1 M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] in
/-- The value at the copy on the side. -/
theorem onSide_side (b : Bool) (z : Fin T.numVertices → ℝ) (i : Fin T.numVertices) :
    onSide B b z (side B b i) = z i :=
  if_pos rfl

omit [IsManifold (𝓡∂ (m + 1)) 1 M] in
/-- A sum over the two copies of coefficients of one side. -/
theorem sum_onSide {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : Fin T.numVertices × Bool → F)
    (b : Bool) (z : Fin T.numVertices → ℝ) :
    ∑ p, onSide B b z p • f p = ∑ i, z i • f (side B b i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (side B b))) fun p _ hp => ?_,
    Finset.sum_image fun _ _ _ _ h => side_injective b h]
  · simp only [onSide_side]
  · rw [onSide, if_neg fun e => hp (Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, e.symm⟩),
      zero_smul]

/-- **The fan at a vertex of the boundary.** The cones of the link of a vertex of the boundary
fill the half space once, and lie in its boundary exactly over the faces of the boundary. -/
theorem exists_boundarySetFan (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hBd : IsBoundarySet (m := m) T Bd) (hv : {v} ∈ Bd) :
    ∃ a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1)),
      InjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) ∧
      SurjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) {w | 0 ≤ w 0} ∧
      ∀ z ∈ linkCone T.complex v, 0 ≤ (∑ i, z i • a i) 0 ∧
        ((∑ i, z i • a i) 0 = 0 ↔ insert v (Finset.univ.filter fun i => z i ≠ 0) ∈ Bd) := by
  classical
  obtain ⟨a, ha⟩ := exists_vertexVectors hT v
  refine ⟨a, ?_⟩
  -- the neighbours along the boundary
  set B : Finset (Fin T.numVertices) := Finset.univ.filter fun i => a i 0 = 0
  have hBmem : ∀ {i}, i ∈ B ↔ a i 0 = 0 := by simp [B]
  set S := topLink (m := m) T v
  have hsign : ∀ z ∈ linkCone T.complex v, 0 ≤ (∑ i, z i • a i) 0 ∧
      (insert v (Finset.univ.filter fun i => z i ≠ 0) ∈ Bd → (∑ i, z i • a i) 0 = 0) := by
    rintro z ⟨h0, t, ht, hvt, hz⟩
    exact coord_zero_nonneg hBd hv ha ht hvt h0 hz
  have hind : ∀ q ∈ S, ∀ z : Fin T.numVertices → ℝ, (∀ i ∉ q, z i = 0) → ∑ i, z i • a i = 0 →
      z = 0 := fun q hq z hz => by
    obtain ⟨t, ht, -, hvt, rfl⟩ := mem_topLink.1 hq
    obtain ⟨G, L, δ, -, -, -, -, -, hl⟩ := ha t ht hvt
    exact (hl z hz).2
  have hcard : ∀ q ∈ S, q.card = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := fun q hq => by
    obtain ⟨t, -, hc, hvt, rfl⟩ := mem_topLink.1 hq
    rw [Finset.card_erase_of_mem hvt, hc, finrank_euclideanSpace_fin]
    rfl
  have hai : ∀ q ∈ S, ∀ i ∈ q, 0 ≤ a i 0 ∧ (i ∈ B → a i 0 = 0) := fun q hq i hi => by
    obtain ⟨t, ht, -, hvt, rfl⟩ := mem_topLink.1 hq
    have := (hsign (Pi.single i 1) ⟨fun l => by rw [Pi.single_apply]; split_ifs <;> norm_num,
      t, ht, hvt, fun l hl => Pi.single_eq_of_ne (fun e => hl (by rw [e]; exact hi)) _⟩).1
    simp [Pi.single_apply, ite_smul] at this
    exact ⟨this, hBmem.1⟩
  -- a top simplex leaves the boundary
  have hout : ∀ q ∈ S, ¬q ⊆ B := fun q hq hqB => by
    obtain ⟨R, hR, hR0, -⟩ := Fan.exists_coordinates (hcard q hq) (hind q hq)
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0)
      (hR (EuclideanSpace.single 0 1))
    simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_eq_zero fun i _ => ?_] at h
    · simp at h
    · by_cases hi : i ∈ q
      · rw [(hai q hq i hi).2 (hqB hi), mul_zero]
      · rw [hR0 _ i hi, zero_mul]
  have hpos : ∀ q ∈ S, ∀ y : Fin T.numVertices → ℝ, (∀ i ∈ q, 0 < y i) → (∀ i ∉ q, y i = 0) →
      0 < (∑ i, y i • a i) 0 := by
    intro q hq y hy hy0
    obtain ⟨R, hR, hR0, -⟩ := Fan.exists_coordinates (hcard q hq) (hind q hq)
    have hex : ∃ i ∈ q, 0 < a i 0 := by
      by_contra! hall
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0)
        (hR (EuclideanSpace.single 0 1))
      simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul] at h
      rw [Finset.sum_eq_zero fun i _ => ?_] at h
      · simp at h
      · by_cases hi : i ∈ q
        · rw [le_antisymm (hall i hi) (hai q hq i hi).1, mul_zero]
        · rw [hR0 _ i hi, zero_mul]
    obtain ⟨i, hi, hpi⟩ := hex
    simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hy i hi) hpi⟩
    by_cases hl : l ∈ q
    · exact mul_nonneg (hy l hl).le (hai q hq l hl).1
    · rw [hy0 l hl, zero_mul]
  -- the ridges in the boundary lie along it
  have hridgeB : ∀ q ∈ S, ∀ i, insert v (q.erase i) ∈ Bd → q.erase i ⊆ B := by
    intro q hq i hr l hl
    have hlc : ∀ u, (q.erase i).sum (fun k => Pi.single k (1 : ℝ)) u =
        if u ∈ q.erase i then 1 else 0 := fun u => by simp [Finset.sum_apply, Pi.single_apply]
    obtain ⟨t, ht, -, hvt, rfl⟩ := mem_topLink.1 hq
    have hmem : (fun u => if u ∈ (t.erase v).erase i then (1 : ℝ) else 0) ∈
        linkCone T.complex v :=
      ⟨fun u => by dsimp only; split_ifs <;> norm_num, t, ht, hvt,
        fun u hu => if_neg fun h => hu (Finset.mem_of_mem_erase h)⟩
    have h0 := (hsign _ hmem).2 (by
      convert hr using 2
      ext u
      simp)
    simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h0
    exact hBmem.2 ((Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      (hai _ hq k (Finset.mem_of_mem_erase hk)).1).1 h0 l hl)
  -- the doubled fan
  let a' : Fin T.numVertices × Bool → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => if p.2 then mirror (a p.1) else a p.1
  have ha' : ∀ q ∈ S, ∀ (b : Bool) (z : Fin T.numVertices → ℝ), (∀ i ∉ q, z i = 0) →
      ∑ i, z i • a' (side B b i) =
        if b then mirror (∑ i, z i • a i) else ∑ i, z i • a i := by
    intro q hq b z hz
    cases b
    · simp [a', side]
    · rw [if_pos rfl, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      by_cases hi : i ∈ q
      · refine congrArg (z i • ·) ?_
        by_cases hiB : i ∈ B
        · simp [a', side, hiB, mirror_of_zero ((hai q hq i hi).2 hiB)]
        · simp [a', side, hiB]
      · rw [hz i hi, zero_smul, zero_smul]
  let S' := S.image (fun q => q.image (side B false)) ∪ S.image (fun q => q.image (side B true))
  have hS' : ∀ {σ}, σ ∈ S' → ∃ q ∈ S, ∃ b, σ = q.image (side B b) := fun h => by
    rcases Finset.mem_union.1 h with h | h <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    exacts [⟨q, hq, false, rfl⟩, ⟨q, hq, true, rfl⟩]
  have hmemS' : ∀ {q}, q ∈ S → ∀ b, q.image (side B b) ∈ S' := fun hq b => by
    cases b
    exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)]
  -- coefficients on a copy of a simplex
  have hred : ∀ {q : Finset (Fin T.numVertices)} {b : Bool} {z' : Fin T.numVertices × Bool → ℝ},
      (∀ p ∉ q.image (side B b), z' p = 0) →
        ∃ z : Fin T.numVertices → ℝ, (∀ i ∉ q, z i = 0) ∧ z' = onSide B b z ∧
          ∀ i, z i = z' (side B b i) := by
    intro q b z' hz'
    refine ⟨fun i => z' (side B b i), fun i hi => hz' _ fun h => hi ?_, funext fun p => ?_,
      fun _ => rfl⟩
    · obtain ⟨l, hl, hli⟩ := Finset.mem_image.1 h
      exact side_injective b hli ▸ hl
    · by_cases hp : p = side B b p.1
      · conv_lhs => rw [hp]
        rw [onSide, if_pos hp]
      · rw [onSide, if_neg hp, hz' p fun h => hp ?_]
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
        rfl
  obtain ⟨q₀, hq₀, -⟩ := exists_topLink_superset hT (T.complex.singleton_mem v)
    (Finset.mem_singleton_self v)
  obtain ⟨hinj, hsurj⟩ :
      InjOn (fun z : Fin T.numVertices × Bool → ℝ => ∑ p, z p • a' p)
          {z | (∀ p, 0 ≤ z p) ∧ ∃ σ ∈ S', ∀ p ∉ σ, z p = 0} ∧
        SurjOn (fun z : Fin T.numVertices × Bool → ℝ => ∑ p, z p • a' p)
          {z | (∀ p, 0 ≤ z p) ∧ ∃ σ ∈ S', ∀ p ∉ σ, z p = 0} univ := by
    refine Fan.injOn_and_surjOn_of_ridges a' S' ⟨_, hmemS' hq₀ false⟩
      (fun σ hσ => ?hc) (fun σ hσ z' hz' h0 => ?hi) (fun σ hσ τ hτ y' z' hy hy0 hz hz0 h => ?hd)
      (fun σ hσ p hp => ?hr)
    case hc =>
      obtain ⟨q, hq, b, rfl⟩ := hS' hσ
      rw [Finset.card_image_of_injective _ (side_injective b), hcard q hq]
    case hi =>
      obtain ⟨q, hq, b, rfl⟩ := hS' hσ
      obtain ⟨z, hz, rfl, -⟩ := hred hz'
      rw [sum_onSide, ha' q hq b z hz] at h0
      have : ∑ i, z i • a i = 0 := by
        cases b
        · simpa using h0
        · simpa [mirror_mirror] using congrArg mirror h0
      rw [hind q hq z hz this]
      funext p
      simp [onSide]
    case hd =>
      obtain ⟨q, hq, b, rfl⟩ := hS' hσ
      obtain ⟨r, hr, c, rfl⟩ := hS' hτ
      obtain ⟨y, hys, rfl, hyv⟩ := hred hy0
      obtain ⟨z, hzs, rfl, hzv⟩ := hred hz0
      have hy' : ∀ i ∈ q, 0 < y i := fun i hi => by
        rw [hyv]; exact hy _ (Finset.mem_image_of_mem _ hi)
      have hz' : ∀ i ∈ r, 0 < z i := fun i hi => by
        rw [hzv]; exact hz _ (Finset.mem_image_of_mem _ hi)
      rw [sum_onSide, sum_onSide, ha' q hq b y hys, ha' r hr c z hzs] at h
      have hbc : b = c := by
        have h1 := hpos q hq y hy' hys
        have h2 := hpos r hr z hz' hzs
        have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0) h
        cases b <;> cases c <;>
          simp only [Bool.false_eq_true, if_false, if_true, mirror_apply_zero] at h3 <;>
          first | rfl | linarith
      subst hbc
      have h' : ∑ i, y i • a i = ∑ i, z i • a i := by
        cases b
        · simpa using h
        · simpa [mirror_mirror] using congrArg mirror h
      rw [topLink_disjoint ha hq hr hy' hys hz' hzs h']
    case hr =>
      obtain ⟨q, hq, b, rfl⟩ := hS' hσ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      rw [← Finset.image_erase (side_injective b)]
      by_cases hrB : insert v (q.erase i) ∈ Bd
      · have hrB' := hridgeB q hq i hrB
        refine ⟨q.image (side B !b), hmemS' hq _,
          fun he => hout q hq ((image_side_eq_iff he).2 (by simp)), ?_⟩
        rintro p hp
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
        have hlB : l ∈ B := hrB' hl
        refine Finset.mem_image.2 ⟨l, Finset.mem_of_mem_erase hl, ?_⟩
        simp [side, hlB]
      · obtain ⟨r, hr, hne, hsub⟩ := exists_topLink_mate hT hBd hq hi hrB
        exact ⟨r.image (side B b), hmemS' hr b, fun he => hne (image_side_eq_iff he).1,
          Finset.image_subset_image hsub⟩
  -- back to one side
  have hcopy : ∀ z ∈ linkCone T.complex v, ∀ b : Bool,
      onSide B b z ∈ {z' | (∀ p, 0 ≤ z' p) ∧ ∃ σ ∈ S', ∀ p ∉ σ, z' p = 0} := by
    intro z hz b
    rw [linkCone_eq hT] at hz
    obtain ⟨h0, q, hq, hzq⟩ := hz
    refine ⟨fun p => ?_, _, hmemS' hq b, fun p hp => ?_⟩
    · simp only [onSide]
      split_ifs
      exacts [h0 _, le_rfl]
    · simp only [onSide]
      split_ifs with h
      · exact hzq _ fun hm => hp (h ▸ Finset.mem_image_of_mem _ hm)
      · rfl
  have hval : ∀ z ∈ linkCone T.complex v, ∀ b : Bool, ∑ p, onSide B b z p • a' p =
      if b then mirror (∑ i, z i • a i) else ∑ i, z i • a i := by
    intro z hz b
    rw [linkCone_eq hT] at hz
    obtain ⟨-, q, hq, hzq⟩ := hz
    rw [sum_onSide, ha' q hq b z hzq]
  have no_mate_along : ∀ q ∈ S, ∀ i ∈ q, q.erase i ⊆ B → insert v (q.erase i) ∉ Bd → False := by
    -- a second top simplex on a ridge along the boundary would overlap the first
    intro q hq i hi hrB hn
    obtain ⟨r, hr, hne, hsub⟩ := exists_topLink_mate hT hBd hq hi hn
    obtain ⟨R, hR, hR0, -⟩ := Fan.exists_coordinates (hcard q hq) (hind q hq)
    obtain ⟨b, hb, hbe⟩ : ∃ b ∉ q.erase i, insert b (q.erase i) = r :=
      Finset.exists_eq_insert_iff.2 ⟨hsub, by
        rw [Finset.card_erase_add_one hi, hcard q hq, hcard r hr]⟩
    have hbr : b ∈ r := hbe ▸ Finset.mem_insert_self _ _
    have hiB : i ∉ B := fun h => hout q hq fun l hl =>
      if e : l = i then e ▸ h else hrB (Finset.mem_erase.2 ⟨e, hl⟩)
    have hbB : b ∉ B := fun h => hout r hr (hbe ▸ Finset.insert_subset h hrB)
    have hai0 : 0 < a i 0 := lt_of_le_of_ne (hai q hq i hi).1 fun h => hiB (hBmem.2 h.symm)
    have hab0 : 0 < a b 0 := lt_of_le_of_ne (hai r hr b hbr).1 fun h => hbB (hBmem.2 h.symm)
    have hci : 0 < R (a b) i := by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0) (hR (a b))
      simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul] at h
      rw [Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ i) h)] at h
      · exact (pos_iff_pos_of_mul_pos (h ▸ hab0)).2 hai0
      · by_cases hlq : l ∈ q
        · rw [hBmem.1 (hrB (Finset.mem_erase.2 ⟨hl, hlq⟩)), mul_zero]
        · rw [hR0 _ l hlq, zero_mul]
    obtain ⟨ε, hε, hεp⟩ : ∃ ε > (0 : ℝ), ∀ l, 0 < 1 + ε * R (a b) l := by
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, 0 < 1 + ε * R (a b) l :=
        eventually_all.2 fun l => eventually_nhdsWithin_of_eventually_nhds
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
            |>.eventually_const_lt (by simp))
      exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists.imp fun e he => he
    let w : Fin T.numVertices → ℝ := fun l => if l ∈ q.erase i then 1 else 0
    refine hne (topLink_disjoint ha hq hr (y := w + ε • R (a b)) (z := w + ε • Pi.single b 1)
      (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) ?_).symm
    · rcases eq_or_ne l i with rfl | hli
      · simpa [w] using mul_pos hε hci
      · simpa [w, hl, hli] using hεp l
    · simp [w, hl, hR0 _ l hl]
    · rw [← hbe] at hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simp only [w, Pi.add_apply, Pi.smul_apply, if_neg hb, Pi.single_eq_same, smul_eq_mul,
          mul_one, zero_add]
        exact hε
      · have hlb : l ≠ b := fun e => hb (e ▸ hl)
        simp only [w, Pi.add_apply, Pi.smul_apply, if_pos hl, Pi.single_eq_of_ne hlb, smul_zero,
          add_zero]
        exact one_pos
    · rw [← hbe] at hl
      simp only [Finset.mem_insert, not_or] at hl
      simp only [w, Pi.add_apply, Pi.smul_apply, if_neg hl.2, Pi.single_eq_of_ne hl.1, smul_zero,
        add_zero]
    · simp [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hR, Pi.single_apply,
        ite_smul]
  have hinj₀ : InjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) := fun y hy z hz h => by
    have h' := hinj (hcopy y hy false) (hcopy z hz false)
      (by simp only [hval y hy, hval z hz]; exact h)
    funext i
    simpa [onSide_side] using congrFun h' (side B false i)
  refine ⟨hinj₀, fun w hw => ?_, fun z hz => ⟨(hsign z hz).1, ?_, (hsign z hz).2⟩⟩
  · obtain ⟨z', ⟨h0, σ, hσ, hz'⟩, hzw⟩ := hsurj (mem_univ w)
    obtain ⟨q, hq, b, rfl⟩ := hS' hσ
    obtain ⟨z, hz, rfl, hzv⟩ := hred hz'
    have hzm : z ∈ linkCone T.complex v := by
      rw [linkCone_eq hT]
      exact ⟨fun i => hzv i ▸ h0 _, q, hq, hz⟩
    refine ⟨z, hzm, ?_⟩
    simp only [hval z hzm] at hzw
    cases b
    · simpa using hzw
    · have e : mirror (∑ i, z i • a i) = w := by simpa using hzw
      have h1 := mirror_apply_zero (∑ i, z i • a i)
      rw [e] at h1
      have h2 := (hsign z hzm).1
      have h3 : (∑ i, z i • a i) 0 = 0 := by
        have : 0 ≤ w 0 := hw
        linarith
      rw [← e, mirror_of_zero h3]
  · intro h
    obtain ⟨t, ht, hvt, q, hq, hsub⟩ : ∃ t ∈ T.complex.faces, v ∈ t ∧
        ∃ q ∈ S, (∃ i ∈ q, q.erase i ⊆ B ∧ insert v (q.erase i) ∈ Bd ∧
          insert v (q.erase i) = t) ∧ ∀ l ∉ t.erase v, z l = 0 := by
      -- the points over the boundary ridges are closed and dense in the wall
      choose R hR hR0 hRu using fun q : S =>
        Fan.exists_coordinates (hcard q q.2) (hind q q.2)
      let C : Set (EuclideanSpace ℝ (Fin (m + 1))) := ⋃ p : {p : S × Fin T.numVertices //
          p.2 ∈ p.1.1 ∧ p.1.1.erase p.2 ⊆ B ∧ insert v (p.1.1.erase p.2) ∈ Bd},
        {w | (∀ l, 0 ≤ R p.1.1 w l) ∧ R p.1.1 w p.1.2 = 0}
      have hCc : IsClosed C := isClosed_iUnion_of_finite fun p => by
        simp only [ofPred_and, ofPred_forall]
        exact (isClosed_iInter fun l => isClosed_le continuous_const
          ((continuous_apply l).comp (R p.1.1).continuous)).inter (isClosed_eq
            ((continuous_apply p.1.2).comp (R p.1.1).continuous) continuous_const)
      let π₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun w =>
        w - w 0 • EuclideanSpace.single 0 1
      have hπc : Continuous π₀ := by fun_prop
      suffices hw : ∑ i, z i • a i ∈ C by
        obtain ⟨⟨⟨q, i⟩, hi, hrB, hrBd⟩, hpos, h0⟩ := mem_iUnion.1 hw
        obtain ⟨t₀, ht₀, -, hvt₀, hq'⟩ := mem_topLink.1 q.2
        refine ⟨_, (T.complex.isRelLowerSet_faces ht₀).2 (Finset.insert_subset hvt₀ fun l hl =>
          Finset.mem_of_mem_erase (hq' ▸ Finset.mem_of_mem_erase hl)) (Finset.insert_nonempty _ _),
          Finset.mem_insert_self _ _, q.1, q.2, ⟨i, hi, hrB, hrBd, rfl⟩, fun l hl => ?_⟩
        have hcone : R q (∑ i, z i • a i) ∈ linkCone T.complex v := by
          rw [linkCone_eq hT]
          exact ⟨hpos, q.1, q.2, hR0 q _⟩
        rw [← hinj₀ hcone hz (hR q _)]
        by_cases hlq : l ∈ q.1
        · obtain rfl : l = i := by_contra fun hli => hl (Finset.mem_erase.2
            ⟨fun e => by rw [e, ← hq'] at hlq; exact Finset.notMem_erase v _ hlq,
              Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hli, hlq⟩)⟩)
          exact h0
        · exact hR0 q _ l hlq
      by_contra hwC
      let P : Finset (Finset (Fin T.numVertices)) :=
        (S.biUnion Finset.powerset).filter fun u => u.card + 1 < m + 1
      obtain ⟨y, hy, hyP⟩ := LinearMap.nonempty_open_not_subset_biUnion P
        (fun u => Submodule.span ℝ (a '' (u : Set (Fin T.numVertices))) ⊔
          Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))})
        (fun u hu hbot => by
          have h1 := Submodule.finrank_add_le_finrank_add_finrank
            (Submodule.span ℝ (a '' (u : Set (Fin T.numVertices))))
            (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))})
          rw [hbot, finrank_top, finrank_euclideanSpace_fin] at h1
          have h2 : finrank ℝ (Submodule.span ℝ (a '' (u : Set (Fin T.numVertices)))) ≤ u.card := by
            rw [← Finset.coe_image]
            exact (finrank_span_finset_le_card _).trans Finset.card_image_le
          have h3 : finrank ℝ (Submodule.span ℝ
              ({EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ 1 :=
            (finrank_span_le_card _).trans (by simp)
          have := (Finset.mem_filter.1 hu).2
          omega)
        (hCc.isOpen_compl.preimage hπc) ⟨∑ i, z i • a i, by
          show π₀ _ ∉ C
          simpa [π₀, h] using hwC⟩
      have hy0 : π₀ y 0 = 0 := by simp [π₀]
      obtain ⟨z', ⟨h0, σ, hσ, hz'⟩, hzy⟩ := hsurj (mem_univ (π₀ y))
      obtain ⟨q, hq, b, rfl⟩ := hS' hσ
      obtain ⟨u, hu, rfl, huv⟩ := hred hz'
      have hzy' : ∑ i, u i • a i = π₀ y := by
        simp only [sum_onSide, ha' q hq b u hu] at hzy
        cases b
        · simpa using hzy
        · have e : mirror (mirror (∑ i, u i • a i)) = mirror (π₀ y) := congrArg mirror (by
            simpa using hzy)
          rwa [mirror_mirror, mirror_of_zero hy0] at e
      have hu0 : ∀ l ∈ q, l ∉ B → u l = 0 := by
        have h' := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0) hzy'
        simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, hy0] at h'
        intro l hl hlB
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ?_).1 h' l (Finset.mem_univ l)
        · exact (mul_eq_zero.1 hterm).resolve_right fun h => hlB (hBmem.2 h)
        · by_cases hk : k ∈ q
          · exact mul_nonneg (huv k ▸ h0 _) (hai q hq k hk).1
          · rw [hu k hk, zero_mul]
      set r := q.filter (· ∈ B)
      have hcard_r : m ≤ r.card := by
        by_contra! hlt
        refine hyP r (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨q, hq,
          Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, by omega⟩) ?_
        rw [show y = π₀ y + y 0 • EuclideanSpace.single 0 1 from (sub_add_cancel _ _).symm]
        refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _))
        rw [← hzy']
        refine Submodule.sum_mem _ fun l _ => ?_
        by_cases hl : l ∈ r
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem a hl))
        · have : u l = 0 := by
            by_cases hlq : l ∈ q
            · exact hu0 l hlq fun h => hl (Finset.mem_filter.2 ⟨hlq, h⟩)
            · exact hu l hlq
          rw [this, zero_smul]
          exact zero_mem _
      obtain ⟨i, hi, hiB⟩ := Finset.not_subset.1 (hout q hq)
      have hri : r = q.erase i := Finset.eq_of_subset_of_card_le
        (fun l hl => Finset.mem_erase.2 ⟨fun e => hiB (e ▸ (Finset.mem_filter.1 hl).2),
          (Finset.mem_filter.1 hl).1⟩)
        (by rw [Finset.card_erase_of_mem hi, hcard q hq, finrank_euclideanSpace_fin]; omega)
      have hrB : q.erase i ⊆ B := hri ▸ fun l hl => (Finset.mem_filter.1 hl).2
      have hrBd : insert v (q.erase i) ∈ Bd := by_contra fun hn =>
        no_mate_along q hq i hi hrB hn
      refine hy (mem_iUnion.2 ⟨⟨(⟨q, hq⟩, i), hi, hrB, hrBd⟩, ?_⟩)
      show (∀ l, 0 ≤ R _ (π₀ y) l) ∧ R _ (π₀ y) i = 0
      rw [← hzy', hRu ⟨q, hq⟩ u hu]
      exact ⟨fun l => huv l ▸ h0 _, hu0 i hi hiB⟩
    obtain ⟨⟨i, -, -, htBd, rfl⟩, hzt⟩ := hsub
    refine hBd.mem_of_subset ht htBd (Finset.insert_subset hvt fun l hl => ?_)
      (Finset.insert_nonempty _ _)
    exact Finset.mem_of_mem_erase (not_not.1 fun hn => (Finset.mem_filter.1 hl).2 (hzt l hn))

/-- The fan at a vertex of a boundary on a full set of vertices. -/
theorem exists_halfSpaceFan (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hB : IsBoundaryVertexSet (m := m) T B) (hv : v ∈ B) :
    ∃ a : Fin T.numVertices → EuclideanSpace ℝ (Fin (m + 1)),
      InjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) ∧
      SurjOn (fun z => ∑ i, z i • a i) (linkCone T.complex v) {w | 0 ≤ w 0} ∧
      ∀ z ∈ linkCone T.complex v, 0 ≤ (∑ i, z i • a i) 0 ∧
        ((∑ i, z i • a i) 0 = 0 ↔ ∀ i, z i ≠ 0 → i ∈ B) := by
  obtain ⟨a, hinj, hsurj, h⟩ := exists_boundarySetFan hT hB.isBoundarySet
    (show {v} ∈ {s : Finset (Fin T.numVertices) | s ⊆ B} from Finset.singleton_subset_iff.2 hv)
  refine ⟨a, hinj, hsurj, fun z hz => ⟨(h z hz).1, (h z hz).2.trans ?_⟩⟩
  show insert v _ ⊆ B ↔ _
  rw [Finset.insert_subset_iff, and_iff_right hv]
  simp [Finset.subset_iff]

end DefectTQFT
