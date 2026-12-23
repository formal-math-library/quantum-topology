/-
Every edge of a PLCW decomposition has two sides.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Cover
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Meet

/-!
# The two sides of an edge

In a PLCW decomposition of an oriented surface every open edge has exactly two sides, which run
along it in opposite directions: in a chart a polygon is on the left of its side.

## Main results

* `BordismPresentation.StringNets.Polygons.eq_of_isPLTimeChange`: one side in each direction.
* `BordismPresentation.StringNets.Polygons.exists_ne_edge_eq`: a second side.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

/-- Near a point of the rim only the left side of the rim is in the square. -/
theorem im_nonneg_of_mem {R : ℂ →ᵃ[ℝ] ℂ} {x r : ℝ} (hr : 0 < r) (hx : R x ∉ openUnitSquare)
    (hR : ∀ z : ℂ, ‖z - x‖ < r → 0 < z.im → R z ∈ openUnitSquare) {z : ℂ}
    (hz : R z ∈ unitSquare) : 0 ≤ z.im := by
  by_contra! h
  obtain ⟨c, hc, hcr⟩ : ∃ c > 0, c * ‖x - z‖ < r := by
    refine ⟨r / (‖x - z‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x - z)]
  have h1 : R (x + c * (x - z)) ∈ openUnitSquare := hR _ (by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact hcr) (by simp; nlinarith)
  refine hx ?_
  have h2 : (x : ℂ) = AffineMap.lineMap (x + c * (x - z)) z (c / (1 + c)) := by
    have : (1 + c : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c) ≠ 0)
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [h2, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rw [← interior_unitSquare] at h1 ⊢
  have hc1 : c / (1 + c) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact isPiece_unitSquare.convex.combo_interior_self_mem_interior h1 hz (by linarith)
    (by positivity) (by ring)

namespace Polygons

variable (K : Polygons σ P 𝒜 𝒞)

omit [T2Space S] in
/-- Near some point of a side its polygon, read in a chart, is one affine map, and the polygon is on
the left of the side. -/
theorem exists_side_germ (s : K.Side) :
    ∃ e ∈ σ.charts, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ∃ R T : ℂ →ᵃ[ℝ] ℂ,
      0 < LinearMap.det R.linear ∧ 0 < LinearMap.det T.linear ∧
      (∀ t : ℝ, |t - K.time s τ| < r → R t = rim t) ∧
      ∀ z : ℂ, ‖z - K.time s τ‖ < r → 0 ≤ z.im →
        R z ∈ unitSquare ∧ (0 < z.im → R z ∈ openUnitSquare) ∧ K.map s.1 (R z) ∈ e.source ∧
          e (K.map s.1 (R z)) = T z := by
  obtain ⟨e, he, hme⟩ := σ.exists_chart (K.path s (1 / 2))
  obtain ⟨η, hη, hη1, hηe⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ ∀ t ∈ Ioo (1 / 2 - η) (1 / 2 + η),
      K.path s t ∈ e.source := by
    have := (K.isEdgePath s).continuousOn.continuousAt (x := 1 / 2)
      (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
      (this.eventually (e.open_source.mem_nhds hme))
    refine ⟨min η (1 / 2), lt_min hη (by norm_num), min_le_right _ _, fun t ht => hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left η (1 / 2)]
  obtain ⟨x, hx, r, hr, R, T, hdR, hT, hR, hRT⟩ := exists_rim_germ (K.isCellMap s.1).isPLMap
    (K.positive s.1) he (K.time_mem s (t := 1 / 2 - η) ⟨by linarith, by linarith⟩).1
    ((K.time_lt_time s).2 (by linarith : 1 / 2 - η < 1 / 2 + η))
    (K.time_mem s (t := 1 / 2 + η) ⟨by linarith, by linarith⟩).2 fun t ht => by
      obtain ⟨u, hu, rfl⟩ := K.exists_time_eq s ht
      exact hηe u hu
  obtain ⟨τ, hτ, rfl⟩ := K.exists_time_eq s hx
  exact ⟨e, he, τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, r, hr, R, T, hdR, hT,
    fun t ht => (hR t ht).2, hRT⟩

omit [T2Space S] in
/-- Polygons on two sides that run in the same direction along one edge meet inside, close to every
point of the edge. -/
theorem exists_meet_side {P' : Set S} {𝒜' 𝒞' : Set (Set S)} (K' : Polygons σ P' 𝒜' 𝒞') {s : K.Side}
    {s' : K'.Side} {θ : ℝ → ℝ} (hθ : IsPLTimeChange θ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, K'.path s' t = K.path s (θ t)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ openUnitSquare, ∃ z' ∈ openUnitSquare,
      dist z (rim (K.time s (θ u))) < ε ∧ dist z' (rim (K'.time s' u)) < ε ∧
        K.map s.1 z = K'.map s'.1 z' := by
  -- the times close to `u`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - u| < r →
      dist (rim (K.time s (θ t))) (rim (K.time s (θ u))) < ε / 2 ∧
        dist (rim (K'.time s' t)) (rim (K'.time s' u)) < ε / 2 := by
    have h1 := ((continuous_rim.comp (K.continuous_time s)).comp_continuousOn hθ.continuousOn) u hu
    have h2 := (continuous_rim.comp (K'.continuous_time s')).continuousWithinAt (s := Icc 0 1)
      (x := u)
    obtain ⟨r₁, hr₁, h1⟩ := Metric.continuousWithinAt_iff.1 h1 _ (half_pos hε)
    obtain ⟨r₂, hr₂, h2⟩ := Metric.continuousWithinAt_iff.1 h2 _ (half_pos hε)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht hd =>
      ⟨h1 ht (hd.trans_le (min_le_left _ _)), h2 ht (hd.trans_le (min_le_right _ _))⟩⟩
  obtain ⟨a, b, ha, hab, hb, hIr⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ t ∈ Ioo a b, |t - u| < r := by
    refine ⟨max 0 (u - r), min 1 (u + r), le_max_left _ _, max_lt (lt_min one_pos
      (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith)), min_le_left _ _,
      fun t ht => abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [(le_max_right 0 (u - r)).trans_lt ht.1]
    · linarith [ht.2.trans_le (min_le_right 1 (u + r))]
  -- the time of the side at a time of the rim
  let ι : ℝ → ℝ := fun x => x * K'.sides s'.1 - s'.2
  have hι : ∀ x, K'.time s' (ι x) = x := K'.time_sub s'
  have hιm : ∀ x ∈ Ioo (K'.time s' a) (K'.time s' b), ι x ∈ Ioo a b := fun x hx =>
    ⟨(K'.time_lt_time s').1 (by rw [hι]; exact hx.1),
      (K'.time_lt_time s').1 (by rw [hι]; exact hx.2)⟩
  have hιI : ∀ x ∈ Ioo (K'.time s' a) (K'.time s' b), ι x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨ha.trans (hιm x hx).1.le, (hιm x hx).2.le.trans hb⟩
  obtain ⟨x, hx, hmeet⟩ := exists_meet (K.isCellMap s.1).isPLMap (K.positive s.1)
    (K'.isCellMap s'.1).isPLMap (K'.positive s'.1) (K'.time_mem s' ⟨ha, hab.le.trans hb⟩).1
    ((K'.time_lt_time s').2 hab) (K'.time_mem s' ⟨ha.trans hab.le, hb⟩).2
    (ψ := fun x => K.time s (θ (ι x)))
    (fun x hx y hy hxy => (K.time_lt_time s).2 (hθ.strictMonoOn (hιI x hx) (hιI y hy)
      ((K'.time_lt_time s').1 (by rwa [hι, hι]))))
    ((K.continuous_time s).comp_continuousOn (hθ.continuousOn.comp (by fun_prop) hιI))
    (fun x hx => K.time_mem s (hθ.mapsTo (hιI x hx)))
    fun x hx => by
      have := h _ (hιI x hx)
      rwa [path, hι] at this
  obtain ⟨z, hz, z', hz', h1, h2, e⟩ := hmeet (ε / 2) (half_pos hε)
  obtain ⟨h3, h4⟩ := hball _ (hιI x hx) (hIr _ (hιm x hx))
  rw [hι] at h4
  exact ⟨z, hz, z', hz', (dist_triangle _ _ _).trans_lt (by linarith),
    (dist_triangle _ _ _).trans_lt (by linarith), e⟩

omit [T2Space S] in
/-- **An edge has one side in each direction.** -/
theorem eq_of_isPLTimeChange {s s' : K.Side} {θ : ℝ → ℝ} (hθ : IsPLTimeChange θ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, K.path s' t = K.path s (θ t)) : s = s' := by
  have hu : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  generalize (1 / 2 : ℝ) = u at hu
  have hmeet := fun {ε : ℝ} (hε : 0 < ε) =>
    K.exists_meet_side K hθ h (Ioo_subset_Icc_self hu) hε
  have hcell : s'.1 = s.1 := by
    obtain ⟨z, hz, z', hz', -, -, e⟩ := hmeet one_pos
    exact Subtype.ext (K.isPLCW.cell_eq s'.1.2 s.1.2 (K.map_mem hz') (e ▸ K.map_mem hz))
  obtain ⟨c', j'⟩ := s'
  obtain ⟨c, j⟩ := s
  obtain rfl : c' = c := hcell
  have hrim : rim (K.time ⟨c', j⟩ (θ u)) = rim (K.time ⟨c', j'⟩ u) :=
    eq_of_forall_dist_le fun ε hε => by
      obtain ⟨z, hz, z', hz', h1, h2, e⟩ := hmeet (half_pos hε)
      obtain rfl := (K.isCellMap c').injOn hz hz' e
      linarith [dist_triangle_left (rim (K.time ⟨c', j⟩ (θ u))) (rim (K.time ⟨c', j'⟩ u)) z]
  have hθu := hθ.mapsTo_Ioo hu
  have := rim_injOn ⟨(K.time_mem _ (Ioo_subset_Icc_self hθu)).1, K.time_lt_one _ hθu.2⟩
    ⟨(K.time_mem _ (Ioo_subset_Icc_self hu)).1, K.time_lt_one _ hu.2⟩ hrim
  rw [(K.eq_of_time_eq (Ioo_subset_Ico_self hθu) (Ioo_subset_Ico_self hu) this).1]

/-- **An edge has a second side.** -/
theorem exists_ne_edge_eq (s : K.Side) : ∃ s', s' ≠ s ∧ K.edge s' = K.edge s := by
  by_contra! hs
  obtain ⟨e, he, τ, hτ, r, hr, R, T, hdR, hT, hR, hRT⟩ := K.exists_side_germ s
  have hRx : R (K.time s τ) = rim (K.time s τ) := hR _ (by simpa using hr)
  have hx := hRT (K.time s τ) (by simpa using hr) (by simp)
  obtain ⟨B, hB, hBdet⟩ := exists_affine_inverse hdR
  obtain ⟨B', hB', -⟩ := exists_affine_inverse hBdet
  have hRB : ∀ w, R (B w) = w := fun w => by rw [← hB' (R (B w)), hB, hB']
  obtain ⟨T', hT', -⟩ := exists_affine_inverse hT
  -- all points close to a point of the edge come from the left side
  have hN := K.iUnion_image_mem_nhds (x := K.path s τ)
    (W := fun c => {w | c = s.1 ∧ ‖B w - K.time s τ‖ < r}) fun c z hz h => by
      obtain ⟨j, hj, t, ht, rfl⟩ := K.exists_side_of_map_mem (a := K.edge s) hz
        (h ▸ (K.map_rim_mem s (Ioo_subset_Icc_self hτ)).2 hτ)
      obtain rfl : ⟨c, j⟩ = s := by
        by_contra hne
        exact hs _ hne hj
      obtain rfl := (K.isEdgePath ⟨c, j⟩).injOn ht hτ h
      have hc : Continuous fun w => ‖B w - K.time ⟨c, j⟩ t‖ :=
        ((AffineMap.continuous_of_finiteDimensional B).sub continuous_const).norm
      simp only [true_and]
      refine hc.continuousAt.eventually (Iio_mem_nhds ?_)
      beta_reduce
      rwa [← hRx, hB, sub_self, norm_zero]
  -- but the right side is also there
  have hy : e (K.path s τ) = T (K.time s τ) := by
    rw [path, ← hRx]
    exact hx.2.2.2
  have hys : K.path s τ ∈ e.source := by
    rw [path, ← hRx]
    exact hx.2.2.1
  have hnear : ∀ᶠ w in 𝓝 (T (K.time s τ)), w ∈ e.target ∧ e.symm w ∈
      ⋃ c, K.map c '' ({w | c = s.1 ∧ ‖B w - K.time s τ‖ < r} ∩ unitSquare) :=
    hy ▸ inter_mem (e.open_target.mem_nhds (e.map_source hys))
      (e.continuousAt_symm (e.map_source hys) (by rwa [e.left_inv hys]))
  have hc : Tendsto (fun t : ℝ => T (K.time s τ - t * Complex.I)) (𝓝[>] 0)
      (𝓝 (T (K.time s τ))) := by
    have : Continuous fun t : ℝ => T (K.time s τ - t * Complex.I) :=
      (AffineMap.continuous_of_finiteDimensional T).comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hc.eventually hnear).and self_mem_nhdsWithin).exists
  obtain ⟨c, w, ⟨⟨rfl, hw⟩, hws⟩, hwt⟩ := mem_iUnion.1 h2
  have h4 : 0 ≤ (B w).im := im_nonneg_of_mem hr (by
      rw [hRx]
      exact (rim_mem (K.time_mem s (Ioo_subset_Icc_self hτ))).2)
    (fun z hz h => (hRT z hz h.le).2.1 h) (by rwa [hRB])
  have h5 := (hRT _ hw h4).2.2.2
  rw [hRB, hwt, e.right_inv h1] at h5
  have h6 := congrArg (fun z => (T' z).im) h5
  simp only [hT'] at h6
  simp at h6
  exact absurd h3 (by simp; linarith)

end Polygons

end BordismPresentation.StringNets
