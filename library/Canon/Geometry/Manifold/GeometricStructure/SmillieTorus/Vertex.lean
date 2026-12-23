import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Plane
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.FibresEasy
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Region
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Tube
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Charts
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Cones
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.EdgeHalfDisc
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Corner
import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.AngleSum

namespace SmillieAffine

open Set Filter Topology

variable {v : Fin 4 → ℂ}

/-- A similarity `u ↦ c' + α (u - c)` sends `u` into the sector at `c'` with direction `d` exactly
when `u` lies in the sector at `c` with direction `d / α`. -/
theorem sim_mem_sector {c c' d α : ℂ} (hα : α ≠ 0) (θ : ℝ) (u : ℂ) :
    c' + α * (u - c) ∈ sector c' d θ ↔ u ∈ sector c (d / α) θ := by
  have e : (c' + α * (u - c) - c') / d = (u - c) / (d / α) := by
    rw [div_div_eq_mul_div]
    ring
  have e1 : c' + α * (u - c) = c' ↔ u = c := by
    constructor
    · intro h
      have h' : α * (u - c) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hα
      · exact sub_eq_zero.1 h''
    · rintro rfl
      simp
  simp only [sector, mem_setOf_eq, e, e1]

/-- A similarity `u ↦ c' + α (u - c)` sends `u` into the ray from `c'` in the direction `d`
exactly when `u` lies in the ray from `c` in the direction `d / α`. -/
theorem sim_mem_ray {c c' d α : ℂ} (hα : α ≠ 0) (u : ℂ) :
    c' + α * (u - c) ∈ ray c' d ↔ u ∈ ray c (d / α) := by
  simp only [ray, mem_setOf_eq]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  constructor
  · intro h
    have h' : u - c = (t : ℂ) * (d / α) := by
      rw [mul_div_assoc', eq_div_iff hα]
      linear_combination h
    linear_combination h'
  · intro h
    rw [h]
    field_simp
    ring

/-- A point of the ray from `c` in the direction `d`, nearer to `c` than `‖d‖`, lies on the
segment from `c` to `c + d`. -/
theorem mem_segment_of_ray {c d u : ℂ} (hu : u ∈ ray c d) (hd : dist u c < ‖d‖) :
    u ∈ segment ℝ c (c + d) := by
  obtain ⟨t, ht, rfl⟩ := hu
  have ht1 : t ≤ 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht] at hd
    by_contra h
    have : ‖d‖ ≤ t * ‖d‖ := le_mul_of_one_le_left (norm_nonneg _) (lt_of_not_ge h).le
    linarith
  refine ⟨1 - t, t, by linarith, ht, by ring, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Two sets that agree on `B` agree at each point of `B`. -/
theorem mem_iff_of_inter_eq {R S B : Set ℂ} (e : R ∩ B = S ∩ B) {u : ℂ} (hu : u ∈ B) :
    u ∈ R ↔ u ∈ S := by
  constructor
  · intro h
    have h' : u ∈ S ∩ B := by rw [← e]; exact ⟨h, hu⟩
    exact h'.1
  · intro h
    have h' : u ∈ R ∩ B := by rw [e]; exact ⟨h, hu⟩
    exact h'.1

/-- Reading the vertex list backwards changes the sign of the signed area. -/
theorem signedArea_rev : signedArea (rev v) = -signedArea v := by
  rw [signedArea_four, signedArea_four (v := v)]
  show cross (v 0) (v 3) + cross (v 3) (v 2) + cross (v 2) (v 1) + cross (v 1) (v 0) = _
  simp only [cross]
  ring

/-- A simple quadrilateral has a non-zero signed area: the two triangles across the separating
diagonal have one strict orientation. -/
theorem signedArea_ne_zero (hv : IsSimpleQuadrilateral v) : signedArea v ≠ 0 := by
  have key : ∀ x y : ℝ, 0 < x * y → x + y ≠ 0 := by
    intro x y h e
    have hy : y = -x := by linarith
    rw [hy] at h
    nlinarith [sq_nonneg x]
  rcases dichotomy hv with h | h
  · rw [signedArea_eq_zero_two, ← orient_cycle (v 0) (v 2) (v 3)]
    exact key _ _ (diagSep_zero_iff.1 h)
  · rw [signedArea_eq_one_three, ← orient_cycle (v 1) (v 3) (v 0)]
    exact key _ _ (diagSep_one_iff.1 h)

/-- The vertex list of a simple quadrilateral read backwards is simple. -/
theorem isSimpleQuadrilateral_rev (hv : IsSimpleQuadrilateral v) :
    IsSimpleQuadrilateral (rev v) := by
  refine ⟨fun i j h => neg_injective (hv.1 h), fun i => ?_, fun i => ?_⟩
  · have e := hv.2.1 (-(i + 2))
    have e1 : ∀ i : Fin 4, -(i + 2) + 1 = -(i + 1) := by decide
    have e2 : ∀ i : Fin 4, -(i + 2) + 2 = -i := by decide
    rw [e1 i, e2 i] at e
    show segment ℝ (v (-i)) (v (-(i + 1))) ∩ segment ℝ (v (-(i + 1))) (v (-(i + 2))) =
      {v (-(i + 1))}
    rw [inter_comm, segment_symm ℝ (v (-(i + 1))) (v (-(i + 2))),
      segment_symm ℝ (v (-i)) (v (-(i + 1)))]
    exact e
  · have e := hv.2.2 (-(i + 3))
    have e1 : ∀ i : Fin 4, -(i + 3) + 1 = -(i + 2) := by decide
    have e2 : ∀ i : Fin 4, -(i + 3) + 2 = -(i + 1) := by decide
    have e3 : ∀ i : Fin 4, -(i + 3) + 3 = -i := by decide
    rw [e1 i, e2 i, e3 i] at e
    show Disjoint (segment ℝ (v (-i)) (v (-(i + 1)))) (segment ℝ (v (-(i + 2))) (v (-(i + 3))))
    rw [segment_symm ℝ (v (-i)), segment_symm ℝ (v (-(i + 2)))]
    exact e.symm

/-- (G5) for the reversed list gives (G5) for the list: reversal swaps `σ₁` and `σ₂`, and the
two commute. -/
theorem vertexDisc_of_rev (h10 : v 1 ≠ v 0) (h30 : v 3 ≠ v 0) (h : VertexDisc (rev v)) :
    VertexDisc v := by
  obtain ⟨r, hr, hD⟩ := h
  rw [region_rev] at hD
  have hD' : ∀ u ∈ Metric.ball (v 0) r,
      (u ∈ quadrilateralRegion v ∨ σ₁ v u ∈ quadrilateralRegion v ∨
        σ₂ v u ∈ quadrilateralRegion v ∨ σ₂ v (σ₁ v u) ∈ quadrilateralRegion v) ∧
      (u ∈ quadrilateralRegion v → σ₁ v u ∈ quadrilateralRegion v →
        u ∈ segment ℝ (v 0) (v 1)) ∧
      (u ∈ quadrilateralRegion v → σ₂ v u ∈ quadrilateralRegion v →
        u ∈ segment ℝ (v 0) (v 3)) ∧
      (u ∈ quadrilateralRegion v → σ₂ v (σ₁ v u) ∈ quadrilateralRegion v → u = v 0) ∧
      (σ₁ v u ∈ quadrilateralRegion v → σ₂ v u ∈ quadrilateralRegion v → u = v 0) ∧
      (σ₁ v u ∈ quadrilateralRegion v → σ₂ v (σ₁ v u) ∈ quadrilateralRegion v →
        σ₁ v u ∈ segment ℝ (v 0) (v 3)) ∧
      (σ₂ v u ∈ quadrilateralRegion v → σ₁ v (σ₂ v u) ∈ quadrilateralRegion v →
        σ₂ v u ∈ segment ℝ (v 0) (v 1)) := hD
  refine ⟨r, hr, fun u hu => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hD' u hu
  have e := σ₁_σ₂_comm h10 h30 u
  rw [← e] at c1 c4
  refine ⟨?_, c3, c2, c4, fun a b => c5 b a, c7, c6⟩
  rcases c1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- (G5) on a simple counterclockwise quadrilateral: the four corners pulled back to `v 0` are
four cones that tile the plane. -/
theorem vertexDisc_ccw (hv : IsSimpleQuadrilateral v) (hA : 0 < signedArea v) :
    VertexDisc v := by
  have hne : ∀ i j : Fin 4, i ≠ j → v i - v j ≠ 0 := fun i j h => sub_ne_zero.2 (vertex_ne hv h)
  have n10 := hne 1 0 (by decide)
  have n30 := hne 3 0 (by decide)
  have n21 := hne 2 1 (by decide)
  have n23 := hne 2 3 (by decide)
  have n03 := hne 0 3 (by decide)
  have n01 := hne 0 1 (by decide)
  have n32 := hne 3 2 (by decide)
  have n12 := hne 1 2 (by decide)
  have h10 : v 1 ≠ v 0 := vertex_ne hv (by decide)
  have h30 : v 3 ≠ v 0 := vertex_ne hv (by decide)
  set A₁ : ℂ := (v 2 - v 3) / (v 1 - v 0) with hA₁
  set A₂ : ℂ := (v 2 - v 1) / (v 3 - v 0) with hA₂
  have a₁ : A₁ ≠ 0 := div_ne_zero n23 n10
  have a₂ : A₂ ≠ 0 := div_ne_zero n21 n30
  have hC := cornerSector hv hA
  obtain ⟨r0, hr0, e0⟩ : ∃ r > 0, quadrilateralRegion v ∩ Metric.ball (v 0) r =
      sector (v 0) (v 1 - v 0) (angleAt v 0) ∩ Metric.ball (v 0) r := hC 0
  obtain ⟨r1, hr1, e1⟩ : ∃ r > 0, quadrilateralRegion v ∩ Metric.ball (v 1) r =
      sector (v 1) (v 2 - v 1) (angleAt v 1) ∩ Metric.ball (v 1) r := hC 1
  obtain ⟨r2, hr2, e2⟩ : ∃ r > 0, quadrilateralRegion v ∩ Metric.ball (v 2) r =
      sector (v 2) (v 3 - v 2) (angleAt v 2) ∩ Metric.ball (v 2) r := hC 2
  obtain ⟨r3, hr3, e3⟩ : ∃ r > 0, quadrilateralRegion v ∩ Metric.ball (v 3) r =
      sector (v 3) (v 0 - v 3) (angleAt v 3) ∩ Metric.ball (v 3) r := hC 3
  have d1 : (v 2 - v 1) / A₂ = v 3 - v 0 := by rw [hA₂]; field_simp
  have d2 : (v 3 - v 2) / (A₁ * A₂) = (v 0 - v 1) / A₂ := by
    rw [hA₁, hA₂]; field_simp; ring
  let a : Fin 4 → ℂ := ![v 1 - v 0, v 3 - v 0, (v 0 - v 1) / A₂, (v 0 - v 3) / A₁]
  have ha : ∀ j, a j ≠ 0 := by
    intro j
    fin_cases j
    · exact n10
    · exact n30
    · exact div_ne_zero n01 a₂
    · exact div_ne_zero n03 a₁
  have hθ : ∀ j, 0 < angleAt v j := fun j => (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have harg : ∀ j, toIocMod Real.two_pi_pos 0 (Complex.arg (a (j + 1) / a j)) = angleAt v j := by
    intro j
    fin_cases j
    · show toIocMod Real.two_pi_pos 0 (Complex.arg ((v 3 - v 0) / (v 1 - v 0))) = angleAt v 0
      rw [angleAt_zero]
    · show toIocMod Real.two_pi_pos 0 (Complex.arg ((v 0 - v 1) / A₂ / (v 3 - v 0))) =
        angleAt v 1
      rw [angleAt_one]
      congr 2
      rw [hA₂]; field_simp
    · show toIocMod Real.two_pi_pos 0 (Complex.arg ((v 0 - v 3) / A₁ / ((v 0 - v 1) / A₂))) =
        angleAt v 2
      rw [angleAt_two]
      congr 2
      rw [hA₁, hA₂]; field_simp; ring
    · show toIocMod Real.two_pi_pos 0 (Complex.arg ((v 1 - v 0) / ((v 0 - v 3) / A₁))) =
        angleAt v 3
      rw [angleAt_three]
      congr 2
      rw [hA₁]; field_simp
  obtain ⟨cov, adj, opp⟩ := conesTile (v 0) a (angleAt v) ha hθ (angleSum hv hA) harg
  have A0 : sector (v 0) (v 1 - v 0) (angleAt v 0) ∩ sector (v 0) (v 3 - v 0) (angleAt v 1) =
      ray (v 0) (v 3 - v 0) := adj 0
  have A1 : sector (v 0) (v 3 - v 0) (angleAt v 1) ∩
      sector (v 0) ((v 0 - v 1) / A₂) (angleAt v 2) = ray (v 0) ((v 0 - v 1) / A₂) := adj 1
  have A2 : sector (v 0) ((v 0 - v 1) / A₂) (angleAt v 2) ∩
      sector (v 0) ((v 0 - v 3) / A₁) (angleAt v 3) = ray (v 0) ((v 0 - v 3) / A₁) := adj 2
  have A3 : sector (v 0) ((v 0 - v 3) / A₁) (angleAt v 3) ∩
      sector (v 0) (v 1 - v 0) (angleAt v 0) = ray (v 0) (v 1 - v 0) := adj 3
  have O0 : sector (v 0) (v 1 - v 0) (angleAt v 0) ∩
      sector (v 0) ((v 0 - v 1) / A₂) (angleAt v 2) = {v 0} := opp 0
  have O1 : sector (v 0) (v 3 - v 0) (angleAt v 1) ∩
      sector (v 0) ((v 0 - v 3) / A₁) (angleAt v 3) = {v 0} := opp 1
  have t2 : Tendsto (σ₂ v) (𝓝 (v 0)) (𝓝 (v 1)) := by
    simpa using (continuous_σ₂ (v := v)).tendsto (v 0)
  have t1 : Tendsto (σ₁ v) (𝓝 (v 0)) (𝓝 (v 3)) := by
    simpa using (continuous_σ₁ (v := v)).tendsto (v 0)
  have t1' : Tendsto (σ₁ v) (𝓝 (v 1)) (𝓝 (v 2)) := by
    simpa [σ₁_v1' hv] using (continuous_σ₁ (v := v)).tendsto (v 1)
  have t12 := t1'.comp t2
  refine Metric.eventually_nhds_iff_ball.1 ?_
  filter_upwards [Metric.ball_mem_nhds _ hr0, t2.eventually (Metric.ball_mem_nhds _ hr1),
    t12.eventually (Metric.ball_mem_nhds _ hr2), t1.eventually (Metric.ball_mem_nhds _ hr3),
    Metric.ball_mem_nhds _ (norm_pos_iff.2 n10), Metric.ball_mem_nhds _ (norm_pos_iff.2 n30),
    t2.eventually (Metric.ball_mem_nhds _ (norm_pos_iff.2 n01)),
    t1.eventually (Metric.ball_mem_nhds _ (norm_pos_iff.2 n03))]
    with u hu0 hu1 hu2 hu3 hd0 hd3 hd1 hd2
  have m0 : u ∈ quadrilateralRegion v ↔ u ∈ sector (v 0) (v 1 - v 0) (angleAt v 0) :=
    mem_iff_of_inter_eq e0 hu0
  have m1 : σ₂ v u ∈ quadrilateralRegion v ↔ u ∈ sector (v 0) (v 3 - v 0) (angleAt v 1) := by
    rw [mem_iff_of_inter_eq e1 hu1, ← d1]
    exact sim_mem_sector a₂ _ u
  have m2 : σ₁ v (σ₂ v u) ∈ quadrilateralRegion v ↔
      u ∈ sector (v 0) ((v 0 - v 1) / A₂) (angleAt v 2) := by
    rw [mem_iff_of_inter_eq e2 (u := σ₁ v (σ₂ v u)) hu2, σ₁_σ₂ h10 h30, ← d2]
    exact sim_mem_sector (mul_ne_zero a₁ a₂) _ u
  have m3 : σ₁ v u ∈ quadrilateralRegion v ↔
      u ∈ sector (v 0) ((v 0 - v 3) / A₁) (angleAt v 3) := by
    rw [mem_iff_of_inter_eq e3 hu3]
    exact sim_mem_sector a₁ _ u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := cov u
    fin_cases j
    · exact Or.inl (m0.2 hj)
    · exact Or.inr (Or.inl (m1.2 hj))
    · exact Or.inr (Or.inr (Or.inr (m2.2 hj)))
    · exact Or.inr (Or.inr (Or.inl (m3.2 hj)))
  · intro h1 h2
    have hr : u ∈ ray (v 0) (v 3 - v 0) := by rw [← A0]; exact ⟨m0.1 h1, m1.1 h2⟩
    have hs := mem_segment_of_ray hr hd3
    rwa [show v 0 + (v 3 - v 0) = v 3 by ring] at hs
  · intro h1 h2
    have hr : u ∈ ray (v 0) (v 1 - v 0) := by rw [← A3]; exact ⟨m3.1 h2, m0.1 h1⟩
    have hs := mem_segment_of_ray hr hd0
    rwa [show v 0 + (v 1 - v 0) = v 1 by ring] at hs
  · intro h1 h2
    have hs : u ∈ ({v 0} : Set ℂ) := by rw [← O0]; exact ⟨m0.1 h1, m2.1 h2⟩
    exact hs
  · intro h1 h2
    have hs : u ∈ ({v 0} : Set ℂ) := by rw [← O1]; exact ⟨m1.1 h1, m3.1 h2⟩
    exact hs
  · intro h1 h2
    have hr : u ∈ ray (v 0) ((v 0 - v 1) / A₂) := by rw [← A1]; exact ⟨m1.1 h1, m2.1 h2⟩
    have hr' : σ₂ v u ∈ ray (v 1) (v 0 - v 1) := (sim_mem_ray a₂ u).2 hr
    have hs := mem_segment_of_ray hr' hd1
    rw [show v 1 + (v 0 - v 1) = v 0 by ring, segment_symm] at hs
    exact hs
  · intro h1 h2
    rw [← σ₁_σ₂_comm h10 h30 u] at h2
    have hr : u ∈ ray (v 0) ((v 0 - v 3) / A₁) := by rw [← A2]; exact ⟨m2.1 h2, m3.1 h1⟩
    have hr' : σ₁ v u ∈ ray (v 3) (v 0 - v 3) := (sim_mem_ray a₁ u).2 hr
    have hs := mem_segment_of_ray hr' hd2
    rw [show v 3 + (v 0 - v 3) = v 0 by ring, segment_symm] at hs
    exact hs

/-- (G5) On a simple quadrilateral the four corners developed to `v 0` fill a disc and meet only
where glued. -/
theorem vertexDisc (hv : IsSimpleQuadrilateral v) : VertexDisc v := by
  rcases lt_or_gt_of_ne (signedArea_ne_zero hv) with h | h
  · have hr : VertexDisc (rev v) := vertexDisc_ccw (isSimpleQuadrilateral_rev hv)
      (by rw [signedArea_rev]; linarith)
    exact vertexDisc_of_rev (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) hr
  · exact vertexDisc_ccw hv h

end SmillieAffine
