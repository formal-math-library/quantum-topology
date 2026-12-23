import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Region

namespace SmillieAffine

open Set Filter Topology

/-- Orientation is unchanged by a cyclic shift of its three points. -/
theorem orient_cycle (p q r : ℂ) : orient q r p = orient p q r := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring

/-- Orientation changes sign when its first two points are exchanged. -/
theorem orient_swap (p q r : ℂ) : orient q p r = -orient p q r := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring

/-- A similarity `u ↦ β + α (u - γ)` multiplies orientations by `|α|²`. -/
theorem orient_similarity (α β γ p q r : ℂ) :
    orient (β + α * (p - γ)) (β + α * (q - γ)) (β + α * (r - γ)) =
      Complex.normSq α * orient p q r := by
  simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Two triangles with the same three vertices, in any order, have one convex hull. -/
theorem hull3_eq {a b c a' b' c' : ℂ}
    (h : ∀ x : ℂ, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c')) :
    convexHull ℝ {a, b, c} = convexHull ℝ {a', b', c'} := by
  congr 1
  ext x
  simpa only [mem_insert_iff, mem_singleton_iff] using h x

/-- Let `[a, c]` be a diagonal with `b` and `d` strictly on opposite sides. Near an inner point of
the edge `[a, b]`, the triangles `a b c` and `a c d` together are the closed half-plane of the line
`a b` on the side of `c`, and they meet that line in the edge. -/
theorem edge_local {a b c d y : ℂ} (h : 0 < orient a b c * orient a c d)
    (hy : y ∈ openSegment ℝ a b) :
    ∀ᶠ u in 𝓝 y, (u ∈ convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, c, d} ↔
      0 ≤ orient a b c * orient a b u) ∧ (orient a b u = 0 → u ∈ segment ℝ a b) := by
  have hD : orient a b c ≠ 0 := fun e => by rw [e, zero_mul] at h; exact lt_irrefl _ h
  have hE : orient a c d ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
  have hDD : 0 < orient a b c * orient a b c := mul_self_pos.2 hD
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  obtain rfl : s = 1 - t := by linarith
  have e1 : orient ((1 - t) • a + t • b) b c = (1 - t) * orient a b c := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have e2 : orient a ((1 - t) • a + t • b) c = t * orient a b c := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have e3 : orient a c ((1 - t) • a + t • b) = -(t * orient a b c) := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hU : IsOpen {u | 0 < orient a b c * orient u b c ∧ 0 < orient a b c * orient a u c ∧
      orient a c d * orient a c u < 0} :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_orient_fst _ _))).and
      ((isOpen_lt continuous_const (continuous_const.mul (continuous_orient_snd _ _))).and
        (isOpen_lt (continuous_const.mul (continuous_orient_thd _ _)) continuous_const))
  have y1 : 0 < orient a b c * orient ((1 - t) • a + t • b) b c := by
    rw [e1, show orient a b c * ((1 - t) * orient a b c) = (1 - t) * (orient a b c * orient a b c)
      by ring]
    exact mul_pos hs hDD
  have y2 : 0 < orient a b c * orient a ((1 - t) • a + t • b) c := by
    rw [e2, show orient a b c * (t * orient a b c) = t * (orient a b c * orient a b c) by ring]
    exact mul_pos ht hDD
  have y3 : orient a c d * orient a c ((1 - t) • a + t • b) < 0 := by
    rw [e3, show orient a c d * -(t * orient a b c) = -(t * (orient a b c * orient a c d))
      by ring]
    exact neg_neg_of_pos (mul_pos ht h)
  filter_upwards [hU.mem_nhds ⟨y1, y2, y3⟩] with u hu
  obtain ⟨h1, h2, h3⟩ := hu
  rw [convexHull_eq_triSet hD, convexHull_eq_triSet hE]
  refine ⟨⟨?_, fun h0 => Or.inl ⟨h1.le, h2.le, h0⟩⟩, fun h0 => ?_⟩
  · rintro (hu | hu)
    · exact hu.2.2
    · exact absurd hu.2.2 (not_le.2 h3)
  · have hz : orient a b c * orient a b u = 0 := by rw [h0, mul_zero]
    exact mem_edge_pq hD ⟨h1.le, h2.le, hz.ge⟩ hz

variable {v : Fin 4 → ℂ}

/-- Under either separating diagonal, the region is, near each inner point of `[v 0, v 1]`, a
closed half-plane of that edge's line and meets the line in the edge; near each inner point of
`[v 3, v 2]` it is a closed half-plane of that line. The two sign constants have opposite signs. -/
theorem edge_form (hD : Dichotomy v) : ∃ A B : ℝ, A * B < 0 ∧
    (∀ p ∈ openSegment ℝ (v 0) (v 1), ∀ᶠ u in 𝓝 p,
      (u ∈ quadrilateralRegion v ↔ 0 ≤ A * orient (v 0) (v 1) u) ∧
      (orient (v 0) (v 1) u = 0 → u ∈ segment ℝ (v 0) (v 1))) ∧
    (∀ q ∈ openSegment ℝ (v 3) (v 2), ∀ᶠ w in 𝓝 q,
      (w ∈ quadrilateralRegion v ↔ 0 ≤ B * orient (v 3) (v 2) w)) := by
  rcases hD with h | h
  ·
    have hR := regionTriangles h
    have hxz := diagSep_zero_iff.1 h
    have hR' : quadrilateralRegion v =
        convexHull ℝ {v 2, v 3, v 0} ∪ convexHull ℝ {v 2, v 0, v 1} := by
      rw [hR, union_comm]
      congr 1 <;> exact hull3_eq fun _ => by tauto
    refine ⟨orient (v 0) (v 1) (v 2), -orient (v 2) (v 3) (v 0), ?_, ?_, ?_⟩
    · rw [mul_neg]; exact neg_neg_of_pos hxz
    · intro p hp
      have k : 0 < orient (v 0) (v 1) (v 2) * orient (v 0) (v 2) (v 3) := by
        rwa [orient_cycle (v 0) (v 2) (v 3)] at hxz
      rw [hR]
      exact edge_local k hp
    · intro q hq
      have k : 0 < orient (v 2) (v 3) (v 0) * orient (v 2) (v 0) (v 1) := by
        have e : orient (v 2) (v 0) (v 1) = orient (v 0) (v 1) (v 2) := by
          simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
        rw [e, mul_comm]; exact hxz
      rw [hR']
      filter_upwards [edge_local k (openSegment_symm ℝ (v 3) (v 2) ▸ hq)] with w hw
      rw [hw.1, orient_swap (v 2) (v 3) w, neg_mul_neg]
  ·
    have r0 : rot v 0 = v 1 := rfl
    have r1 : rot v 1 = v 2 := rfl
    have r2 : rot v 2 = v 3 := rfl
    have r3 : rot v 3 = v 0 := rfl
    have hyw := diagSep_one_iff.1 h
    have h' : DiagSep (rot v) 0 := by rw [diagSep_zero_iff, r0, r1, r2, r3]; exact hyw
    have hR := regionTriangles h'
    rw [RegionTriangles, region_rot, r0, r1, r2, r3] at hR
    have hRp : quadrilateralRegion v =
        convexHull ℝ {v 1, v 0, v 3} ∪ convexHull ℝ {v 1, v 3, v 2} := by
      rw [hR, union_comm]
      congr 1 <;> exact hull3_eq fun _ => by tauto
    have hRq : quadrilateralRegion v =
        convexHull ℝ {v 3, v 2, v 1} ∪ convexHull ℝ {v 3, v 1, v 0} := by
      rw [hR]
      congr 1 <;> exact hull3_eq fun _ => by tauto
    refine ⟨-orient (v 1) (v 0) (v 3), orient (v 3) (v 2) (v 1), ?_, ?_, ?_⟩
    · have e : -orient (v 1) (v 0) (v 3) * orient (v 3) (v 2) (v 1) =
          -(orient (v 1) (v 2) (v 3) * orient (v 3) (v 0) (v 1)) := by
        simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
      rw [e]; exact neg_neg_of_pos hyw
    · intro p hp
      have k : 0 < orient (v 1) (v 0) (v 3) * orient (v 1) (v 3) (v 2) := by
        have e : orient (v 1) (v 0) (v 3) * orient (v 1) (v 3) (v 2) =
            orient (v 1) (v 2) (v 3) * orient (v 3) (v 0) (v 1) := by
          simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
        rw [e]; exact hyw
      rw [hRp]
      filter_upwards [edge_local k (openSegment_symm ℝ (v 0) (v 1) ▸ hp)] with u hu
      rw [hu.1, orient_swap (v 0) (v 1) u, mul_neg, neg_mul]
      refine ⟨Iff.rfl, fun h0 => ?_⟩
      rw [segment_symm]
      exact hu.2 (by rw [orient_swap (v 0) (v 1) u, h0, neg_zero])
    · intro q hq
      have k : 0 < orient (v 3) (v 2) (v 1) * orient (v 3) (v 1) (v 0) := by
        have e : orient (v 3) (v 2) (v 1) * orient (v 3) (v 1) (v 0) =
            orient (v 1) (v 2) (v 3) * orient (v 3) (v 0) (v 1) := by
          simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
        rw [e]; exact hyw
      rw [hRq]
      filter_upwards [edge_local k hq] with w hw
      exact hw.1

/-- `σ₁` maps the open edge `[v 0, v 1]` into the open edge `[v 3, v 2]`. -/
theorem σ₁_mem_openSegment (h10 : v 1 ≠ v 0) {p : ℂ} (hp : p ∈ openSegment ℝ (v 0) (v 1)) :
    σ₁ v p ∈ openSegment ℝ (v 3) (v 2) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  refine ⟨s, t, hs, ht, hst, ?_⟩
  obtain rfl : s = 1 - t := by linarith
  have e : v 1 - v 0 ≠ 0 := sub_ne_zero.2 h10
  simp only [σ₁, Complex.real_smul]
  field_simp
  push_cast
  ring

/-- `σ₁` is continuous. -/
theorem continuous_σ₁_map : Continuous (σ₁ v) := by
  unfold σ₁
  fun_prop

/-- The orientation against the edge `[v 3, v 2]` of a `σ₁`-image is `|α|²` times the orientation
against `[v 0, v 1]`, `α` the slope of `σ₁`. -/
theorem orient_σ₁ (h10 : v 1 ≠ v 0) (u : ℂ) :
    orient (v 3) (v 2) (σ₁ v u) =
      Complex.normSq ((v 2 - v 3) / (v 1 - v 0)) * orient (v 0) (v 1) u := by
  have h := orient_similarity ((v 2 - v 3) / (v 1 - v 0)) (v 3) (v 0) (v 0) (v 1) u
  have e0 : v 3 + (v 2 - v 3) / (v 1 - v 0) * (v 0 - v 0) = v 3 := by ring
  have e1 : v 3 + (v 2 - v 3) / (v 1 - v 0) * (v 1 - v 0) = v 2 := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 h10)]; ring
  rw [e0, e1] at h
  exact h

/-- (G4) from a separating diagonal and two distinct ends of each glued edge. -/
theorem edgeHalfDisc_of (hD : Dichotomy v) (h10 : v 1 ≠ v 0) (h23 : v 2 ≠ v 3) :
    EdgeHalfDisc v := by
  obtain ⟨A, B, hAB, hP, hQ⟩ := edge_form hD
  intro p hp
  have hk : 0 < Complex.normSq ((v 2 - v 3) / (v 1 - v 0)) :=
    Complex.normSq_pos.2 (div_ne_zero (sub_ne_zero.2 h23) (sub_ne_zero.2 h10))
  have hq := σ₁_mem_openSegment h10 hp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hP p hp).and ((continuous_σ₁_map.tendsto p).eventually (hQ _ hq)))
  refine ⟨r, hr, fun u hu => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball u hu
  rw [orient_σ₁ h10] at h3
  rw [h1, h3]
  set L := orient (v 0) (v 1) u
  set k := Complex.normSq ((v 2 - v 3) / (v 1 - v 0))
  constructor
  · by_contra hn
    obtain ⟨n1, n2⟩ := not_or.1 hn
    rw [not_le] at n1 n2
    nlinarith [mul_pos_of_neg_of_neg n1 n2, mul_nonneg hk.le (mul_self_nonneg L)]
  · intro ha hb
    apply h2
    by_contra hL
    have hLL := mul_self_pos.2 hL
    nlinarith [mul_nonneg ha hb, mul_pos hk hLL]

/-- (G4) On a simple quadrilateral, near an inner point of `[v 0, v 1]` the region and its
`σ₁`-pullback fill a disc and meet on the edge only. -/
theorem edgeHalfDisc (hv : IsSimpleQuadrilateral v) : EdgeHalfDisc v :=
  edgeHalfDisc_of (dichotomy hv) (vertex_ne hv (by decide)) (vertex_ne hv (by decide))

/-- A diagonal separates for the reversed vertex list exactly when it does for the list. -/
theorem dichotomy_rev (h : Dichotomy v) : Dichotomy (rev v) := by
  have s0 : rev v 0 = v 0 := rfl
  have s1 : rev v 1 = v 3 := rfl
  have s2 : rev v 2 = v 2 := rfl
  have s3 : rev v 3 = v 1 := rfl
  rcases h with h | h
  · left
    rw [diagSep_zero_iff, s0, s1, s2, s3]
    have e : orient (v 0) (v 3) (v 2) * orient (v 2) (v 1) (v 0) =
        orient (v 0) (v 1) (v 2) * orient (v 2) (v 3) (v 0) := by
      simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [e]; exact diagSep_zero_iff.1 h
  · right
    rw [diagSep_one_iff, s0, s1, s2, s3]
    have e : orient (v 3) (v 2) (v 1) * orient (v 1) (v 0) (v 3) =
        orient (v 1) (v 2) (v 3) * orient (v 3) (v 0) (v 1) := by
      simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [e]; exact diagSep_one_iff.1 h

/-- `σ₁` of the reversed vertex list is `σ₂` of the list. -/
theorem σ₁_rev : σ₁ (rev v) = σ₂ v := rfl

/-- (G4) for the reversed vertex list, on a simple quadrilateral. -/
theorem edgeHalfDisc_rev (hv : IsSimpleQuadrilateral v) : EdgeHalfDisc (rev v) :=
  edgeHalfDisc_of (dichotomy_rev (dichotomy hv))
    (show v 3 ≠ v 0 from vertex_ne hv (by decide)) (show v 2 ≠ v 1 from vertex_ne hv (by decide))

/-- (G4 at `[v 0, v 3]`) On a simple quadrilateral, near an inner point of `[v 0, v 3]` the region
and its `σ₂`-pullback fill a disc and meet on the edge only. -/
theorem edgeHalfDisc_σ₂ (hv : IsSimpleQuadrilateral v) :
    ∀ p ∈ openSegment ℝ (v 0) (v 3), ∃ r > 0, ∀ u ∈ Metric.ball p r,
      (u ∈ quadrilateralRegion v ∨ σ₂ v u ∈ quadrilateralRegion v) ∧
      (u ∈ quadrilateralRegion v → σ₂ v u ∈ quadrilateralRegion v →
        u ∈ segment ℝ (v 0) (v 3)) := by
  have h := edgeHalfDisc_rev hv
  rw [EdgeHalfDisc, region_rev, σ₁_rev] at h
  exact h

end SmillieAffine
