/-
Plane charts of triangulated surfaces in which the lines are rays.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.StarChart
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts

/-!
# Charts of decorated spheres with straight lines

A triangulated surface with labels has around every point a chart to the plane in which the points
of index two are those of finitely many rays from the origin, without the origin itself.

## Main results

* `DefectTQFT.StratifiedComplex.exists_rayChart`: these charts.
-/

open Set Topology
open scoped Manifold

universe u

namespace DefectTQFT

namespace RTDefect

open StratifiedComplex

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))

/-- Points on two rays of the star chart that are equal have the same angle. -/
theorem exists_int_of_ray_eq {ρ ρ' t t' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : ρ * Complex.exp (2 * Real.pi * Complex.I * t / C.size) =
      ρ' * Complex.exp (2 * Real.pi * Complex.I * t' / C.size)) : ∃ m : ℤ, t = t' + m * C.size := by
  have hn : (C.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
  have hnorm (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t / C.size)‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * t / C.size =
      (2 * Real.pi * t / C.size : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hρρ := congrArg norm h
  rw [norm_mul, norm_mul, hnorm, hnorm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le] at hρρ
  subst hρρ
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h)
  refine ⟨m, ?_⟩
  have : (t : ℂ) = t' + m * C.size := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by
    have := congrArg (· * (C.size : ℂ)) hm
    simp only [add_mul, div_mul_cancel₀ _ hn] at this
    linear_combination this)
  exact_mod_cast this

/-- The star chart is an open embedding of the open star of the vertex. -/
theorem isOpenEmbedding_starMap
    (hS : ∀ x : S.Space, ∃ j : ℂ → S.Space, IsOpenEmbedding j ∧ x ∈ range j) :
    IsOpenEmbedding fun x : {x : S.Space | 0 < x.1 v} => starMap C x := by
  refine .of_continuous_injective_isOpenMap ((continuous_starMap C).comp continuous_subtype_val)
    (fun x y h => Subtype.ext (injOn_starMap C x.2 y.2 h)) fun V hV => ?_
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨j, hj, z, hz⟩ := hS y
  have hW : IsOpen {z | 0 < (j z).1 v ∧ j z ∈ O} := (isOpen_lt continuous_const
    (((continuous_apply v).comp continuous_subtype_val).comp hj.continuous)).inter
      (hO.preimage hj.continuous)
  refine Filter.mem_of_superset ((Complex.isOpen_image_of_continuousOn_of_injOn hW
    ((continuous_starMap C).comp hj.continuous).continuousOn fun z hz w hw h =>
      hj.injective (injOn_starMap C hz.1 hw.1 h)).mem_nhds ⟨z, ⟨hz ▸ y.2, hz ▸ hy⟩, ?_⟩) ?_
  · exact congrArg (starMap C) hz
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨j w, hw.1⟩, hw.2, rfl⟩

/-- Around every point near the vertex there is a chart in which the star chart is radial. -/
theorem exists_disc (hS : ∀ x : S.Space, ∃ j : ℂ → S.Space, IsOpenEmbedding j ∧ x ∈ range j)
    {x : S.Space} (hx : 0 < x.1 v) {N : Set S.Space} (hN : N ∈ 𝓝 x) :
    ∃ ψ : ℂ → S.Space, IsOpenEmbedding ψ ∧ ψ 0 = x ∧ (∀ w, 0 < (ψ w).1 v ∧ ψ w ∈ N) ∧
      ∀ (ζ : Circle) (r : ℝ), 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
        starMap C (ψ (r * ζ)) = starMap C x + ρ * ζ := by
  have hE := isOpenEmbedding_starMap C hS
  have : Nonempty {x : S.Space | 0 < x.1 v} := ⟨⟨x, hx⟩⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hE.isOpenMap.image_mem_nhds
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN) :
      Subtype.val ⁻¹' N ∈ 𝓝 (⟨x, hx⟩ : {x : S.Space | 0 < x.1 v})))
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans
    (Homeomorph.addLeft (starMap C x))
  let u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  let φ := u ≫ₕ A.toOpenPartialHomeomorph ≫ₕ (hE.toOpenPartialHomeomorph _).symm
  have hA : ∀ w, A (u w) = starMap C x + r * u w := fun w => rfl
  have hφ : ∀ w, (φ w).1 ∈ N ∧ starMap C (φ w) = A (u w) := fun w => by
    obtain ⟨q, hq, hqw⟩ := hb (a := A (u w)) (by
      have h : ‖u w‖ < 1 := mem_ball_zero_iff.1 (u.map_source trivial)
      rw [mem_ball_iff_norm, hA, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr h)
    have h : φ w = q := (congrArg (hE.toOpenPartialHomeomorph _).symm hqw.symm).trans
      ((hE.toOpenPartialHomeomorph _).left_inv trivial)
    exact h ▸ ⟨hq, hqw⟩
  have hs : φ.source = univ := by
    refine eq_univ_of_forall fun w => ⟨trivial, trivial, ?_⟩
    exact ⟨φ w, trivial, (hφ w).2⟩
  refine ⟨fun w => (φ w).1, (isOpen_lt continuous_const ((continuous_apply v).comp
    continuous_subtype_val)).isOpenEmbedding_subtypeVal.comp (φ.isOpenEmbedding hs), ?_,
    fun w => ⟨(φ w).2, (hφ w).1⟩, fun ζ ρ hρ =>
      ⟨r * (√(1 + ‖(ρ * ζ : ℂ)‖ ^ 2))⁻¹ * ρ, by positivity, (hφ _).2.trans ?_⟩⟩
  · refine injOn_starMap C (φ 0).2 hx ((hφ 0).2.trans ?_)
    rw [hA, OpenPartialHomeomorph.univUnitBall_apply_zero, mul_zero, add_zero]
  · rw [hA, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
    push_cast
    ring

/-- The roots of unity as points of the circle. -/
theorem starRoot_eq_exp (i : ℕ) : starRoot C i = Circle.exp (2 * Real.pi * i / C.size) := by
  rw [Circle.coe_exp, starRoot]
  congr 1
  push_cast
  ring

/-- The points near the vertex are the vertex itself, those of the edges and those of the triangles,
which go to the origin, to rays and to sectors. -/
theorem star_cases {x : S.Space} (hx : 0 < x.1 v) :
    (S.support x.1 = {v} ∧ starMap C x = 0) ∨
      (∃ i < C.size, S.support x.1 = {v, C.vertex i} ∧ 0 < x.1 (C.vertex i) ∧
        starMap C x = x.1 (C.vertex i) * starRoot C i) ∨
      ∃ i < C.size, S.support x.1 = {v, C.vertex i, C.vertex (i + 1)} := by
  rcases exists_support_subset C hx with h | ⟨i, hi, h, hxi⟩
  · refine .inl ⟨h, ?_⟩
    rw [starMap_edge C (i := 0) (h.le.trans (by simp)), eq_zero_of_support_subset x h.le
      (by simpa using (FurtherNotions.RTDefect.ne_vertex C 0).symm), Complex.ofReal_zero, zero_mul]
  have hv := (ne_zero_iff_mem_support x v).1 hx.ne'
  have hc := (ne_zero_iff_mem_support x _).1 hxi.ne'
  by_cases h' : C.vertex (i + 1) ∈ S.support x.1
  · refine .inr (.inr ⟨i, hi, h.antisymm fun w hw => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · have hs : S.support x.1 = {v, C.vertex i} := by
      refine Finset.Subset.antisymm (fun w hw => ?_) fun w hw => ?_
      · have := h hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h | h
        exacts [.inl h, .inr h, (h' (h ▸ hw)).elim]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
    exact .inr (.inl ⟨i, hi, hs, hxi, starMap_edge C hs.le⟩)

end RTDefect

namespace StratifiedComplex

open RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The points inside triangles have the top index. -/
theorem mem_indexSet_three {x : S.Space} (h : 3 ≤ (S.support x.1).card) : x ∈ S.indexSet 3 := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
  have := S.card_le ha
  exact ⟨a, ha, by omega⟩

/-- **Charts with straight lines**: a triangulated surface with labels has around every point a
chart to the plane in which the points of index two but for the origin are those of finitely many
rays from the origin. -/
theorem exists_rayChart (hC : ∀ v ∈ S.vertices, Nonempty (CyclicOrder (S.link v)))
    (hS : ∀ x : S.Space, ∃ j : ℂ → S.Space, IsOpenEmbedding j ∧ x ∈ range j)
    (hi : ∀ s t a b, t ⊆ s → S.label s = some a → S.label t = some b → b.1 ≤ a.1)
    (h2 : ∀ v b, S.label {v} = some b → (b.1 : ℕ) = 2 →
      {w | w ≠ v ∧ ∃ a, S.label {v, w} = some a ∧ (a.1 : ℕ) = 2}.ncard = 2) (x : S.Space) :
    ∃ (F : Set Circle) (ψ : ℂ → S.Space), F.Finite ∧ IsOpenEmbedding ψ ∧ ψ 0 = x ∧
      (∀ ζ ∈ F, ∀ r : ℝ, 0 < r → ψ (r * ζ) ∈ S.indexSet 2) ∧
      (∀ ζ ∉ F, ∀ r : ℝ, 0 < r → ψ (r * ζ) ∈ S.indexSet 3) ∧
      (x ∈ S.indexSet 2 → F.ncard = 2) ∧ (x ∈ S.indexSet 3 → F = ∅) := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  obtain ⟨C⟩ := hC v (mem_vertices_of_mem x.2.2.2.1 hv)
  have hxv : 0 < x.1 v := (x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hv)
  obtain ⟨ψ, hψ, hψ0, hψN, hψr⟩ := exists_disc C hS hxv (eventually_support_subset x)
  -- two points of the circle on one ray are equal
  have key {a b : ℝ} {ζ ζ' : Circle} (ha : 0 < a) (hb : 0 < b) (h : (a * ζ : ℂ) = b * ζ') :
      ζ = ζ' := by
    have h' := congrArg norm h
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at h'
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (h'.symm ▸ h))
  let ρ : ℕ → Circle := fun i => Circle.exp (2 * Real.pi * i / C.size)
  have hρ : ∀ i, starRoot C i = ρ i := starRoot_eq_exp C
  have hne : ∀ {t : ℝ} {ζ : Circle}, 0 < t → (t * ζ : ℂ) ≠ 0 := fun ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (Circle.coe_ne_zero _)
  have htri : ∀ j, ({v, C.vertex j, C.vertex (j + 1)} : Finset ℕ).card = 3 := fun j =>
    Finset.card_eq_three.2 ⟨_, _, _, FurtherNotions.RTDefect.ne_vertex C j,
      FurtherNotions.RTDefect.ne_vertex C _, C.vertex_ne_succ j, rfl⟩
  rcases star_cases C hxv with ⟨hx, hx0⟩ | hx
  · -- a vertex
    simp only [hx0, zero_add] at hψr
    let I : Set ℕ := {i | i < C.size ∧ ∃ a, S.label {v, C.vertex i} = some a ∧ (a.1 : ℕ) = 2}
    have hinj : InjOn ρ (Iio C.size) := fun i hi j hj h => by
      obtain ⟨m, hm⟩ := exists_int_of_ray_eq C (t := i) (t' := j) one_pos one_pos (by
        have h' := congrArg (fun ζ : Circle => ((1 : ℝ) : ℂ) * ζ) h
        simpa only [← hρ, starRoot, Complex.ofReal_natCast] using h')
      have hm' : (i : ℤ) = j + m * C.size := by exact_mod_cast hm
      have h1 : (i : ℤ) < C.size := by exact_mod_cast hi
      have h2 : (j : ℤ) < C.size := by exact_mod_cast hj
      obtain rfl : m = 0 := by
        by_contra hm0
        rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
      simpa using hm'
    refine ⟨ρ '' I, ψ, ((finite_Iio C.size).subset fun i h => h.1).image ρ, hψ, hψ0, ?_,
      fun ζ hζ r hr => ?_, fun h => ?_, fun h => ?_⟩
    · rintro _ ⟨i, ⟨hi, a, ha, ha2⟩, rfl⟩ r hr
      obtain ⟨t, ht, hy⟩ := hψr (ρ i) r hr
      rcases star_cases C (hψN (r * ρ i)).1 with ⟨-, h0⟩ | ⟨j, hj, hs, hyj, h⟩ | ⟨j, hj, hs⟩
      · exact (hne ht (hy.symm.trans h0)).elim
      · rw [hρ] at h
        obtain rfl := hinj hj hi (key hyj ht (h.symm.trans hy))
        exact ⟨a, by rw [labelAt, hs, ha], ha2⟩
      · obtain ⟨t', ht', w, hw, h⟩ := starMap_triangle C hs
        obtain ⟨m, hm⟩ := exists_int_of_ray_eq C (t' := i) ht' ht (by
          rw [← h, hy, ← hρ, starRoot, Complex.ofReal_natCast])
        have h1 : (j : ℤ) < i + m * C.size := by exact_mod_cast hm ▸ hw.1
        have h2 : (i : ℤ) + m * C.size < j + 1 := by exact_mod_cast hm ▸ hw.2
        omega
    · obtain ⟨t, ht, hy⟩ := hψr ζ r hr
      rcases star_cases C (hψN (r * ζ)).1 with ⟨-, h0⟩ | ⟨j, hj, hs, hyj, h⟩ | ⟨j, hj, hs⟩
      · exact (hne ht (hy.symm.trans h0)).elim
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ψ (r * ζ)).2.2.2.1
        rw [hρ] at h
        have h2 : (a.1 : ℕ) ≠ 2 := fun h2 =>
          hζ ⟨j, ⟨hj, a, hs ▸ ha, h2⟩, key hyj ht (h.symm.trans hy)⟩
        have := S.card_le ha
        rw [hs, Finset.card_pair (FurtherNotions.RTDefect.ne_vertex C j)] at this
        exact ⟨a, ha, by omega⟩
      · exact mem_indexSet_three (hs ▸ (htri j).ge)
    · obtain ⟨b, hb, hb2⟩ := h
      rw [labelAt, hx] at hb
      rw [(hinj.mono fun i h => h.1).ncard_image, ← h2 v b hb hb2,
        ← (C.injOn.mono fun i h => h.1 : InjOn C.vertex I).ncard_image]
      congr 1
      ext w
      constructor
      · rintro ⟨i, ⟨hi, h⟩, rfl⟩
        exact ⟨(FurtherNotions.RTDefect.ne_vertex C i).symm, h⟩
      · rintro ⟨hwv, a, ha, ha2⟩
        have hw : {w} ∈ (S.link v).faces := mem_faces_link.2 ⟨by simpa using hwv.symm, by simp,
          mem_faces.2 (Option.isSome_iff_exists.2 ⟨a, ha⟩)⟩
        obtain ⟨i, hi, h⟩ := (C.isSome_label _).1 hw
        have hiw : C.vertex i = w := Finset.mem_singleton.1 (by rcases h with h | h <;> simp [h])
        exact ⟨i, ⟨hi, a, hiw ▸ ha, ha2⟩, hiw⟩
    · obtain ⟨b, hb, hb3⟩ := h
      rw [labelAt, hx] at hb
      refine image_eq_empty.2 (eq_empty_of_forall_notMem fun i ⟨_, a, ha, ha2⟩ => ?_)
      have := Fin.le_def.1 (hi _ _ a b (by simp) ha hb)
      omega
  -- inside an edge or a triangle
  by_cases h3 : x ∈ S.indexSet 3
  · obtain ⟨b, hb, hb3⟩ := h3
    refine ⟨∅, ψ, finite_empty, hψ, hψ0, fun _ h => h.elim, fun ζ _ r _ => ?_,
      fun ⟨a, ha, ha2⟩ => ?_, fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ψ (r * ζ)).2.2.2.1
      have := Fin.le_def.1 (hi _ _ a b (hψN _).2 ha hb)
      exact ⟨a, ha, by omega⟩
    · obtain rfl := Option.some_inj.1 (ha.symm.trans hb)
      omega
  obtain ⟨i, -, hs, hxi, hz⟩ | ⟨i, -, hs⟩ := hx
  swap
  · exact (h3 (mem_indexSet_three (hs ▸ (htri i).ge))).elim
  have hcard := Finset.card_pair (FurtherNotions.RTDefect.ne_vertex C i)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
  have hb2 : (b.1 : ℕ) = 2 := by
    have h1 := S.card_le hb
    have h2 : (b.1 : ℕ) ≠ 3 := fun h => h3 ⟨b, hb, h⟩
    rw [hs, hcard] at h1
    omega
  have hsub : ∀ w, {v, C.vertex i} ⊆ S.support (ψ w).1 := fun w => hs ▸ (hψN w).2
  have hv1 : ∀ w, S.support (ψ w).1 ≠ {v} := fun w h => by
    have := Finset.card_le_card (hsub w)
    rw [h, hcard, Finset.card_singleton] at this
    omega
  refine ⟨{ρ i, -ρ i}, ψ, toFinite _, hψ, hψ0, fun ζ hζ r hr => ?_, fun ζ hζ r hr => ?_,
    fun _ => ncard_pair (Circle.neg_ne_self _).symm, fun h => (h3 h).elim⟩
  · obtain ⟨t, ht, hy⟩ := hψr ζ r hr
    obtain ⟨c, hc⟩ : ∃ c : ℝ, starMap C (ψ (r * ζ)) = c * starRoot C i := by
      rcases hζ with rfl | rfl
      · exact ⟨x.1 (C.vertex i) + t, by rw [hy, hz, ← hρ]; push_cast; ring⟩
      · exact ⟨x.1 (C.vertex i) - t, by rw [hy, hz, Circle.coe_neg, ← hρ]; push_cast; ring⟩
    rcases star_cases C (hψN (r * ζ)).1 with ⟨h, -⟩ | ⟨j, -, h, -⟩ | ⟨j, -, h⟩
    · exact (hv1 _ h).elim
    · have hxy : {v, C.vertex i} = S.support (ψ (r * ζ)).1 := Finset.eq_of_subset_of_card_le
        (hsub _) (by rw [h, hcard, Finset.card_pair (FurtherNotions.RTDefect.ne_vertex C j)])
      exact ⟨b, by rw [labelAt, ← hxy, ← hs, hb], hb2⟩
    · have hmem : C.vertex i ∈ S.support (ψ (r * ζ)).1 := hsub _ (by simp)
      have hj := (ne_zero_iff_mem_support (ψ (r * ζ)) (C.vertex j)).2 (h ▸ by simp)
      have hj' := (ne_zero_iff_mem_support (ψ (r * ζ)) (C.vertex (j + 1))).2 (h ▸ by simp)
      rw [starMap_eq C h.le] at hc
      rw [h] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1
      · exact (FurtherNotions.RTDefect.ne_vertex C i h1.symm).elim
      · have h2 : starRoot C i = starRoot C j := by
          rw [← starRoot_mod, C.vertex_eq_iff.1 h1, starRoot_mod]
        exact (hj' (eq_of_starRoot C (a' := c) (b' := 0)
          (by rw [hc, h2, Complex.ofReal_zero, zero_mul, add_zero])).2).elim
      · have h2 : starRoot C i = starRoot C (j + 1) := by
          rw [← starRoot_mod, C.vertex_eq_iff.1 h1, starRoot_mod]
        exact (hj (eq_of_starRoot C (a' := 0) (b' := c)
          (by rw [hc, h2, Complex.ofReal_zero, zero_mul, zero_add])).1).elim
  · obtain ⟨t, ht, hy⟩ := hψr ζ r hr
    rcases star_cases C (hψN (r * ζ)).1 with ⟨h, -⟩ | ⟨j, -, h, -, h'⟩ | ⟨j, -, h⟩
    · exact (hv1 _ h).elim
    · have hmem : C.vertex i ∈ S.support (ψ (r * ζ)).1 := hsub _ (by simp)
      rw [h] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have h1 := hmem.resolve_left (FurtherNotions.RTDefect.ne_vertex C i).symm
      rw [hy, hz, show starRoot C j = starRoot C i by
        rw [← starRoot_mod, ← C.vertex_eq_iff.1 h1, starRoot_mod], hρ] at h'
      have h2 : (t * ζ : ℂ) =
          (((ψ (r * ζ)).1 (C.vertex j) - x.1 (C.vertex i) : ℝ) : ℂ) * ρ i := by
        push_cast
        linear_combination h'
      rcases lt_trichotomy ((ψ (r * ζ)).1 (C.vertex j) - x.1 (C.vertex i)) 0 with h0 | h0 | h0
      · refine (hζ (.inr (key ht (neg_pos.2 h0) ?_))).elim
        rw [h2, Circle.coe_neg, Complex.ofReal_neg, neg_mul_neg]
      · exact (hne ht (by rw [h2, h0, Complex.ofReal_zero, zero_mul])).elim
      · exact (hζ (.inl (key ht h0 h2))).elim
    · exact mem_indexSet_three (h ▸ (htri j).ge)

end StratifiedComplex

end DefectTQFT
