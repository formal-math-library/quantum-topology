/-
The inner points of a disc with holes near its circles.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Sides
import Canon.Lemmas.Jordan.ArcAccess

/-!
# The inner points of a disc with holes near its circles

## Main results

* `BarNatan.HoledDisc.exists_isPreconnected_near`: near every point the inner points are connected.
-/

open Set Metric Topology Filter Jordan
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

/-- What is left of the open unit disc is connected if the removed set separates no two of its
points. -/
theorem isPreconnected_ball_diff {K : Set ℂ} (hK : sphere 0 1 ⊆ K)
    (h : ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ w ∈ ball (0 : ℂ) 1 \ K, w ∈ connectedComponentIn Kᶜ z) :
    IsPreconnected (ball (0 : ℂ) 1 \ K) := by
  rcases (ball (0 : ℂ) 1 \ K).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0]
    exact isPreconnected_empty
  have h1 : connectedComponentIn Kᶜ z ⊆ ball 0 1 :=
    subset_ball_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun p hp hp' => connectedComponentIn_subset _ _ hp (hK hp'))
      (mem_connectedComponentIn hz.2) hz.1
  have h2 : ball (0 : ℂ) 1 \ K = connectedComponentIn Kᶜ z :=
    Subset.antisymm (h z hz) fun p hp => ⟨h1 hp, connectedComponentIn_subset _ _ hp⟩
  rw [h2]
  exact isPreconnected_connectedComponentIn

/-- An arc that joins two pieces of a compact set separates nothing. -/
theorem isPreconnected_ball_diff_union {X Y L : Set ℂ} {a b : ℂ} (hX : IsCompact X)
    (hY : IsCompact Y) (hXY : Disjoint X Y) (hS : sphere 0 1 ⊆ X ∪ Y) (hL : IsArc L a b)
    (ha : L ∩ X = {a}) (hb : L ∩ Y = {b}) (h : IsPreconnected (ball (0 : ℂ) 1 \ (X ∪ Y))) :
    IsPreconnected (ball (0 : ℂ) 1 \ (X ∪ Y ∪ L)) := by
  refine isPreconnected_ball_diff (hS.trans subset_union_left) fun z hz w hw => ?_
  have h1 : w ∈ connectedComponentIn (X ∪ Y)ᶜ z :=
    h.subset_connectedComponentIn ⟨hz.1, fun h => hz.2 (Or.inl h)⟩ (fun p hp => hp.2)
      ⟨hw.1, fun h => hw.2 (Or.inl h)⟩
  have h2 : w ∈ connectedComponentIn Lᶜ z :=
    hL.isPreconnected_compl.subset_connectedComponentIn (fun h => hz.2 (Or.inr h)) Subset.rfl
      fun h => hw.2 (Or.inr h)
  have h3 := mem_connectedComponentIn_union hX hL.isCompact
    (by rw [inter_comm, ha]; exact isPreconnected_singleton)
    (connectedComponentIn_mono z (compl_subset_compl.2 subset_union_left) h1) h2
  have h4 := mem_connectedComponentIn_union (hX.union hL.isCompact) hY
    (by
      rw [union_inter_distrib_right, hXY.inter_eq, empty_union, hb]
      exact isPreconnected_singleton)
    h3 (connectedComponentIn_mono z (compl_subset_compl.2 subset_union_right) h1)
  rwa [union_right_comm] at h4

variable {ι : Type} (H : HoledDisc ι)

theorem mem_inner_or_exists {z : ℂ} (hz : z ∈ H.surface) :
    z ∈ H.inner ∨ ∃ c, z ∈ range (H.circleMap c) := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  refine h1 ⟨?_, fun h3 => ?_⟩
  · have h4 := h2 none
    rw [range_circleMap_none] at h4
    exact (mem_closedBall.1 hz.1).lt_of_ne h4
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
    have h4 := h2 (some i)
    rw [range_circleMap_some] at h4
    exact hz.2 (mem_iUnion.2 ⟨i, (mem_closedBall.1 hi).lt_of_ne h4⟩)

/-- The inner points near a circle are those on one of its sides. -/
theorem eventually_mem_inner_iff [Finite ι] {c : Option ι} {z : ℂ}
    (hz : z ∈ range (H.circleMap c)) : ∀ᶠ p in 𝓝 z, p ∈ H.inner ↔
      0 < sense c * (‖p - c.elim 0 H.centre‖ - c.elim 1 H.radius) := by
  cases c with
  | none =>
    rw [range_circleMap_none] at hz
    have h1 : ∀ᶠ p in 𝓝 z, ∀ i, p ∉ closedBall (H.centre i) (H.radius i) := by
      refine eventually_all.2 fun i => isClosed_closedBall.isOpen_compl.mem_nhds fun h => ?_
      exact (mem_ball.1 (H.closedBall_subset i h)).ne (mem_sphere.1 hz)
    filter_upwards [h1] with p hp
    simp [inner, sense, hp]
  | some i =>
    rw [range_circleMap_some] at hz
    have hz' := sphere_subset_closedBall hz
    have h1 : ∀ᶠ p in 𝓝 z, ∀ j, j ≠ i → p ∉ closedBall (H.centre j) (H.radius j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      · have h2 : z ∉ closedBall (H.centre j) (H.radius j) := fun h =>
          (H.pairwise_disjoint hj).le_bot ⟨h, hz'⟩
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h2] with p hp _ using hp
    filter_upwards [h1, isOpen_ball.mem_nhds (H.closedBall_subset i hz')] with p hp hp'
    have h3 : p ∈ H.inner ↔ p ∉ closedBall (H.centre i) (H.radius i) := by
      refine ⟨fun h h' => h.2 (mem_iUnion.2 ⟨i, h'⟩), fun h => ⟨hp', fun h' => ?_⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      rcases eq_or_ne j i with rfl | hji
      exacts [h hj, hp j hji hj]
    rw [h3, mem_closedBall, dist_eq_norm]
    simp [sense]

theorem norm_sub_centre {c : Option ι} {z : ℂ} (hz : z ∈ range (H.circleMap c)) :
    ‖z - c.elim 0 H.centre‖ = c.elim 1 H.radius := by
  cases c with
  | none =>
    rw [range_circleMap_none] at hz
    simpa using hz
  | some i =>
    rw [range_circleMap_some] at hz
    exact mem_sphere_iff_norm.1 hz

theorem elim_radius_pos (c : Option ι) : 0 < c.elim 1 H.radius :=
  c.rec one_pos H.radius_pos

/-- Polar coordinates about the centre of a circle: the inner points near a circle are those on one
side of the imaginary axis. -/
theorem eventually_polar [Finite ι] {c : Option ι} {z : ℂ} (hz : z ∈ range (H.circleMap c)) :
    ∀ᶠ w in 𝓝 (0 : ℂ), c.elim 0 H.centre + (z - c.elim 0 H.centre) * Complex.exp w ∈ H.inner ↔
      0 < sense c * w.re := by
  have hr := H.elim_radius_pos c
  have h1 : Continuous fun w : ℂ =>
      c.elim 0 H.centre + (z - c.elim 0 H.centre) * Complex.exp w := by fun_prop
  have h2 := h1.tendsto 0
  simp only [Complex.exp_zero, mul_one, add_sub_cancel] at h2
  filter_upwards [h2.eventually (H.eventually_mem_inner_iff hz)] with w hw
  have h3 : (c.elim 1 H.radius * Real.exp w.re - c.elim 1 H.radius : ℝ) =
      c.elim 1 H.radius * (Real.exp w.re - 1) := by ring
  rw [hw, add_sub_cancel_left, norm_mul, H.norm_sub_centre hz, Complex.norm_exp, h3]
  cases c with
  | none => simp [sense]
  | some i =>
    simp only [sense, Option.elim_some, one_mul] at hr ⊢
    rw [mul_pos_iff_of_pos_left hr, sub_pos, Real.one_lt_exp_iff]

/-- **Near every point of the disc the inner points are connected.** -/
theorem exists_isPreconnected_near [Finite ι] {z : ℂ} (hz : z ∈ H.surface) {V : Set ℂ}
    (hV : V ∈ 𝓝 z) :
    ∃ N ⊆ H.inner ∩ V, IsPreconnected N ∧ ∀ᶠ p in 𝓝 z, p ∈ H.inner → p ∈ N := by
  rcases H.mem_inner_or_exists hz with h | ⟨c, hc⟩
  · have ho : IsOpen H.inner :=
      isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem (ho.mem_nhds h) hV)
    exact ⟨ball z ε, h1, (convex_ball z ε).isPreconnected,
      by filter_upwards [ball_mem_nhds z hε] with p hp _ using hp⟩
  set a : ℂ := c.elim 0 H.centre with ha
  have hr : z - a ≠ 0 := norm_pos_iff.1 (by rw [H.norm_sub_centre hc]; exact H.elim_radius_pos c)
  have h1 : Continuous fun w : ℂ => a + (z - a) * Complex.exp w := by fun_prop
  have h2 := h1.tendsto 0
  simp only [Complex.exp_zero, mul_one, add_sub_cancel] at h2
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.eventually_polar hc).and (h2.eventually hV))
  refine ⟨(fun w : ℂ => a + (z - a) * Complex.exp w) '' (ball 0 δ ∩ {w | 0 < sense c * w.re}), ?_,
    ?_, ?_⟩
  · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨(h3 w hw).1.2 hw', (h3 w hw).2⟩
  · refine (Convex.isPreconnected ?_).image _ h1.continuousOn
    refine (convex_ball _ _).inter ?_
    exact convex_halfSpace_gt (f := fun w : ℂ => sense c * w.re)
      ⟨fun x y => by simp [mul_add], fun r x => by simp; ring⟩ 0
  · have h4 : ContinuousAt (fun p : ℂ => Complex.log ((p - a) / (z - a))) z := by
      refine ContinuousAt.clog (by fun_prop (disch := exact hr)) ?_
      rw [div_self hr]
      exact Complex.one_mem_slitPlane
    have h5 := h4.tendsto
    rw [div_self hr, Complex.log_one] at h5
    have h6 : ∀ᶠ p in 𝓝 z, p - a ≠ 0 :=
      (continuous_id.sub continuous_const).continuousAt.eventually_ne hr
    filter_upwards [h5 (ball_mem_nhds _ hδ), h6] with p hp hp' hpi
    have h7 : a + (z - a) * Complex.exp (Complex.log ((p - a) / (z - a))) = p := by
      rw [Complex.exp_log (div_ne_zero hp' hr), mul_div_cancel₀ _ hr, add_sub_cancel]
    refine ⟨_, ⟨hp, (h3 _ hp).1.1 ?_⟩, h7⟩
    rw [h7]
    exact hpi

/-- Every point of a circle is the end of a short arc that otherwise consists of inner points. -/
theorem exists_isArc_near [Finite ι] {c : Option ι} {z : ℂ} (hz : z ∈ range (H.circleMap c))
    {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∃ x ∈ H.inner ∩ V, ∃ A, IsArc A x z ∧ A ⊆ H.inner ∩ V ∪ {z} := by
  set a : ℂ := c.elim 0 H.centre with ha
  have hr : z - a ≠ 0 := norm_pos_iff.1 (by rw [H.norm_sub_centre hz]; exact H.elim_radius_pos c)
  have h1 : Continuous fun t : ℝ => a + (z - a) * Complex.exp (sense c * t : ℝ) := by fun_prop
  have h2 := h1.tendsto 0
  have h0 : Tendsto (fun t : ℝ => ((sense c * t : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => ((sense c * t : ℝ) : ℂ) := by fun_prop
    simpa using h.tendsto 0
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, add_sub_cancel] at h2
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((h0.eventually (H.eventually_polar hz)).and (h2.eventually hV))
  have hs : sense c * sense c = 1 := by cases c <;> simp [sense]
  have h4 : ∀ t ∈ Ioc 0 (δ / 2), a + (z - a) * Complex.exp (sense c * t : ℝ) ∈ H.inner ∩ V := by
    intro t ht
    have h5 : t ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1.le]
      linarith [ht.2]
    refine ⟨(h3 t h5).1.2 ?_, (h3 t h5).2⟩
    rw [Complex.ofReal_re, ← mul_assoc, hs, one_mul]
    exact ht.1
  have h5 : InjOn (fun t : ℝ => a + (z - a) * Complex.exp (sense c * t : ℝ)) (Icc 0 (δ / 2)) := by
    intro s _ t _ hst
    have h6 := mul_left_cancel₀ hr (add_left_cancel hst)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at h6
    have h7 := Real.exp_injective (Complex.ofReal_injective h6)
    have h8 : sense c ≠ 0 := fun h => by simp [h] at hs
    exact mul_left_cancel₀ h8 h7
  have h6 := IsArc.of_Icc (half_pos hδ) h1.continuousOn h5
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, add_sub_cancel] at h6
  refine ⟨_, h4 (δ / 2) ⟨half_pos hδ, le_rfl⟩, _, h6.symm, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with rfl | h
  · exact Or.inr (by simp)
  · exact Or.inl (h4 t ⟨h, ht.2⟩)

theorem surface_subset_closure_inner [Finite ι] : H.surface ⊆ closure H.inner := by
  intro z hz
  rcases H.mem_inner_or_exists hz with h | ⟨c, hc⟩
  · exact subset_closure h
  · refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨x, hx, -⟩ := H.exists_isArc_near hc hV
    exact ⟨x, hx.2, hx.1⟩

/-- Two points of the circles in one region are joined by an arc in this region that otherwise
consists of inner points. -/
theorem exists_isArc_of_isPreconnected [Finite ι] {S R : Set ℂ} (hS : IsClosed S)
    (hR : IsPreconnected R) (hRS : R ⊆ H.surface \ S) {c c' : Option ι} {z z' : ℂ}
    (hz : z ∈ range (H.circleMap c)) (hz' : z' ∈ range (H.circleMap c')) (hne : z ≠ z')
    (hzR : z ∈ R) (hzR' : z' ∈ R) : ∃ L, IsArc L z z' ∧ L ⊆ H.inner \ S ∪ {z, z'} := by
  -- the inner points near two points of the region lie in one connected set
  obtain ⟨W, hWS, hW, h1, h2⟩ : ∃ W ⊆ H.inner \ S, IsPreconnected W ∧
      (∀ᶠ p in 𝓝 z, p ∈ H.inner → p ∈ W) ∧ ∀ᶠ p in 𝓝 z', p ∈ H.inner → p ∈ W := by
    refine hR.induction₂ (fun z z' => ∃ W ⊆ H.inner \ S, IsPreconnected W ∧
      (∀ᶠ p in 𝓝 z, p ∈ H.inner → p ∈ W) ∧ ∀ᶠ p in 𝓝 z', p ∈ H.inner → p ∈ W) ?_ ?_ ?_ hzR hzR'
    · intro x hx
      obtain ⟨N, hNS, hN, h⟩ := H.exists_isPreconnected_near (hRS hx).1
        (hS.isOpen_compl.mem_nhds (hRS hx).2)
      filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 h)] with y hy
      exact ⟨N, hNS, hN, h, hy⟩
    · rintro x y t - hy - ⟨W, hWS, hW, h1, h2⟩ ⟨W', hWS', hW', h1', h2'⟩
      obtain ⟨p, ⟨hp, hp'⟩, hpi⟩ := mem_closure_iff_nhds.1
        (H.surface_subset_closure_inner (hRS hy).1) _ (h2.and h1')
      refine ⟨W ∪ W', union_subset hWS hWS', hW.union p (hp hpi) (hp' hpi) hW', ?_, ?_⟩
      · exact h1.mono fun p hp hpi => Or.inl (hp hpi)
      · exact h2'.mono fun p hp hpi => Or.inr (hp hpi)
    · rintro x y - - ⟨W, hWS, hW, h1, h2⟩
      exact ⟨W, hWS, hW, h2, h1⟩
  obtain ⟨x, hx, A, hA, hAW⟩ := H.exists_isArc_near hz h1
  obtain ⟨y, hy, B, hB, hBW⟩ := H.exists_isArc_near hz' h2
  have ho : IsOpen H.inner :=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hopen : IsOpen (H.inner \ S) := ho.sdiff hS
  have hxW : x ∈ W := hx.2 hx.1
  have hWC : W ⊆ connectedComponentIn (H.inner \ S) x := hW.subset_connectedComponentIn hxW hWS
  have hz0 : z ∉ H.inner := fun h => by
    have h3 := (H.eventually_mem_inner_iff hz).self_of_nhds.1 h
    rw [H.norm_sub_centre hz, sub_self, mul_zero] at h3
    exact lt_irrefl _ h3
  obtain ⟨L, hL, hLW⟩ := exists_isArc_subset_union_pair hopen.connectedComponentIn
    isPreconnected_connectedComponentIn hne
    (fun h => hz0 (connectedComponentIn_subset _ _ h).1)
    ⟨x, hWC hxW, A, hA, fun p hp => (hAW hp).imp_left fun h => hWC (h.2 h.1)⟩
    ⟨y, hWC (hy.2 hy.1), B, hB, fun p hp => (hBW hp).imp_left fun h => hWC (h.2 h.1)⟩
  exact ⟨L, hL, fun p hp => (hLW hp).imp_left fun h => connectedComponentIn_subset _ _ h⟩

/-- The disc with holes is connected. -/
theorem isPreconnected_inner [Finite ι] : IsPreconnected H.inner := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, IsPreconnected
      (ball (0 : ℂ) 1 \ (sphere 0 1 ∪ ⋃ i ∈ s, closedBall (H.centre i) (H.radius i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : ball (0 : ℂ) 1 \ (sphere 0 1 ∪ ⋃ i ∈ (∅ : Finset ι),
          closedBall (H.centre i) (H.radius i)) = ball 0 1 := by
        ext z
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, Set.mem_sdiff,
          mem_ball_zero_iff, mem_sphere_zero_iff_norm]
        exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
      rw [h]
      exact (convex_ball _ _).isPreconnected
    | insert i s hi ih =>
      have hc : IsCompact (⋃ j ∈ s, closedBall (H.centre j) (H.radius j)) :=
        s.isCompact_biUnion fun j _ => isCompact_closedBall _ _
      have h0 : (sphere (0 : ℂ) 1 ∪ ⋃ j ∈ s, closedBall (H.centre j) (H.radius j)) ∩
          closedBall (H.centre i) (H.radius i) = ∅ := by
        refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 ?_)
        rintro z (hz | hz) hz'
        · exact (mem_ball.1 (H.closedBall_subset i hz')).ne (mem_sphere.1 hz)
        · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
          exact (H.pairwise_disjoint (ne_of_mem_of_not_mem hj hi)).le_bot ⟨hz, hz'⟩
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
      refine isPreconnected_ball_diff (subset_union_left.trans subset_union_left)
        fun z hz w hw => ?_
      refine mem_connectedComponentIn_union ((isCompact_sphere _ _).union hc)
        (isCompact_closedBall _ _) (by rw [h0]; exact isPreconnected_empty) ?_ ?_
      · exact ih.subset_connectedComponentIn ⟨hz.1, fun h => hz.2 (Or.inl h)⟩ (fun p hp => hp.2)
          ⟨hw.1, fun h => hw.2 (Or.inl h)⟩
      · exact (isPreconnected_compl_closedBall _ _).subset_connectedComponentIn
          (fun h => hz.2 (Or.inr h)) Subset.rfl fun h => hw.2 (Or.inr h)
  have h := key Finset.univ
  have h' : ball (0 : ℂ) 1 \ (sphere 0 1 ∪ ⋃ i ∈ (Finset.univ : Finset ι),
      closedBall (H.centre i) (H.radius i)) = H.inner := by
    ext z
    simp only [Finset.mem_univ, iUnion_true, Set.mem_sdiff, mem_union, not_or, inner,
      mem_ball_zero_iff, mem_sphere_zero_iff_norm]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.ne, h.2⟩⟩
  rwa [h'] at h

end BarNatan.HoledDisc
