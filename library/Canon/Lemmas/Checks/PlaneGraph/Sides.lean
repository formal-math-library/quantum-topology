/-
The values of winding numbers on the two sides of the half edges of a plane graph.
-/
import Canon.Lemmas.Checks.PlaneGraph.StraightStarts
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# The two sides of a half edge

On the left of the radius of a half edge a flow has a winding number which exceeds the one on the
right by the flow through the half edge. Between two consecutive radii at a vertex there is no
part of the graph, so the value on the left of one is the value on the right of the next.

## Main definitions and results

* `Checks.PlaneGraph.StraightStarts.side`: the values on the two sides.
* `Checks.PlaneGraph.StraightStarts.eventually_winding_eq_side`: they are the winding numbers close
  to the middle of the radius.
* `Checks.PlaneGraph.StraightStarts.side_eq_side_of_next`: the two sides of a corner.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Filter Topology Jordan

namespace Checks.PlaneGraph

/-- A function with values in the multiples of `2 π i` that has a limit is in the end equal to
it. -/
theorem eventually_eq_of_tendsto {X : Type*} {l : Filter X} [l.NeBot] {W : X → ℂ} {w : ℂ}
    (h : Tendsto W l (𝓝 w)) (hint : ∀ᶠ q in l, ∃ n : ℤ, W q = n * (2 * Real.pi * Complex.I)) :
    ∀ᶠ q in l, W q = w := by
  have h1 := (h.eventually (ball_mem_nhds w one_pos)).and hint
  obtain ⟨q₀, h0, n₀, hn₀⟩ := h1.exists
  have h2 : ∀ᶠ q in l, W q = W q₀ := by
    filter_upwards [h1] with q ⟨hq, n, hn⟩
    have h3 : dist (W q) (W q₀) < 2 := by
      have := dist_triangle_right (W q) (W q₀) w
      linarith
    have h4 : dist (W q) (W q₀) = |((n - n₀ : ℤ) : ℝ)| * (2 * Real.pi) := by
      rw [dist_eq_norm, hn, hn₀, ← sub_mul, norm_mul, ← Int.cast_sub, Complex.norm_intCast]
      congr 1
      simp [abs_of_pos Real.pi_pos]
    have h5 : n - n₀ = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |((n - n₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [h4] at h3
      nlinarith [Real.two_le_pi]
    rw [hn, hn₀, sub_eq_zero.1 h5]
  have h7 : W q₀ = w :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (h2.mono fun q hq => hq.symm)) h
  exact h2.mono fun q hq => hq.trans h7

/-- The logarithm of a point above the real axis, from that of the opposite point. -/
theorem log_eq_log_neg_add {x : ℂ} (hx : 0 < x.im) :
    Complex.log x = Complex.log (-x) + Real.pi * Complex.I := by
  refine Complex.ext ?_ ?_
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx]

/-- The logarithm of a point below the real axis, from that of the opposite point. -/
theorem log_eq_log_neg_sub {x : ℂ} (hx : x.im < 0) :
    Complex.log x = Complex.log (-x) - Real.pi * Complex.I := by
  refine Complex.ext ?_ ?_
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hx]

namespace StraightStarts

variable {D : Type*} {α : Equiv.Perm D} (A : StraightStarts α)

/-- The points of the radius of a half edge. -/
def ray (d : D) (t : ℝ) : ℂ := A.base d + t * (A.bend d - A.base d)

/-- The middle of the radius of a half edge. -/
noncomputable def spot (d : D) : ℂ := A.ray d (1 / 2)

/-- The coordinate of a point along the radius of a half edge. -/
noncomputable def coord (d : D) (q : ℂ) : ℂ := (q - A.base d) / (A.bend d - A.base d)

variable {A} in
/-- A radius consists of its points with parameters between zero and one. -/
theorem mem_segment_iff {d : D} {q : ℂ} :
    q ∈ segment ℝ (A.base d) (A.bend d) ↔ ∃ t ∈ Icc (0 : ℝ) 1, A.ray d t = q := by
  rw [segment_eq_image']
  simp only [mem_image, Complex.real_smul, ray]

/-- The coordinate of a point of a radius is its parameter. -/
theorem coord_ray (d : D) (t : ℝ) : A.coord d (A.ray d t) = t := by
  rw [coord, ray, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 (A.bend_ne_base d))]

/-- The side of a radius on which a turned copy of it lies. -/
theorem coord_turn_im (d : D) (φ : ℝ) :
    (A.coord d (A.base d + (1 / 2 : ℝ) *
      (Complex.exp (φ * Complex.I) * (A.bend d - A.base d)))).im = Real.sin φ / 2 := by
  rw [coord, add_sub_cancel_left, ← mul_assoc,
    mul_div_cancel_right₀ _ (sub_ne_zero.2 (A.bend_ne_base d)), Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- The middle of a radius has the coordinate one half. -/
theorem coord_spot (d : D) : A.coord d (A.spot d) = 1 / 2 := by
  rw [spot, coord_ray]
  norm_num

/-- The coordinate along a radius is a continuous function. -/
theorem continuous_coord (d : D) : Continuous (A.coord d) := by
  unfold coord
  fun_prop

/-- The distance of a point of a radius from its vertex. -/
theorem dist_ray_base (d : D) {t : ℝ} (ht : 0 ≤ t) : dist (A.ray d t) (A.base d) = t * A.r := by
  rw [dist_eq_norm, ray, add_sub_cancel_left, norm_mul, ← dist_eq_norm, A.dist_bend,
    Complex.norm_real, Real.norm_of_nonneg ht]

/-- Points close to two vertices can only be equal if the vertices are. -/
theorem base_eq_of_dist_le {d d' : D} {q : ℂ} (hq : dist q (A.base d) ≤ A.r)
    (hq' : dist q (A.base d') ≤ A.r) : A.base d' = A.base d := by
  by_contra hne
  have h1 := A.lt_dist d' d hne
  have h2 := dist_triangle_left (A.base d') (A.base d) q
  linarith

/-- A point close to a vertex lies on no half edge beyond its radius. -/
theorem notMem_rest {d d' : D} {q : ℂ} (hq : dist q (A.base d) < A.r) : q ∉ A.rest d' := by
  intro h
  have h1 := A.eq_bend d' d q h hq.le
  have h2 := A.dist_bend d'
  rw [← h1] at h2
  rw [← A.base_eq_of_dist_le hq.le h2.le, h2] at hq
  exact hq.false

/-- The radii are known from the directions in which they leave their vertices. -/
theorem eq_of_eq_ray {d d' : D} {u : ℂ} (hu : ‖u‖ = A.r) {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : A.ray d' t = A.base d + s * u) :
    A.base d' = A.base d ∧ t = s ∧ A.bend d' - A.base d' = u := by
  have hr := A.r_pos
  have h1 := A.dist_ray_base d' ht.1
  have h2 : dist (A.ray d' t) (A.base d) = s * A.r := by
    rw [h, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have h3 : A.base d' = A.base d :=
    A.base_eq_of_dist_le (by rw [h2]; nlinarith) (by rw [h1]; nlinarith [ht.2])
  have h4 : t = s := by
    rw [← h3, h1] at h2
    exact mul_right_cancel₀ hr.ne' h2
  refine ⟨h3, h4, ?_⟩
  rw [ray, h3, h4] at h
  rw [h3]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') (add_left_cancel h)

/-- Two radii meet at most in their vertices. -/
theorem eq_of_ray_eq_ray {d d' : D} {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : A.ray d' t = A.ray d s) : d' = d ∧ t = s := by
  have h0 : ‖A.bend d - A.base d‖ = A.r := by rw [← dist_eq_norm, A.dist_bend]
  obtain ⟨h1, h2, h3⟩ := A.eq_of_eq_ray h0 hs hs1 ht h
  rw [h1] at h3
  exact ⟨A.bend_injective (sub_left_injective h3), h2⟩

/-- The middle of a radius lies in the open disc about its vertex. -/
theorem dist_spot_base_lt (d : D) : dist (A.spot d) (A.base d) < A.r := by
  rw [spot, A.dist_ray_base d (by norm_num)]
  linarith [A.r_pos]

/-- The middle of a radius lies on no other radius. -/
theorem spot_notMem_segment {d d' : D} (hd : d' ≠ d) :
    A.spot d ∉ segment ℝ (A.base d') (A.bend d') := fun h => by
  obtain ⟨t, ht, h1⟩ := mem_segment_iff.1 h
  exact hd (A.eq_of_ray_eq_ray (by norm_num) (by norm_num) ht h1).1

/-- The logarithm that jumps across a radius, in the coordinate along the radius. -/
theorem div_eq_neg (d : D) {q : ℂ} (hq : (A.coord d q).im ≠ 0) :
    (A.bend d - q) / (A.base d - q) = -((A.coord d q)⁻¹ - 1) := by
  have h1 := sub_ne_zero.2 (A.bend_ne_base d)
  have h2 : q - A.base d ≠ 0 := fun h => hq (by simp [coord, h])
  have h3 : A.base d - q ≠ 0 := fun h => h2 (by rw [← neg_sub, h, neg_zero])
  unfold coord
  rw [inv_div]
  field_simp
  ring

/-- A part of the logarithm which has the limit zero at the middle of a radius. -/
theorem tendsto_log_coord (d : D) :
    Tendsto (fun q => Complex.log ((A.coord d q)⁻¹ - 1)) (𝓝 (A.spot d)) (𝓝 0) := by
  have h1 : ((A.coord d (A.spot d))⁻¹ - 1) = 1 := by
    rw [A.coord_spot]
    norm_num
  have h2 : ContinuousAt (fun q => Complex.log ((A.coord d q)⁻¹ - 1)) (A.spot d) := by
    refine ContinuousAt.clog (((A.continuous_coord d).continuousAt.inv₀ ?_).sub
      continuousAt_const) ?_
    · rw [A.coord_spot]
      norm_num
    · rw [h1]
      exact Complex.one_mem_slitPlane
  have h3 := h2.tendsto
  rwa [h1, Complex.log_one] at h3

/-- There are points on both sides of a radius, as close to its middle as one wishes. -/
theorem neBot_side (d : D) {ε : ℝ} (hε : ε ≠ 0) :
    (𝓝[{q | 0 < ε * (A.coord d q).im}] (A.spot d)).NeBot := by
  have h0 := sub_ne_zero.2 (A.bend_ne_base d)
  have h1 : Tendsto (fun t : ℝ => A.spot d + ε * t * Complex.I * (A.bend d - A.base d)) (𝓝[>] 0)
      (𝓝[{q | 0 < ε * (A.coord d q).im}] (A.spot d)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun t : ℝ =>
          A.spot d + ε * t * Complex.I * (A.bend d - A.base d) := by fun_prop
      simpa using (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h3 : A.coord d (A.spot d + ε * t * Complex.I * (A.bend d - A.base d)) =
          1 / 2 + ε * t * Complex.I := by
        rw [← A.coord_spot d]
        unfold coord
        field_simp
        ring
      have h4 : 0 < ε * ε * t := mul_pos (mul_self_pos.2 hε) ht
      simpa [h3, ← mul_assoc] using h4
  exact h1.neBot

/-- The logarithm that jumps across a radius, on one side of it. -/
theorem log_div_eq (d : D) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : ℂ}
    (hq : 0 < ε * (A.coord d q).im) :
    Complex.log ((A.bend d - q) / (A.base d - q)) =
      Complex.log ((A.coord d q)⁻¹ - 1) + ε * (Real.pi * Complex.I) := by
  have him : (A.coord d q).im ≠ 0 := fun h => by simp [h] at hq
  have hpos : 0 < Complex.normSq (A.coord d q) := Complex.normSq_pos.2 fun h => him (by simp [h])
  have h1 : (-((A.coord d q)⁻¹ - 1)).im = (A.coord d q).im / Complex.normSq (A.coord d q) := by
    simp [Complex.inv_im, neg_div]
  rw [A.div_eq_neg d him]
  rcases hε with rfl | rfl
  · rw [log_eq_log_neg_add (by rw [h1]; exact div_pos (by linarith) hpos), neg_neg]
    simp
  · rw [log_eq_log_neg_sub (by rw [h1]; exact div_neg_of_neg_of_pos (by linarith) hpos), neg_neg]
    push_cast
    ring

variable [Fintype D]

/-- The mean of the winding numbers of a flow on the two sides of a half edge, times `2 π i`. -/
noncomputable def mean (z : D → ℤ) (d : D) : ℂ := by
  classical
  exact ∑ d' ∈ Finset.univ.erase d,
      z d' * Complex.log ((A.bend d' - A.spot d) / (A.base d' - A.spot d)) +
    ∑ d', z d' * A.restLog d' (A.spot d)

/-- The winding number of a flow on one side of a half edge, times `2 π i`: on the left for
`ε = 1`, on the right for `ε = -1`. -/
noncomputable def side (z : D → ℤ) (ε : ℝ) (d : D) : ℂ :=
  A.mean z d + z d * (ε * (Real.pi * Complex.I))

variable {A} {z : D → ℤ}

/-- Close to the middle of a radius there is no part of the graph off the radius. -/
theorem eventually_notMem_graph (d : D) :
    ∀ᶠ q in 𝓝 (A.spot d), (A.coord d q).im ≠ 0 → q ∉ A.graph := by
  have h1 : ∀ᶠ q in 𝓝 (A.spot d), ∀ d', d' ≠ d → q ∉ segment ℝ (A.base d') (A.bend d') := by
    rw [eventually_all]
    intro d'
    by_cases hd : d' = d
    · exact Eventually.of_forall fun q h => absurd hd h
    · have h2 : IsClosed (segment ℝ (A.base d') (A.bend d')) := by
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      filter_upwards [h2.isOpen_compl.mem_nhds (A.spot_notMem_segment hd)] with q hq _ using hq
  have h2 : ∀ᶠ q in 𝓝 (A.spot d), dist q (A.base d) < A.r :=
    (continuous_id.dist continuous_const).continuousAt.eventually_lt_const (A.dist_spot_base_lt d)
  filter_upwards [h1, h2] with q hq1 hq2 him hq
  obtain ⟨d', h3 | h3⟩ := mem_iUnion.1 hq
  · by_cases hd : d' = d
    · subst hd
      obtain ⟨t, -, rfl⟩ := mem_segment_iff.1 h3
      exact him (by rw [A.coord_ray, Complex.ofReal_im])
    · exact hq1 d' hd h3
  · exact A.notMem_rest hq2 h3

/-- The sum of the parts of a winding number that are continuous across a radius. -/
theorem tendsto_winding_sub (d : D) :
    Tendsto (fun q => A.winding z q -
      z d * Complex.log ((A.bend d - q) / (A.base d - q))) (𝓝 (A.spot d)) (𝓝 (A.mean z d)) := by
  classical
  have h1 : ∀ q, A.winding z q - z d * Complex.log ((A.bend d - q) / (A.base d - q)) =
      ∑ d' ∈ Finset.univ.erase d, z d' * Complex.log ((A.bend d' - q) / (A.base d' - q)) +
        ∑ d', z d' * A.restLog d' q := by
    intro q
    rw [winding, sub_eq_iff_eq_add, add_right_comm,
      Finset.sum_erase_add _ _ (Finset.mem_univ d), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d' _ => mul_add _ _ _
  have h2 : A.mean z d = ∑ d' ∈ Finset.univ.erase d,
      z d' * Complex.log ((A.bend d' - A.spot d) / (A.base d' - A.spot d)) +
        ∑ d', z d' * A.restLog d' (A.spot d) := by
    unfold mean
    congr!
  simp only [h1, h2]
  refine Tendsto.add (tendsto_finsetSum _ fun d' hd' => tendsto_const_nhds.mul ?_)
    (tendsto_finsetSum _ fun d' _ => tendsto_const_nhds.mul ?_)
  · have h3 := A.spot_notMem_segment (Finset.ne_of_mem_erase hd')
    have h4 : A.base d' - A.spot d ≠ 0 := fun h => h3 (by
      rw [← sub_eq_zero.1 h]
      exact left_mem_segment ℝ _ _)
    exact ContinuousAt.clog (ContinuousAt.div (by fun_prop) (by fun_prop) h4)
      (div_mem_slitPlane_of_notMem_segment h3)
  · exact (A.continuousOn_restLog d').continuousAt
      ((A.isArc d').isCompact.isClosed.isOpen_compl.mem_nhds
        (A.notMem_rest (A.dist_spot_base_lt d)))

/-- A flow has one winding number on each side of a half edge, close to the middle of its
radius. -/
theorem eventually_winding_eq_side (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) (d : D) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q in 𝓝[{q | 0 < ε * (A.coord d q).im}] (A.spot d), A.winding z q = A.side z ε d := by
  have := A.neBot_side d (ε := ε) (by rcases hε with rfl | rfl <;> norm_num)
  refine eventually_eq_of_tendsto ?_ ?_
  · have h1 : Tendsto (fun q => A.winding z q -
        z d * Complex.log ((A.bend d - q) / (A.base d - q)) +
          z d * (Complex.log ((A.coord d q)⁻¹ - 1) + ε * (Real.pi * Complex.I)))
        (𝓝[{q | 0 < ε * (A.coord d q).im}] (A.spot d)) (𝓝 (A.side z ε d)) := by
      have h2 := (tendsto_winding_sub (A := A) (z := z) d).add
        (tendsto_const_nhds (x := (z d : ℂ)) |>.mul
          ((A.tendsto_log_coord d).add_const (ε * (Real.pi * Complex.I) : ℂ)))
      rw [zero_add] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [← A.log_div_eq d hε hq, sub_add_cancel]
  · filter_upwards [nhdsWithin_le_nhds (eventually_notMem_graph d), self_mem_nhdsWithin]
      with q hq him
    exact exists_int_winding hz hc (hq fun h => by simp [h] at him)

/-- **Around a corner.** If the half edge `d'` leaves its vertex next after `d`, counterclockwise,
then a flow has the same winding number on the left of `d` and on the right of `d'`. -/
theorem side_eq_side_of_next (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) {d d' : D} {τ : ℝ} (hτ : 0 < τ)
    (hbase : A.base d' = A.base d)
    (hturn : A.bend d' - A.base d' = Complex.exp (τ * Complex.I) * (A.bend d - A.base d))
    (hfree : ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
      A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend d - A.base d)) :
    A.side z 1 d = A.side z (-1) d' := by
  set p : ℝ → ℂ := fun θ =>
    A.base d + (1 / 2 : ℝ) * (Complex.exp (θ * Complex.I) * (A.bend d - A.base d)) with hp
  have hpc : Continuous p := by fun_prop
  have hr := A.r_pos
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I) * (A.bend d - A.base d)‖ = A.r := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm, A.dist_bend]
  have hgraph : Disjoint (p '' Ioo 0 τ) A.graph := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ, hθ, rfl⟩ hmem
    obtain ⟨e, h | h⟩ := mem_iUnion.1 hmem
    · obtain ⟨t, ht, h1⟩ := mem_segment_iff.1 h
      obtain ⟨h2, -, h3⟩ := A.eq_of_eq_ray (hnorm θ) (by norm_num) (by norm_num) ht h1
      exact hfree θ hθ e h2 h3
    · refine A.notMem_rest (d := d) ?_ h
      rw [dist_eq_norm, hp, add_sub_cancel_left, norm_mul, hnorm, Complex.norm_real]
      norm_num
      linarith
  -- the two ends of the turn
  have h0 : Tendsto p (𝓝[>] 0) (𝓝[{q | 0 < (1 : ℝ) * (A.coord d q).im}] (A.spot d)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h2 : p 0 = A.spot d := by simp [hp, spot, ray]
      rwa [h2] at h1
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      have h3 := Real.sin_pos_of_mem_Ioo hθ
      rw [one_mul, hp, A.coord_turn_im]
      linarith
  have hp' : ∀ θ : ℝ, p θ = A.base d' +
      (1 / 2 : ℝ) * (Complex.exp ((θ - τ : ℝ) * Complex.I) * (A.bend d' - A.base d')) := by
    intro θ
    rw [hturn, hbase, ← mul_assoc (Complex.exp _), ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, sub_add_cancel]
  have h1 : Tendsto p (𝓝[<] τ) (𝓝[{q | 0 < (-1 : ℝ) * (A.coord d' q).im}] (A.spot d')) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hpc.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))
      have h2 : p τ = A.spot d' := by simp [hp', spot, ray]
      rwa [h2] at h1
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self τ Real.pi_pos)] with θ hθ
      have h3 : Real.sin (θ - τ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [hθ.1])
      rw [hp', A.coord_turn_im]
      linarith
  obtain ⟨θ, h2, hθ⟩ := ((h0.eventually (eventually_winding_eq_side hz hc d (Or.inl rfl))).and
    (Ioo_mem_nhdsGT hτ)).exists
  obtain ⟨θ', h3, hθ'⟩ := ((h1.eventually (eventually_winding_eq_side hz hc d' (Or.inr rfl))).and
    (Ioo_mem_nhdsLT hτ)).exists
  rw [← h2, ← h3]
  exact winding_eq_of_isPreconnected hz hc (isPreconnected_Ioo.image p hpc.continuousOn) hgraph
    (mem_image_of_mem p hθ) (mem_image_of_mem p hθ')

end StraightStarts

end Checks.PlaneGraph
