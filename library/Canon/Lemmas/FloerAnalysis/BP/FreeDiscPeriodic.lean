/-
Split functions of a free stabilisation, seen on the smaller diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain

/-!
# Split functions across a free disc

The two circles of a free disc cut it into the lens, the two moons and the outside.  A split
function of the free stabilisation has one value on each, and the values on the two moons add up
to those on the lens and outside.  With the outside value in the whole disc it becomes a split
function of the smaller diagram.

## Main results

* `FloerAnalysis.BP.IsFreeDisc.exists_isSplit_of_stabilised`.
-/

open Set Function Metric Topology Filter Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A split function of two sets takes one value on a preconnected set off both. -/
theorem eq_on_isPreconnected {X : Type*} [TopologicalSpace X] {A B T : Set X} {φ : X → ℤ}
    (h : IsSplit A B φ) (hT : IsPreconnected T) (hTAB : T ⊆ (A ∪ B)ᶜ) {x y : X} (hx : x ∈ T)
    (hy : y ∈ T) : φ x = φ y :=
  eq_of_continuousOn_of_isPreconnected h.continuousOn hT hTAB hx hy

/-- A point at distance one from a real number, in coordinates. -/
theorem sq_add_sq_eq_one {z : ℂ} {x : ℝ} (h : ‖z - x‖ = 1) : (z.re - x) ^ 2 + z.im ^ 2 = 1 := by
  rw [← one_pow 2, ← h, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

namespace IsFreeDisc

variable {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}

/-- A point of the free disc is on the lower circles of the stabilisation exactly if it is on the
left round circle. -/
theorem mem_lower_iff (h : IsFreeDisc D Z p ψ O) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    ψ z ∈ circleSet h.stabilised.lower ↔ ‖z - ((-(1 / 2) : ℝ) : ℂ)‖ = 1 := by
  rw [PairData.circleSet_lower, mem_union,
    or_iff_left (show ψ z ∉ circleSet D.lower from
      fun h' => h.notMem hz (Or.inl (Or.inl (Or.inl h'))))]
  show ψ z ∈ range (discCircle ψ (-(1 / 2))) ↔ _
  rw [range_discCircle, show ((-(1 / 2) : ℝ) : ℂ) = -(1 / 2) by norm_num]
  refine ⟨fun ⟨z', hz', he⟩ => ?_, fun h' => mem_image_of_mem ψ (mem_sphere_iff_norm.2 h')⟩
  obtain rfl := h.isDisc.injOn (h.subset ((ball_half_subset (by simp)).2.1 hz')) (h.subset hz) he
  exact mem_sphere_iff_norm.1 hz'

/-- A point of the free disc is on the upper circles of the stabilisation exactly if it is on the
right round circle. -/
theorem mem_upper_iff (h : IsFreeDisc D Z p ψ O) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    ψ z ∈ circleSet h.stabilised.upper ↔ ‖z - ((1 / 2 : ℝ) : ℂ)‖ = 1 := by
  rw [PairData.circleSet_upper, mem_union,
    or_iff_left (show ψ z ∉ circleSet D.upper from
      fun h' => h.notMem hz (Or.inl (Or.inl (Or.inr h'))))]
  show ψ z ∈ range (discCircle ψ (1 / 2)) ↔ _
  rw [range_discCircle, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num]
  refine ⟨fun ⟨z', hz', he⟩ => ?_, fun h' => mem_image_of_mem ψ (mem_sphere_iff_norm.2 h')⟩
  obtain rfl := h.isDisc.injOn (h.subset ((ball_half_subset (by simp)).2.1 hz')) (h.subset hz) he
  exact mem_sphere_iff_norm.1 hz'

/-- Straight segments of the disc off both round circles join points with equal values. -/
theorem apply_eq_of_segment (h : IsFreeDisc D Z p ψ O) {φ' : D.Surface → ℤ}
    (hφ' : IsSplit (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) φ') {a b : ℂ}
    (hab : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) * a.re + t * b.re) ^ 2 + ((1 - t) * a.im + t * b.im) ^ 2 ≤ 4 ∧
      ((1 - t) * a.re + t * b.re - -(1 / 2)) ^ 2 + ((1 - t) * a.im + t * b.im) ^ 2 ≠ 1 ∧
      ((1 - t) * a.re + t * b.re - 1 / 2) ^ 2 + ((1 - t) * a.im + t * b.im) ^ 2 ≠ 1) :
    φ' (ψ a) = φ' (ψ b) := by
  have hpt : ∀ z ∈ segment ℝ a b, z ∈ closedBall (0 : ℂ) 2 ∧
      (z.re - -(1 / 2)) ^ 2 + z.im ^ 2 ≠ 1 ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ≠ 1 := by
    rw [segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hab t ht
    have hre : ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by simp
    have him : ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by simp
    refine ⟨?_, by rwa [hre, him], by rwa [hre, him]⟩
    rw [mem_closedBall_zero_iff]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linarith
  refine eq_on_isPreconnected hφ' ((convex_segment a b).isPreconnected.image ψ
    (h.isDisc.contMDiffOn.continuousOn.mono fun z hz => h.subset (hpt z hz).1)) ?_
    (mem_image_of_mem ψ (left_mem_segment ℝ a b)) (mem_image_of_mem ψ (right_mem_segment ℝ a b))
  rintro _ ⟨z, hz, rfl⟩ hF
  obtain ⟨hz2, n1, n2⟩ := hpt z hz
  rcases hF with hF | hF
  · exact n1 (sq_add_sq_eq_one ((h.mem_lower_iff hz2).1 hF))
  · exact n2 (sq_add_sq_eq_one ((h.mem_upper_iff hz2).1 hF))

/-- Near the rim of the disc a split function of the stabilisation takes one value. -/
theorem apply_eq_outside (h : IsFreeDisc D Z p ψ O) {φ' : D.Surface → ℤ}
    (hφ' : IsSplit (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) φ') {z : ℂ}
    (hz : 7 / 4 ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) : φ' (ψ z) = φ' (ψ ⟨0, 2⟩) := by
  set m : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I) with hm
  set T : Set ℂ := m '' (Icc (7 / 4 : ℝ) 2 ×ˢ (univ : Set ℝ)) with hT
  have hmc : Continuous m := by fun_prop
  have hTm : ∀ z : ℂ, 7 / 4 ≤ ‖z‖ → ‖z‖ ≤ 2 → z ∈ T := fun z h1 h2 =>
    ⟨(‖z‖, z.arg), ⟨⟨h1, h2⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  have hTn : ∀ z ∈ T, 7 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    have : ‖m q‖ = q.1 := by
      simp [hm, Complex.norm_exp_ofReal_mul_I, abs_of_pos (by linarith [hq.1] : (0 : ℝ) < q.1)]
    exact ⟨this.symm ▸ hq.1, this.symm ▸ hq.2⟩
  have hT2 : T ⊆ closedBall (0 : ℂ) 2 := fun z hz => mem_closedBall_zero_iff.2 (hTn z hz).2
  have hR : ‖(⟨0, 2⟩ : ℂ)‖ = 2 := by simp [Complex.norm_def, Complex.normSq_apply]
  refine eq_on_isPreconnected hφ'
    ((((convex_Icc _ _).prod convex_univ).isPreconnected.image m hmc.continuousOn).image ψ
      (h.isDisc.contMDiffOn.continuousOn.mono (hT2.trans h.subset))) ?_
    (mem_image_of_mem ψ (hTm z hz hz')) (mem_image_of_mem ψ (hTm _ (by rw [hR]; norm_num) hR.le))
  rintro _ ⟨w, hw, rfl⟩ hF
  have h1 := (hTn w hw).1
  rcases hF with hF | hF
  · have := norm_sub_norm_le w ((-(1 / 2) : ℝ) : ℂ)
    rw [(h.mem_lower_iff (hT2 hw)).1 hF, Complex.norm_real] at this
    norm_num at this
    linarith
  · have := norm_sub_norm_le w ((1 / 2 : ℝ) : ℂ)
    rw [(h.mem_upper_iff (hT2 hw)).1 hF, Complex.norm_real] at this
    norm_num at this
    linarith

/-- Four points near a common point of the circles have the values of the marked points and of
the rim. -/
theorem apply_eq_anchors (h : IsFreeDisc D Z p ψ O) {φ' : D.Surface → ℤ}
    (hφ' : IsSplit (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) φ') {s δ : ℝ}
    (hs0 : 3 / 4 ≤ s) (hs1 : s ≤ 1) (hs2 : s * s = 3 / 4) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) :
    φ' (ψ ⟨0, s - δ⟩) = φ' (ψ 0) ∧ φ' (ψ ⟨0, s + δ⟩) = φ' (ψ ⟨0, 2⟩) ∧
      φ' (ψ ⟨-δ, s⟩) = φ' (ψ (-1)) ∧ φ' (ψ ⟨δ, s⟩) = φ' (ψ 1) := by
  have hside : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) * δ + t * (3 / 4) - 1 / 2) ^ 2 + s ^ 2 < 1 ∧
      1 < ((1 - t) * δ + t * (3 / 4) + 1 / 2) ^ 2 + s ^ 2 ∧
      ((1 - t) * δ + t * (3 / 4)) ^ 2 + s ^ 2 ≤ 4 := fun t ⟨t0, t1⟩ => by
    obtain ⟨x, hx⟩ : ∃ x, x = (1 - t) * δ + t * (3 / 4) := ⟨_, rfl⟩
    have x0 : δ ≤ x := by
      linarith [mul_nonneg t0 (show 0 ≤ 3 / 4 - δ by linarith)]
    have x1 : x ≤ 3 / 4 := by
      linarith [mul_nonneg (sub_nonneg.2 t1) (show 0 ≤ 3 / 4 - δ by linarith)]
    rw [← hx]
    have k := mul_self_le_mul_self (by linarith) x1
    have k' : 0 < x * (1 - x) := mul_pos (by linarith) (by linarith)
    exact ⟨by linarith, by linarith [mul_self_nonneg x], by linarith⟩
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 4 + t / 4) ^ 2 + ((1 - t) * s) ^ 2 < 1 ∧ 1 < (5 / 4 + t / 4) ^ 2 + ((1 - t) * s) ^ 2 ∧
      (3 / 4 + t / 4) ^ 2 + ((1 - t) * s) ^ 2 ≤ 4 := fun t ⟨t0, t1⟩ => by
    have e : ((1 - t) * s) ^ 2 = (1 - t) ^ 2 * (3 / 4) := by rw [mul_pow, sq s, hs2]
    rw [e]
    have k := mul_nonneg t0 (sub_nonneg.2 t1)
    exact ⟨by linarith, by linarith [sq_nonneg (1 - t), sq_nonneg t], by linarith⟩
  refine ⟨h.apply_eq_of_segment hφ' fun t ⟨t0, t1⟩ => ?_,
    h.apply_eq_of_segment hφ' fun t ⟨t0, t1⟩ => ?_,
    (h.apply_eq_of_segment hφ' (b := ⟨-(3 / 4), s⟩) fun t ht => ?_).trans
      (h.apply_eq_of_segment hφ' fun t ht => ?_),
    (h.apply_eq_of_segment hφ' (b := ⟨3 / 4, s⟩) fun t ht => ?_).trans
      (h.apply_eq_of_segment hφ' fun t ht => ?_)⟩
  · obtain ⟨y, hy⟩ : ∃ y, y = (1 - t) * (s - δ) := ⟨_, rfl⟩
    have y0 : 0 ≤ y := hy ▸ mul_nonneg (sub_nonneg.2 t1) (by linarith)
    have y1 : y ≤ s - δ := hy ▸ mul_le_of_le_one_left (by linarith) (by linarith)
    have k := mul_self_le_mul_self y0 y1
    have k' : 0 < δ * (s + s - δ) := mul_pos hδ (by linarith)
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, ← hy]
    exact ⟨by linarith, ne_of_lt (by linarith), ne_of_lt (by linarith)⟩
  · obtain ⟨y, hy⟩ : ∃ y, y = (1 - t) * (s + δ) + t * 2 := ⟨_, rfl⟩
    have hd : 0 ≤ 2 - (s + δ) := by linarith
    have y0 : s + δ ≤ y := by linarith [mul_nonneg t0 hd]
    have y1 : y ≤ 2 := by linarith [mul_nonneg (sub_nonneg.2 t1) hd]
    have k := mul_self_le_mul_self (by linarith) y0
    have k' := mul_self_le_mul_self (by linarith) y1
    have k'' : 0 < δ * (s + s + δ) := mul_pos hδ (by linarith)
    simp only [mul_zero, add_zero, ← hy]
    exact ⟨by linarith, ne_of_gt (by linarith), ne_of_gt (by linarith)⟩
  · obtain ⟨k1, k2, k3⟩ := hside t ht
    exact ⟨by linarith, ne_of_lt (by linarith), ne_of_gt (by linarith)⟩
  · obtain ⟨k1, k2, k3⟩ := hlow t ht
    simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero,
      mul_zero, add_zero]
    exact ⟨by linarith, ne_of_lt (by linarith), ne_of_gt (by linarith)⟩
  · obtain ⟨k1, k2, k3⟩ := hside t ht
    exact ⟨by linarith, ne_of_gt (by linarith), ne_of_lt (by linarith)⟩
  · obtain ⟨k1, k2, k3⟩ := hlow t ht
    simp only [Complex.one_re, Complex.one_im, mul_zero, add_zero]
    exact ⟨by linarith, ne_of_gt (by linarith), ne_of_lt (by linarith)⟩

/-- The four corners at a common point of the two circles: the values of a split function on the
moons add up to those in the lens and outside. -/
theorem apply_lens_add_outside (h : IsFreeDisc D Z p ψ O) {φ' : D.Surface → ℤ}
    (hφ' : IsSplit (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) φ') :
    φ' (ψ 0) + φ' (ψ ⟨0, 2⟩) = φ' (ψ 1) + φ' (ψ (-1)) := by
  have hcψ : ContinuousOn ψ (closedBall (0 : ℂ) 2) :=
    h.isDisc.contMDiffOn.continuousOn.mono h.subset
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : ℝ, 3 / 4 ≤ s ∧ s ≤ 1 ∧ s * s = 3 / 4 := by
    have : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact ⟨_, by nlinarith [Real.sqrt_nonneg 3], by nlinarith [Real.sqrt_nonneg 3], this⟩
  have hin : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 / 16 → 0 ≤ v → v ≤ 1 / 16 → 0 < u + v →
      (1 / 2 - u) ^ 2 + (s - v) ^ 2 < 1 := fun u v u0 u1 v0 v1 huv => by
    nlinarith [mul_nonneg u0 (sub_nonneg.2 u1), mul_nonneg v0 (sub_nonneg.2 v1),
      mul_nonneg v0 (sub_nonneg.2 hs0)]
  have hout : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u + v → 1 < (1 / 2 + u) ^ 2 + (s + v) ^ 2 :=
    fun u v u0 v0 huv => by
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg v0 (sub_nonneg.2 hs0)]
  set e : ℂ := ⟨0, s⟩ with he
  have he2 : e ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg e) zero_le_two two_ne_zero,
      Complex.sq_norm, Complex.normSq_apply]
    simp [he]
    linarith
  -- the summands near the common point
  obtain ⟨U, hU, hUe, f, g, hf, hg, hfg⟩ := hφ' (ψ e)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds he2)
    ((hcψ.continuousAt (mem_of_superset (isOpen_ball.mem_nhds he2)
      ball_subset_closedBall)).preimage_mem_nhds (hU.mem_nhds hUe)))
  obtain ⟨δ, hδ, hδ', hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ δ < r :=
    ⟨min (r / 2) (1 / 16), lt_min (by positivity) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hseg : ∀ (S : Set D.Surface) (k : D.Surface → ℤ) (x : ℝ), ContinuousOn k (U \ S) →
      (∀ z ∈ closedBall (0 : ℂ) 2, ψ z ∈ S → ‖z - (x : ℂ)‖ = 1) →
      ∀ a b : ℂ, ‖a - e‖ ≤ δ → ‖b - e‖ ≤ δ →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((1 - t) * a.re + t * b.re - x) ^ 2 + ((1 - t) * a.im + t * b.im) ^ 2 ≠ 1) →
      k (ψ a) = k (ψ b) := by
    intro S k x hk hS a b ha hb hab
    have hsub : segment ℝ a b ⊆ ball e r := (convex_ball e r).segment_subset
      (mem_ball_iff_norm.2 (ha.trans_lt hδr)) (mem_ball_iff_norm.2 (hb.trans_lt hδr))
    have hsub2 : segment ℝ a b ⊆ closedBall (0 : ℂ) 2 := fun z hz =>
      ball_subset_closedBall (hrU (hsub hz)).1
    refine eq_of_continuousOn_of_isPreconnected hk
      ((convex_segment a b).isPreconnected.image ψ (hcψ.mono hsub2)) ?_
      (mem_image_of_mem ψ (left_mem_segment ℝ a b))
      (mem_image_of_mem ψ (right_mem_segment ℝ a b))
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hrU (hsub hz)).2, fun hzS => ?_⟩
    have hn := sq_add_sq_eq_one (hS z (hsub2 hz) hzS)
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine hab t ht ?_
    simpa using hn
  have hS₁ := fun z hz => (h.mem_lower_iff (z := z) hz).1
  have hS₂ := fun z hz => (h.mem_upper_iff (z := z) hz).1
  set L : ℂ := ⟨0, s - δ⟩ with hL
  set T : ℂ := ⟨0, s + δ⟩ with hT
  set Xl : ℂ := ⟨-δ, s⟩ with hXl
  set Xr : ℂ := ⟨δ, s⟩ with hXr
  obtain ⟨dL, dT, dl, dr⟩ : ‖L - e‖ ≤ δ ∧ ‖T - e‖ ≤ δ ∧ ‖Xl - e‖ ≤ δ ∧ ‖Xr - e‖ ≤ δ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hL, hT, hXl, hXr, he, Complex.norm_def, Complex.normSq_apply,
        Real.sqrt_mul_self hδ.le]
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * δ ∧ t * δ ≤ 1 / 16 ∧ 0 ≤ (1 - t) * δ ∧
      (1 - t) * δ ≤ 1 / 16 ∧ 0 < t * δ + (1 - t) * δ := fun t ⟨t0, t1⟩ =>
    ⟨mul_nonneg t0 hδ.le, by nlinarith, mul_nonneg (sub_nonneg.2 t1) hδ.le, by nlinarith,
      by linarith⟩
  have f1 : f (ψ L) = f (ψ Xl) := hseg _ f _ hf hS₁ L Xl dL dl fun t ht => by
    obtain ⟨u0, u1, v0, v1, huv⟩ := hw t ht
    simp only [hL, hXl]
    exact ne_of_lt (by linarith [hin _ _ u0 u1 v0 v1 huv])
  have f2 : f (ψ T) = f (ψ Xr) := hseg _ f _ hf hS₁ T Xr dT dr fun t ht => by
    obtain ⟨u0, -, v0, -, huv⟩ := hw t ht
    simp only [hT, hXr]
    exact ne_of_gt (by linarith [hout _ _ u0 v0 huv])
  have g1 : g (ψ L) = g (ψ Xr) := hseg _ g _ hg hS₂ L Xr dL dr fun t ht => by
    obtain ⟨u0, u1, v0, v1, huv⟩ := hw t ht
    simp only [hL, hXr]
    exact ne_of_lt (by linarith [hin _ _ u0 u1 v0 v1 huv])
  have g2 : g (ψ T) = g (ψ Xl) := hseg _ g _ hg hS₂ T Xl dT dl fun t ht => by
    obtain ⟨u0, -, v0, -, huv⟩ := hw t ht
    simp only [hT, hXl]
    exact ne_of_gt (by linarith [hout _ _ u0 v0 huv])
  have hoff : ∀ z : ℂ, ‖z - e‖ ≤ δ → (z.re - -(1 / 2)) ^ 2 + z.im ^ 2 ≠ 1 →
      (z.re - 1 / 2) ^ 2 + z.im ^ 2 ≠ 1 → φ' (ψ z) = f (ψ z) + g (ψ z) := by
    intro z hz n1 n2
    have hzr := hrU (mem_ball_iff_norm.2 (hz.trans_lt hδr))
    refine hfg _ ⟨hzr.2, ?_⟩
    rintro (hF | hF)
    · exact n1 (sq_add_sq_eq_one (hS₁ z (ball_subset_closedBall hzr.1) hF))
    · exact n2 (sq_add_sq_eq_one (hS₂ z (ball_subset_closedBall hzr.1) hF))
  have a0 := hin 0 δ le_rfl (by norm_num) hδ.le hδ' (by linarith)
  have a1 := hout 0 δ le_rfl hδ.le (by linarith)
  have a2 := hin δ 0 hδ.le hδ' le_rfl (by norm_num) (by linarith)
  have a3 := hout δ 0 hδ.le le_rfl (by linarith)
  have eL := hoff L dL (by simp only [hL]; exact ne_of_lt (by linarith))
    (by simp only [hL]; exact ne_of_lt (by linarith))
  have eT := hoff T dT (by simp only [hT]; exact ne_of_gt (by linarith))
    (by simp only [hT]; exact ne_of_gt (by linarith))
  have el := hoff Xl dl (by simp only [hXl]; exact ne_of_lt (by linarith))
    (by simp only [hXl]; exact ne_of_gt (by linarith))
  have er := hoff Xr dr (by simp only [hXr]; exact ne_of_gt (by linarith))
    (by simp only [hXr]; exact ne_of_lt (by linarith))
  obtain ⟨cL, cT, cl, cr⟩ := h.apply_eq_anchors hφ' hs0 hs1 hs2 hδ hδ'
  rw [← cL, ← cT, ← cl, ← cr, eL, eT, el, er, f1, f2, g1, g2]
  ring

open scoped Classical in
/-- **Erasing the circles of a free disc.**  A split function of the free stabilisation gives one
of the diagram with the same values off the disc, whose value at the centre adds to the value in
the lens to give the sum of the values at the two new further points. -/
theorem exists_isSplit_of_stabilised (h : IsFreeDisc D Z p ψ O) {φ' : D.Surface → ℤ}
    (hφ' : IsSplit (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) φ') :
    ∃ φ : D.Surface → ℤ, IsSplit (circleSet D.lower) (circleSet D.upper) φ ∧
      (∀ y ∉ ψ '' closedBall (0 : ℂ) 2, φ y = φ' y) ∧
      φ p + φ' (ψ 0) = φ' (ψ 1) + φ' (ψ (-1)) := by
  have hcψ : ContinuousOn ψ (closedBall (0 : ℂ) 2) :=
    h.isDisc.contMDiffOn.continuousOn.mono h.subset
  set g₀ : ℤ := φ' (ψ ⟨0, 2⟩) with hg₀
  set K : Set D.Surface := ψ '' closedBall (0 : ℂ) (7 / 4) with hK
  have hK2 : closedBall (0 : ℂ) (7 / 4) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hcψ.mono hK2)).isClosed
  refine ⟨fun y => if y ∈ K then g₀ else φ' y, fun q => ?_,
    fun y hy => if_neg fun hyK => hy (image_mono hK2 hyK), ?_⟩
  · by_cases hq : q ∈ K
    · refine ⟨ψ '' ball (0 : ℂ) 2, h.isDisc.isOpen_image isOpen_ball
        (ball_subset_closedBall.trans h.subset), image_mono ?_ hq, fun _ => g₀, 0,
        continuousOn_const, continuousOn_const, ?_⟩
      · exact closedBall_subset_ball (by norm_num)
      · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
        simp only [Pi.zero_apply, add_zero]
        split_ifs with hzK
        · rfl
        · refine h.apply_eq_outside hφ' (le_of_not_gt fun hlt => hzK (mem_image_of_mem ψ ?_))
            (mem_ball_zero_iff.1 hz).le
          exact mem_closedBall_zero_iff.2 hlt.le
    · obtain ⟨V, hV, hqV, f₁, g₁, hf₁, hg₁, hfg₁⟩ := hφ' q
      have hnew : ∀ c : ℂ, ‖c‖ = 1 / 2 → range (discCircle ψ c) ⊆ K := fun c hc => by
        rw [range_discCircle]
        refine image_mono fun z hz => mem_closedBall_zero_iff.2 ?_
        have := norm_sub_norm_le z c
        rw [mem_sphere_iff_norm.1 hz, hc] at this
        linarith
      have hl : ∀ y ∉ K, y ∉ circleSet D.lower → y ∉ circleSet h.stabilised.lower := by
        intro y hyK hy
        rw [PairData.circleSet_lower]
        exact fun h' => h'.elim (fun h'' => hyK (hnew (-(1 / 2)) (by simp) h'')) hy
      have hu : ∀ y ∉ K, y ∉ circleSet D.upper → y ∉ circleSet h.stabilised.upper := by
        intro y hyK hy
        rw [PairData.circleSet_upper]
        exact fun h' => h'.elim (fun h'' => hyK (hnew (1 / 2) (by simp) h'')) hy
      refine ⟨V ∩ Kᶜ, hV.inter hKc.isOpen_compl, ⟨hqV, hq⟩, f₁, g₁,
        hf₁.mono fun y hy => ⟨hy.1.1, hl y hy.1.2 hy.2⟩,
        hg₁.mono fun y hy => ⟨hy.1.1, hu y hy.1.2 hy.2⟩,
        fun y hy => (if_neg hy.1.2).trans (hfg₁ y ⟨hy.1.1, ?_⟩)⟩
      exact fun h' => h'.elim (hl y hy.1.2 fun h'' => hy.2 (Or.inl h''))
        (hu y hy.1.2 fun h'' => hy.2 (Or.inr h''))
  · show (if p ∈ K then g₀ else φ' p) + φ' (ψ 0) = φ' (ψ 1) + φ' (ψ (-1))
    rw [if_pos ⟨0, mem_closedBall_self (by norm_num), h.centre⟩, hg₀]
    linarith [h.apply_lens_add_outside hφ']

end IsFreeDisc

end FloerAnalysis.BP
