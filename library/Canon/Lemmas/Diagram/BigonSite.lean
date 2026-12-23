/-
A second Reidemeister move along a segment across a face of a plane diagram.
-/
import Canon.Lemmas.Diagram.BigonSite.Affine
import Canon.Lemmas.Diagram.BigonSite.Push
import Canon.Lemmas.Diagram.EventWindow
import Mathlib.Analysis.Convex.Deriv

/-!
# Second moves along segments

Let a straight segment join two points of a plane diagram, each passed once, meet the diagram
nowhere else and be tangent to neither strand.  Then, after a plane isotopy which keeps every
marking of a code, one strand can be pushed over the other along the segment.  The sign of the
first new crossing and the order of the two crossings along the lower strand are read from the
sides on which the two strands cross the segment.

The isotopy is affine: it makes the segment vertical and centred at the origin, and then stretches
the first coordinate so much that the two strands are nearly horizontal in the disc on the
segment, which is enlarged a little and meets nothing else.

## Main results

* `Diagram.PlaneDiagram.exists_addsBigon_of_segment`: the move along the segment.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- A point lies in the closed disc about the origin exactly if the sum of the squares of its
coordinates is at most the squared radius, and in the open disc exactly if it is less. -/
theorem mem_ball_zero_iff_sq {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin 2)) :
    (z ∈ Metric.closedBall 0 r ↔ z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2) ∧
      (z ∈ Metric.ball 0 r ↔ z 0 ^ 2 + z 1 ^ 2 < r ^ 2) := by
  rw [mem_closedBall_zero_iff, mem_ball_zero_iff, ← sq_le_sq₀ (norm_nonneg z) hr,
    ← sq_lt_sq₀ (norm_nonneg z) hr, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  simp [Fin.sum_univ_two]

/-- **The sublevel set of a steep parabola plus a square is an interval.**  For a smooth `f` with
`f 0 ^ 2 < c` and any `ξ > 0`, for all large `K` the points of `[-ξ, ξ]` at which
`K² x² + f x ^ 2` is at most `c`, or less than `c`, form a closed, or open, interval about `0`. -/
theorem eventually_exists_sublevel_interval {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ξ c : ℝ}
    (hξ : 0 < ξ) (h0 : f 0 ^ 2 < c) :
    ∀ᶠ K : ℝ in atTop, ∃ xm xp : ℝ, -ξ < xm ∧ xm < 0 ∧ 0 < xp ∧ xp < ξ ∧
      ∀ x ∈ Icc (-ξ) ξ, ((K * x) ^ 2 + f x ^ 2 ≤ c ↔ x ∈ Icc xm xp) ∧
        ((K * x) ^ 2 + f x ^ 2 < c ↔ x ∈ Ioo xm xp) := by
  set q : ℝ → ℝ := fun x => f x ^ 2 with hq
  have hqc : ContDiff ℝ ∞ q := hf.pow 2
  have hq1 : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.1 hqc).2
  have hq2 : Continuous (deriv (deriv q)) := hq1.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -ξ) (b := ξ)).exists_bound_of_continuousOn hq2.continuousOn
  have hsq : Tendsto (fun K : ℝ => K ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [hsq.eventually_gt_atTop M, hsq.eventually_gt_atTop (c / ξ ^ 2),
    eventually_gt_atTop (0 : ℝ)] with K hKM hKc hK
  set h : ℝ → ℝ := fun x => K ^ 2 * x ^ 2 + q x with hh
  have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
  have hd1 : deriv h = fun x => K ^ 2 * (2 * x) + deriv q x := by
    funext x
    refine ((((hasDerivAt_id x).pow 2).const_mul (K ^ 2)).add
      (hqc.differentiable (by simp) x).hasDerivAt).congr_deriv ?_ |>.deriv
    simp
  have hconv : StrictConvexOn ℝ (Icc (-ξ) ξ) h := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      ((contDiff_const.mul (contDiff_id.pow 2)).add hqc).continuous.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    show 0 < deriv (deriv h) x
    have h2 : HasDerivAt (fun y => K ^ 2 * (2 * y) + deriv q y)
        (K ^ 2 * (2 * 1) + deriv (deriv q) x) x :=
      (((hasDerivAt_id x).const_mul 2).const_mul (K ^ 2)).add
        (hq1.differentiable (by simp) x).hasDerivAt
    rw [hd1, h2.deriv]
    have h1 := hM x (Ioo_subset_Icc_self hx)
    rw [Real.norm_eq_abs] at h1
    linarith [(abs_le.1 h1).1]
  have hend : ∀ x, |x| = ξ → c < h x := by
    intro x hx
    have h1 : c < K ^ 2 * ξ ^ 2 := by rwa [← div_lt_iff₀ (by positivity)]
    have h2 : x ^ 2 = ξ ^ 2 := by rw [← sq_abs, hx]
    simp only [hh, hq, h2]
    linarith [sq_nonneg (f x)]
  have hzero : h 0 < c := by simpa [hh, hq] using h0
  have hcont : Continuous h := ((contDiff_const.mul (contDiff_id.pow 2)).add hqc).continuous
  obtain ⟨xm, hxm, hm⟩ := intermediate_value_Icc' (neg_nonpos.2 hξ.le) hcont.continuousOn
    (⟨hzero.le, (hend _ (by rw [abs_neg, abs_of_pos hξ])).le⟩ : c ∈ Icc (h 0) (h (-ξ)))
  obtain ⟨xp, hxp, hp⟩ := intermediate_value_Icc hξ.le hcont.continuousOn
    (⟨hzero.le, (hend _ (abs_of_pos hξ)).le⟩ : c ∈ Icc (h 0) (h ξ))
  have hm1 : -ξ < xm := lt_of_le_of_ne hxm.1 fun e => by
    rw [← e] at hm
    exact (hend _ (by rw [abs_neg, abs_of_pos hξ])).ne' hm
  have hm2 : xm < 0 := lt_of_le_of_ne hxm.2 fun e => by
    rw [e] at hm
    exact hzero.ne hm
  have hp1 : 0 < xp := lt_of_le_of_ne hxp.1 fun e => by
    rw [← e] at hp
    exact hzero.ne hp
  have hp2 : xp < ξ := lt_of_le_of_ne hxp.2 fun e => by
    rw [e] at hp
    exact (hend _ (abs_of_pos hξ)).ne' hp
  refine ⟨xm, xp, hm1, hm2, hp1, hp2, fun x hx => ?_⟩
  have hxm' : xm ∈ Icc (-ξ) ξ := ⟨hm1.le, by linarith⟩
  have hxp' : xp ∈ Icc (-ξ) ξ := ⟨by linarith, hp2.le⟩
  have hz : (0 : ℝ) ∈ Icc (-ξ) ξ := ⟨by linarith, hξ.le⟩
  have hin : x ∈ Ioo xm xp → h x < c := by
    intro hx'
    have h1 := hconv.lt_on_openSegment hxm' hxp' (by linarith)
      (by rw [openSegment_eq_Ioo (by linarith)]; exact hx')
    rwa [hm, hp, max_self] at h1
  have hgt : x < xm ∨ xp < x → c < h x := by
    rintro (hlt | hlt)
    · have h1 := hconv.lt_on_openSegment hx hz (by linarith)
        (by rw [openSegment_eq_Ioo (by linarith)]; exact (⟨hlt, hm2⟩ : xm ∈ Ioo x 0))
      rw [hm, lt_max_iff] at h1
      exact h1.resolve_right (not_lt.2 hzero.le)
    · have h1 := hconv.lt_on_openSegment hz hx (by linarith)
        (by rw [openSegment_eq_Ioo (by linarith)]; exact (⟨hp1, hlt⟩ : xp ∈ Ioo 0 x))
      rw [hp, lt_max_iff] at h1
      exact h1.resolve_left (not_lt.2 hzero.le)
  have e : (K * x) ^ 2 + f x ^ 2 = h x := by simp only [hh, hq]; ring
  rw [e]
  rcases lt_trichotomy x xm with h1 | rfl | h1
  · have := hgt (Or.inl h1)
    exact ⟨iff_of_false (by linarith) fun h' => by linarith [h'.1],
      iff_of_false (by linarith) fun h' => by linarith [h'.1]⟩
  · exact ⟨iff_of_true hm.le ⟨le_rfl, by linarith⟩,
      iff_of_false (by linarith) fun h' => lt_irrefl _ h'.1⟩
  rcases lt_trichotomy x xp with h2 | rfl | h2
  · have := hin ⟨h1, h2⟩
    exact ⟨iff_of_true this.le ⟨h1.le, h2.le⟩, iff_of_true this ⟨h1, h2⟩⟩
  · exact ⟨iff_of_true hp.le ⟨h1.le, le_rfl⟩,
      iff_of_false (by linarith) fun h' => lt_irrefl _ h'.2⟩
  · have := hgt (Or.inr h2)
    exact ⟨iff_of_false (by linarith) fun h' => by linarith [h'.2],
      iff_of_false (by linarith) fun h' => by linarith [h'.2]⟩

namespace PlaneDiagram

variable {n : ℕ}

/-- **A short piece of a strand is a graph.**  Where the velocity of a curve through `(0, y₀)` is
not vertical, a window of parameters, as short as one half-width `w ≤ 1`, runs monotonically
across some range `|x| ≤ ξ` of the first coordinate as the graph of a smooth function. -/
theorem exists_window_strand (D : PlaneDiagram n) {i : Fin n} {s y₀ : ℝ} (h0 : D i s 0 = 0)
    (h1 : D i s 1 = y₀) (hv : deriv (D i) s 0 ≠ 0) :
    ∃ (ς w ξ : ℝ) (f : ℝ → ℝ), (ς = 1 ∨ ς = -1) ∧ 0 < w ∧ w ≤ 1 ∧ 0 < ξ ∧
      ContDiff ℝ ∞ f ∧ f 0 = y₀ ∧
      (∀ u ∈ Icc (s - w) (s + w), 0 < ς * deriv (D i) u 0 ∧ |D i u 1 - y₀| < 1 / 2 ∧
        (|D i u 0| ≤ ξ → D i u 1 = f (D i u 0))) ∧
      ∀ x, |x| ≤ ξ → ∃ u ∈ Ioo (s - w) (s + w), D i u 0 = x := by
  obtain ⟨ς, hς, hςv⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ 0 < ς * deriv (D i) s 0 := by
    rcases lt_or_gt_of_ne hv with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hc0 : Continuous fun u => deriv (D i) u 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      ((D.contDiff i).continuous_deriv (by simp))
  have hc1 : Continuous fun u => D i u 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (D.contDiff i).continuous
  have e1 : ∀ᶠ u in 𝓝 s, 0 < ς * deriv (D i) u 0 :=
    (continuous_const.mul hc0).continuousAt.eventually_const_lt hςv
  have e2 : ∀ᶠ u in 𝓝 s, |D i u 1 - y₀| < 1 / 2 :=
    ((hc1.sub continuous_const).abs.continuousAt (x := s)).eventually_lt_const (by simp [h1])
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  set w := min (ε / 2) 1 with hw
  have hw0 : 0 < w := lt_min (by positivity) one_pos
  have hwin : ∀ u ∈ Icc (s - w) (s + w), 0 < ς * deriv (D i) u 0 ∧ |D i u 1 - y₀| < 1 / 2 := by
    intro u hu
    refine hε' ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left (ε / 2) 1]
  have hmono : StrictMonoOn (fun u => ς * D i u 0) (Icc (s - w) (s + w)) :=
    strictMonoOn_sign_mul ((D.contDiff i).differentiable (by simp)) fun u hu => (hwin u hu).1
  have hs : s ∈ Icc (s - w) (s + w) := ⟨by linarith, by linarith⟩
  have hl := hmono ⟨le_rfl, by linarith⟩ hs (by linarith)
  have hr := hmono hs ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [h0, mul_zero] at hl hr
  set ξ := min (-(ς * D i (s - w) 0)) (ς * D i (s + w) 0) / 2 with hξ
  have hξ0 : 0 < ξ := half_pos (lt_min (neg_pos.2 hl) hr)
  obtain ⟨f, r', hf, hr', hfe, hreach⟩ := exists_graph_of_deriv_ne_zero (x₀ := 0) (r₁ := ξ)
    (D.contDiff i) (show s - w < s + w by linarith) hς (fun u hu => (hwin u hu).1)
    (by rw [sub_zero]; linarith [min_le_left (-(ς * D i (s - w) 0)) (ς * D i (s + w) 0)])
    (by rw [sub_zero]; linarith [min_le_right (-(ς * D i (s - w) 0)) (ς * D i (s + w) 0)])
  refine ⟨ς, w, ξ, f, hς, hw0, min_le_right _ _, hξ0, hf, ?_, fun u hu =>
    ⟨(hwin u hu).1, (hwin u hu).2, fun hx => hfe u hu (by rw [sub_zero]; linarith)⟩,
    fun x hx => hreach x (by rwa [sub_zero])⟩
  have := hfe s hs (by rw [h0, sub_zero, abs_zero]; linarith)
  rw [h0, h1] at this
  exact this.symm

/-- **Nothing else near the segment.**  If the vertical segment from `(0, -1)` to `(0, 1)` meets
the diagram only at its ends, which are passed once, at `(i, s)` and `(j, t)`, then some box about
it meets the diagram only in given windows about these two parameter points. -/
theorem exists_box_of_segment (D : PlaneDiagram n) {i j : Fin n} {s t w w' : ℝ} (hw : 0 < w)
    (hw' : 0 < w') (hs : D i s = !₂[0, -1]) (ht : D j t = !₂[0, 1])
    (hs' : D i s ∉ D.crossings) (ht' : D j t ∉ D.crossings)
    (hoff : ∀ l v y, D l v = !₂[0, y] → y ∉ Ioo (-1 : ℝ) 1) :
    ∃ η > 0, η ≤ 1 ∧ ∀ l v, |D l v 0| ≤ η → |D l v 1| ≤ 1 + η →
      InArc i (s - w) (s + w) l v ∨ InArc j (t - w') (t + w') l v := by
  set Z : Fin n → Set ℝ := fun l => {v ∈ Icc 0 (2 * Real.pi) |
    ¬ (InArc i (s - w) (s + w) l v ∨ InArc j (t - w') (t + w') l v)}
  set G : Fin n → ℝ → ℝ := fun l v => max |D l v 0| (|D l v 1| - 1) with hG
  have hopen : ∀ (m l : Fin n) (a b : ℝ), IsOpen {v | InArc m a b l v} := by
    intro m l a b
    by_cases h : l = m
    · have e : {v | InArc m a b l v} =
          ⋃ k : ℤ, (fun v : ℝ => v + k * (2 * Real.pi)) ⁻¹' Ioo a b := by
        ext v
        simp only [InArc, h, mem_iUnion, mem_preimage, mem_ofPred_eq, true_and]
      rw [e]
      exact isOpen_iUnion fun k => isOpen_Ioo.preimage (by fun_prop)
    · have e : {v | InArc m a b l v} = ∅ := eq_empty_of_forall_notMem fun v hv => h hv.1
      rw [e]
      exact isOpen_empty
  have hK : ∀ l, IsCompact (G l '' Z l) := by
    intro l
    refine (isCompact_Icc.inter_right ((hopen _ l _ _).union (hopen _ l _ _)).isClosed_compl).image
      ?_
    have h0 : Continuous fun v => D l v 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (D.contDiff l).continuous
    have h1 : Continuous fun v => D l v 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (D.contDiff l).continuous
    exact h0.abs.max (h1.abs.sub continuous_const)
  have hz : (0 : ℝ) ∉ ⋃ l, G l '' Z l := by
    rintro hmem
    obtain ⟨l, v, ⟨-, hv⟩, hv0⟩ := mem_iUnion.1 hmem
    have h1 : |D l v 0| ≤ 0 := (le_max_left _ _).trans hv0.le
    have h2 : |D l v 1| ≤ 1 := sub_nonpos.1 ((le_max_right _ _).trans hv0.le)
    have e : D l v = !₂[0, D l v 1] := by
      ext k
      fin_cases k
      · simpa using h1
      · simp
    have hpass : ∀ {m : Fin n} {τ : ℝ}, D m τ ∉ D.crossings → D l v = D m τ →
        ∀ {d : ℝ}, 0 < d → InArc m (τ - d) (τ + d) l v := by
      intro m τ hm heq d hd
      obtain ⟨rfl, k, hk⟩ : SameParam l m v τ := by
        by_contra hne
        exact hm ⟨l, m, v, τ, heq, rfl, hne⟩
      refine ⟨rfl, -k, ?_⟩
      push_cast
      constructor <;> linarith
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    rcases h3.eq_or_lt with h3 | h3
    · exact hv (Or.inl (hpass hs' (by rw [e, hs, ← h3]) hw))
    rcases h4.eq_or_lt with h4 | h4
    · exact hv (Or.inr (hpass ht' (by rw [e, ht, h4]) hw'))
    exact hoff l v _ e ⟨h3, h4⟩
  obtain ⟨ε, hε, hεb⟩ :=
    Metric.isOpen_iff.1 (isCompact_iUnion hK).isClosed.isOpen_compl 0 hz
  have hε1 : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  refine ⟨min (ε / 2) 1, hε1, min_le_right _ _, fun l v h0 h1 => ?_⟩
  by_contra hv
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v + k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 v, ?_⟩
    have h := toIcoMod_mem_Ico Real.two_pi_pos 0 v
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]
    exact Ico_subset_Icc_self h
  have hper : ∀ {m : Fin n} {a b : ℝ}, InArc m a b l (v + k * (2 * Real.pi)) → InArc m a b l v := by
    rintro m a b ⟨h, k', hk'⟩
    refine ⟨h, k + k', ?_⟩
    push_cast
    rwa [add_mul, ← add_assoc]
  have hmem : G l (v + k * (2 * Real.pi)) ∈ ⋃ l, G l '' Z l :=
    mem_iUnion.2 ⟨l, _, ⟨hk, fun h => hv (h.imp hper hper)⟩, rfl⟩
  refine hεb ?_ hmem
  have e : D l (v + k * (2 * Real.pi)) = D l v := (D.periodic l).int_mul k v
  simp only [hG, e]
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_lt_of_le (neg_lt_zero.2 hε) ((abs_nonneg _).trans (le_max_left _ _)),
    max_lt (by linarith [min_le_left (ε / 2) 1]) (by linarith [min_le_left (ε / 2) 1])⟩

/-- The parameters of a window at which a strictly monotone first coordinate lies in an interval
about `0` form an interval, over which it takes all values of the interval. -/
theorem exists_arc_of_interval (D : PlaneDiagram n) {i : Fin n} {s w ς xm xp ξ : ℝ} (hw : 0 < w)
    (hς : ς = 1 ∨ ς = -1) (h0 : D i s 0 = 0)
    (hd : ∀ u ∈ Icc (s - w) (s + w), 0 < ς * deriv (D i) u 0)
    (hreach : ∀ x, |x| ≤ ξ → ∃ u ∈ Ioo (s - w) (s + w), D i u 0 = x)
    (hm : -ξ < xm) (hm0 : xm < 0) (hp0 : 0 < xp) (hp : xp < ξ) :
    ∃ a b, s ∈ Ioo a b ∧ s - w < a ∧ b < s + w ∧
      (∀ u ∈ Icc (s - w) (s + w), (D i u 0 ∈ Icc xm xp ↔ u ∈ Icc a b) ∧
        (D i u 0 ∈ Ioo xm xp ↔ u ∈ Ioo a b)) ∧
      ∀ x ∈ Ioo xm xp, ∃ u ∈ Ioo a b, D i u 0 = x := by
  have hmono : StrictMonoOn (fun u => ς * D i u 0) (Icc (s - w) (s + w)) :=
    strictMonoOn_sign_mul ((D.contDiff i).differentiable (by simp)) hd
  have hsmem : s ∈ Icc (s - w) (s + w) := ⟨by linarith, by linarith⟩
  obtain ⟨lo, hi, hlo, hhi, hlo', hhi', hiff⟩ : ∃ lo hi : ℝ, lo < 0 ∧ 0 < hi ∧ |ς * lo| ≤ ξ ∧
      |ς * hi| ≤ ξ ∧ ∀ x, (x ∈ Icc xm xp ↔ ς * x ∈ Icc lo hi) ∧
        (x ∈ Ioo xm xp ↔ ς * x ∈ Ioo lo hi) := by
    rcases hς with rfl | rfl
    · exact ⟨xm, xp, hm0, hp0, by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith, fun x => by simp⟩
    · refine ⟨-xp, -xm, by linarith, by linarith, by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith, fun x => ?_⟩
      constructor <;> constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  obtain ⟨a, ha, hxa⟩ := hreach _ hlo'
  obtain ⟨b, hb, hxb⟩ := hreach _ hhi'
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have ea : ς * D i a 0 = lo := by rw [hxa, ← mul_assoc, hςς, one_mul]
  have eb : ς * D i b 0 = hi := by rw [hxb, ← mul_assoc, hςς, one_mul]
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  have hwin : ∀ u ∈ Icc (s - w) (s + w), (D i u 0 ∈ Icc xm xp ↔ u ∈ Icc a b) ∧
      (D i u 0 ∈ Ioo xm xp ↔ u ∈ Ioo a b) := by
    intro u hu
    rw [(hiff _).1, (hiff _).2, ← ea, ← eb]
    simp only [mem_Icc, mem_Ioo]
    exact ⟨and_congr (hmono.le_iff_le ha' hu) (hmono.le_iff_le hu hb'),
      and_congr (hmono.lt_iff_lt ha' hu) (hmono.lt_iff_lt hu hb')⟩
  refine ⟨a, b, ((hwin s hsmem).2).1 (by rw [h0]; exact ⟨hm0, hp0⟩), ha.1, hb.2, hwin,
    fun x hx => ?_⟩
  obtain ⟨u, hu, hux⟩ := hreach x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨u, (hwin u (Ioo_subset_Icc_self hu)).2.1 (by rw [hux]; exact hx), hux⟩

/-- In a window in which a strand is the graph of `f` over `|x| ≤ ξ`, let the parameters `[a, b]`
be those at which the first coordinate lies in `[xm, xp]`, where `(K x) ^ 2 + f x ^ 2 ≤ r ^ 2`.
Then they are those at which the strand, its first coordinate stretched by the factor `K`, is in
the closed disc of radius `r`; likewise for the open intervals and the open disc. -/
theorem stretched_window_iff (D : PlaneDiagram n) {i : Fin n} {s w ξ K r a b xm xp : ℝ} {f : ℝ → ℝ}
    (hK : 0 < K) (hr : 0 ≤ r) (hKξ : r < K * ξ) (hm : -ξ < xm) (hp : xp < ξ)
    (hgr : ∀ u ∈ Icc (s - w) (s + w), |D i u 0| ≤ ξ → D i u 1 = f (D i u 0))
    (hI : ∀ x ∈ Icc (-ξ) ξ, ((K * x) ^ 2 + f x ^ 2 ≤ r ^ 2 ↔ x ∈ Icc xm xp) ∧
      ((K * x) ^ 2 + f x ^ 2 < r ^ 2 ↔ x ∈ Ioo xm xp))
    (harc : ∀ u ∈ Icc (s - w) (s + w), (D i u 0 ∈ Icc xm xp ↔ u ∈ Icc a b) ∧
      (D i u 0 ∈ Ioo xm xp ↔ u ∈ Ioo a b)) :
    ∀ u ∈ Icc (s - w) (s + w),
      ((K * D i u 0) ^ 2 + D i u 1 ^ 2 ≤ r ^ 2 ↔ u ∈ Icc a b) ∧
        ((K * D i u 0) ^ 2 + D i u 1 ^ 2 < r ^ 2 ↔ u ∈ Ioo a b) := by
  intro u hu
  rw [← (harc u hu).1, ← (harc u hu).2]
  by_cases hx : |D i u 0| ≤ ξ
  · rw [hgr u hu hx]
    exact hI _ (abs_le.1 hx)
  · have h1 : r ^ 2 < (K * D i u 0) ^ 2 := by
      rw [← sq_abs (K * D i u 0), abs_mul, abs_of_pos hK]
      exact pow_lt_pow_left₀ (hKξ.trans_le (mul_le_mul_of_nonneg_left (not_le.1 hx).le hK.le)) hr
        two_ne_zero
    have h2 : D i u 0 ∉ Icc xm xp := fun h =>
      hx (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
    have h3 := sq_nonneg (D i u 1)
    exact ⟨iff_of_false (by linarith) h2,
      iff_of_false (by linarith) fun h => h2 (Ioo_subset_Icc_self h)⟩

/-- If a box contains of the diagram only windows in which the stretched strands meet the disc of
radius `r` in the arcs `[a, b]` and `[a', b']`, then the stretched diagram meets the disc in
these two arcs. -/
theorem meetsDisc_of_windows (D D₁ : PlaneDiagram n) {i j : Fin n}
    {s t w w' η K r a b a' b' : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (hrη : r ≤ 1 + η) (hKη : r ≤ K * η)
    (hx : ∀ l v, D₁ l v 0 = K * D l v 0) (hy : ∀ l v, D₁ l v 1 = D l v 1)
    (hbox : ∀ l v, |D l v 0| ≤ η → |D l v 1| ≤ 1 + η →
      InArc i (s - w) (s + w) l v ∨ InArc j (t - w') (t + w') l v)
    (hsub : Icc a b ⊆ Icc (s - w) (s + w)) (hsub' : Icc a' b' ⊆ Icc (t - w') (t + w'))
    (hi : ∀ u ∈ Icc (s - w) (s + w),
      ((K * D i u 0) ^ 2 + D i u 1 ^ 2 ≤ r ^ 2 ↔ u ∈ Icc a b) ∧
        ((K * D i u 0) ^ 2 + D i u 1 ^ 2 < r ^ 2 ↔ u ∈ Ioo a b))
    (hj : ∀ u ∈ Icc (t - w') (t + w'),
      ((K * D j u 0) ^ 2 + D j u 1 ^ 2 ≤ r ^ 2 ↔ u ∈ Icc a' b') ∧
        ((K * D j u 0) ^ 2 + D j u 1 ^ 2 < r ^ 2 ↔ u ∈ Ioo a' b')) :
    D₁.MeetsDisc 0 r (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      fun k u => InArc i a b k u ∨ InArc j a' b' k u := by
  have hper : ∀ l v (k : ℤ), D l (v + k * (2 * Real.pi)) = D l v := fun l v k =>
    (D.periodic l).int_mul k v
  have hwin : ∀ l v, (K * D l v 0) ^ 2 + D l v 1 ^ 2 ≤ r ^ 2 →
      InArc i (s - w) (s + w) l v ∨ InArc j (t - w') (t + w') l v := by
    intro l v h
    have h0 : |K * D l v 0| ≤ r := abs_le_of_sq_le_sq (by linarith [sq_nonneg (D l v 1)]) hr
    rw [abs_mul, abs_of_pos hK] at h0
    exact hbox l v (le_of_mul_le_mul_left (h0.trans hKη) hK)
      ((abs_le_of_sq_le_sq (by linarith [sq_nonneg (K * D l v 0)]) hr).trans hrη)
  refine ⟨fun l v => ?_, fun l v => ?_⟩
  · rw [(mem_ball_zero_iff_sq hr _).1, hx, hy]
    constructor
    · intro h
      rcases hwin l v h with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩ <;> rw [← hper l v k] at h
      · exact Or.inl ⟨rfl, k, (hi _ (Ioo_subset_Icc_self hk)).1.1 h⟩
      · exact Or.inr ⟨rfl, k, (hj _ (Ioo_subset_Icc_self hk)).1.1 h⟩
    · rintro (⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩) <;> rw [← hper l v k]
      exacts [(hi _ (hsub hk)).1.2 hk, (hj _ (hsub' hk)).1.2 hk]
  · rw [(mem_ball_zero_iff_sq hr _).2, hx, hy]
    constructor
    · intro h
      rcases hwin l v h.le with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩ <;> rw [← hper l v k] at h
      · exact Or.inl ⟨rfl, k, (hi _ (Ioo_subset_Icc_self hk)).2.1 h⟩
      · exact Or.inr ⟨rfl, k, (hj _ (Ioo_subset_Icc_self hk)).2.1 h⟩
    · rintro (⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩) <;> rw [← hper l v k]
      exacts [(hi _ (hsub (Ioo_subset_Icc_self hk))).2.2 hk,
        (hj _ (hsub' (Ioo_subset_Icc_self hk))).2.2 hk]

/-- A point over `|x| ≤ ρ`, between two nearly horizontal graphs at the heights `-1` and `1` or a
little above the second, lies in the open disc of radius `1 + η`. -/
theorem mk_mem_ball_of_strip {η ρ x y c d : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hρ : ρ ^ 2 ≤ η / 2)
    (hx : |x| ≤ ρ) (hc : |c + 1| < η / 16) (hd : |d - 1| < η / 16) (h1 : c ≤ y)
    (h2 : y ≤ c + (1 + η / 8) * (d - c)) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 (1 + η) := by
  rw [(mem_ball_zero_iff_sq (by positivity) _).2]
  rw [abs_lt] at hc hd
  have hx2 : x ^ 2 ≤ η / 2 :=
    le_trans (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2) hρ
  have hy : |y| ≤ 1 + η / 2 := by
    rw [abs_le]
    constructor
    · linarith
    · have h3 : η / 8 * (d - c) ≤ η / 8 * (5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  have hy2 : y ^ 2 ≤ (1 + η / 2) ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  show x ^ 2 + y ^ 2 < (1 + η) ^ 2
  nlinarith

/-- The move along the vertical segment from `(0, -1)` to `(0, 1)`, after stretching the first
coordinate. -/
theorem exists_addsBigon_of_vertical_segment (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (hs : D i s = !₂[0, -1]) (ht : D j t = !₂[0, 1])
    (hs' : D i s ∉ D.crossings) (ht' : D j t ∉ D.crossings)
    (hoff : ∀ l v y, D l v = !₂[0, y] → y ∉ Ioo (-1 : ℝ) 1)
    (hvi : deriv (D i) s 0 ≠ 0) (hvj : deriv (D j) t 0 ≠ 0) :
    ∃ (A : ℝ) (D₂ : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r a b a' b' : ℝ) (p q : ℝ × ℝ),
      (D.moveAffine A 0 0 0).AddsBigon D₂ c r i j a b a' b' p q ∧ s ∈ Ioo a b ∧ t ∈ Ioo a' b' ∧
      (0 < planeDet (deriv (D₂ i) p.1) (deriv (D₂ j) p.2) ↔ deriv (D j) t 0 < 0) ∧
      (p.2 < q.2 ↔ (deriv (D i) s 0 < 0 ↔ deriv (D j) t 0 < 0)) := by
  have hs0 : D i s 0 = 0 := by rw [hs]; simp
  have ht0 : D j t 0 = 0 := by rw [ht]; simp
  obtain ⟨σ, w, ξ, f, hσ, hw, hw1, hξ, hf, hf0, hwi, hri⟩ :=
    D.exists_window_strand (y₀ := -1) hs0 (by rw [hs]; simp) hvi
  obtain ⟨σ', w', ξ', g, hσ', hw', hw1', hξ', hg, hg0, hwj, hrj⟩ :=
    D.exists_window_strand (y₀ := 1) ht0 (by rw [ht]; simp) hvj
  obtain ⟨η, hη, hη1, hbox⟩ := D.exists_box_of_segment hw hw' hs ht hs' ht' hoff
  set r : ℝ := 1 + η with hr
  have hr0 : 0 ≤ r := by positivity
  -- a range over which the two graphs are nearly horizontal
  have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), |f x + 1| < η / 16 :=
    ((hf.continuous.add continuous_const).abs.continuousAt (x := 0)).eventually_lt_const
      (by simp [hf0]; positivity)
  have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), |g x - 1| < η / 16 :=
    ((hg.continuous.sub continuous_const).abs.continuousAt (x := 0)).eventually_lt_const
      (by simp [hg0]; positivity)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  set ξ₀ : ℝ := min (min ξ ξ') (min η (ε / 2)) with hξ₀
  have hξ₀0 : 0 < ξ₀ := lt_min (lt_min hξ hξ') (lt_min hη (by positivity))
  have hle : ξ₀ ≤ ξ ∧ ξ₀ ≤ ξ' ∧ ξ₀ ≤ η ∧ ξ₀ ≤ ε / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hnear : ∀ x, |x| ≤ ξ₀ → |f x + 1| < η / 16 ∧ |g x - 1| < η / 16 := fun x hx =>
    hε' (by rw [Real.dist_eq, sub_zero]; linarith [hle.2.2.2])
  -- the stretch
  have hr1 : 1 < r ^ 2 := by nlinarith
  obtain ⟨K, ⟨xm, xp, hm, hm0, hp0, hp, hI⟩, ⟨xm', xp', hm', hm0', hp0', hp', hJ⟩, hKξ⟩ :=
    ((eventually_exists_sublevel_interval hf hξ₀0 (c := r ^ 2) (by rw [hf0]; linarith)).and
      ((eventually_exists_sublevel_interval hg hξ₀0 (c := r ^ 2) (by rw [hg0]; linarith)).and
        (eventually_gt_atTop (r / ξ₀)))).exists
  have hK : 0 < K := lt_of_le_of_lt (by positivity) hKξ
  obtain ⟨a, b, hsab, hawl, hbwr, harc, hxi⟩ := D.exists_arc_of_interval hw hσ hs0
    (fun u hu => (hwi u hu).1) hri (by linarith [hle.1]) hm0 hp0 (by linarith [hle.1])
  obtain ⟨a', b', htab, hawl', hbwr', harc', hxj⟩ := D.exists_arc_of_interval hw' hσ' ht0
    (fun u hu => (hwj u hu).1) hrj (by linarith [hle.2.1]) hm0' hp0' (by linarith [hle.2.1])
  set D₁ := D.moveAffine (Real.log K) 0 0 0 with hD₁
  have hx₁ : ∀ l v, D₁ l v 0 = K * D l v 0 := fun l v => by
    simp [hD₁, moveAffine_apply, affineMove_apply_zero, Real.exp_log hK]
  have hy₁ : ∀ l v, D₁ l v 1 = D l v 1 := fun l v => by
    simp [hD₁, moveAffine_apply, affineMove_apply_one]
  have hd₁ : ∀ l v, deriv (D₁ l) v 0 = K * deriv (D l) v 0 := fun l v => by
    simp [hD₁, deriv_moveAffine, affineMove_apply_zero, Real.exp_log hK]
  have hsub : Icc a b ⊆ Icc (s - w) (s + w) := Icc_subset_Icc hawl.le hbwr.le
  have hsub' : Icc a' b' ⊆ Icc (t - w') (t + w') := Icc_subset_Icc hawl'.le hbwr'.le
  have hgraph : ∀ u ∈ Icc a b, D i u 0 ∈ Icc xm xp ∧ D i u 1 = f (D i u 0) := by
    intro u hu
    have h1 := (harc u (hsub hu)).1.2 hu
    exact ⟨h1, (hwi u (hsub hu)).2.2
      (abs_le.2 ⟨by linarith [h1.1, hle.1], by linarith [h1.2, hle.1]⟩)⟩
  have hgraph' : ∀ u ∈ Icc a' b', D j u 0 ∈ Icc xm' xp' ∧ D j u 1 = g (D j u 0) := by
    intro u hu
    have h1 := (harc' u (hsub' hu)).1.2 hu
    exact ⟨h1, (hwj u (hsub' hu)).2.2
      (abs_le.2 ⟨by linarith [h1.1, hle.2.1], by linarith [h1.2, hle.2.1]⟩)⟩
  -- the disc
  have hKξ' : r < K * ξ₀ := (div_lt_iff₀ hξ₀0).1 hKξ
  have hdisc := D.meetsDisc_of_windows D₁ (i := i) (j := j) (r := r) hK hr0 le_rfl
    (hKξ'.le.trans (mul_le_mul_of_nonneg_left hle.2.2.1 hK.le)) hx₁ hy₁ hbox hsub hsub'
    (D.stretched_window_iff (f := f) hK hr0 hKξ' hm hp
      (fun u hu h => (hwi u hu).2.2 (h.trans hle.1)) hI harc)
    (D.stretched_window_iff (f := g) hK hr0 hKξ' hm' hp'
      (fun u hu h => (hwj u hu).2.2 (h.trans hle.2.1)) hJ harc')
  -- the strip that the pushed strand stays in
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ > 0, ρ ^ 2 ≤ η / 2 ∧
      ρ < K * min (min xp (-xm)) (min xp' (-xm')) := by
    have h1 : 0 < K * min (min xp (-xm)) (min xp' (-xm')) :=
      mul_pos hK (lt_min (lt_min hp0 (neg_pos.2 hm0)) (lt_min hp0' (neg_pos.2 hm0')))
    refine ⟨min (Real.sqrt (η / 2)) (K * min (min xp (-xm)) (min xp' (-xm')) / 2),
      lt_min (Real.sqrt_pos.2 (by positivity)) (half_pos h1), ?_,
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self h1)⟩
    refine le_trans (pow_le_pow_left₀ ?_ (min_le_left _ _) 2) (Real.sq_sqrt (by positivity)).le
    exact le_min (Real.sqrt_nonneg _) (half_pos h1).le
  have hbound : ∀ x, |x| ≤ ρ → |x / K| < min (min xp (-xm)) (min xp' (-xm')) := by
    intro x hx
    rw [abs_div, abs_of_pos hK, div_lt_iff₀' hK]
    exact lt_of_le_of_lt hx hρ2
  have hsmall : ∀ x, |x| ≤ ρ → x / K ∈ Ioo xm xp ∧ x / K ∈ Ioo xm' xp' := by
    intro x hx
    have h := hbound x hx
    simp only [lt_min_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [abs_lt] at h1 h2 h3 h4
    exact ⟨⟨by linarith, h1.2⟩, ⟨by linarith, h3.2⟩⟩
  obtain ⟨D₂, p, q, hadd, hsign, horder⟩ := D₁.exists_addsBigon_of_graphs (i := i) (j := j)
    (a := a) (b := b) (a' := a') (b' := b') (σ := σ) (σ' := σ') (r := r) (ρ := ρ) (δ := η / 8)
    (f := fun x => f (x / K)) (g := fun x => g (x / K))
    (hsab.1.trans hsab.2) (by linarith [Real.pi_gt_three]) hσ hσ'
    (fun u hu => by rw [hd₁, mul_left_comm]; exact mul_pos hK (hwi u (hsub hu)).1)
    (fun u hu => by rw [hd₁, mul_left_comm]; exact mul_pos hK (hwj u (hsub' hu)).1)
    (hf.comp (contDiff_id.div_const K)) (hg.comp (contDiff_id.div_const K))
    (fun u hu => by rw [hy₁, hx₁, mul_div_cancel_left₀ _ hK.ne']; exact (hgraph u hu).2)
    (fun u hu => by rw [hy₁, hx₁, mul_div_cancel_left₀ _ hK.ne']; exact (hgraph' u hu).2)
    (fun u hu => by rw [hy₁]; linarith [(abs_lt.1 (hwi u (hsub hu)).2.1).2])
    (fun u hu => by rw [hy₁]; linarith [(abs_lt.1 (hwj u (hsub' hu)).2.1).1])
    hdisc hρ (by positivity)
    (fun x hx => by
      obtain ⟨u, hu, hux⟩ := hxi _ (hsmall x hx).1
      exact ⟨u, hu, by rw [hx₁, hux, mul_div_cancel₀ _ hK.ne']⟩)
    (fun x hx => by
      obtain ⟨u, hu, hux⟩ := hxj _ (hsmall x hx).2
      exact ⟨u, hu, by rw [hx₁, hux, mul_div_cancel₀ _ hK.ne']⟩)
    (fun x y hx hy1 hy2 => by
      obtain ⟨⟨hl, hu⟩, -⟩ := hsmall x hx
      obtain ⟨hfn, hgn⟩ := hnear (x / K) (abs_le.2 ⟨by linarith, by linarith⟩)
      exact mk_mem_ball_of_strip hη hη1 hρ1 hx hfn hgn hy1 hy2)
  refine ⟨Real.log K, D₂, 0, r, a, b, a', b', p, q, hadd, hsab, htab, ?_, ?_⟩
  · rw [hsign]
    have h := (hwj t ⟨by linarith, by linarith⟩).1
    rcases hσ' with rfl | rfl
    · exact iff_of_false (by norm_num) (by linarith)
    · exact iff_of_true rfl (by linarith)
  · rw [horder]
    have h := (hwi s ⟨by linarith, by linarith⟩).1
    have h' := (hwj t ⟨by linarith, by linarith⟩).1
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · exact iff_of_true rfl (iff_of_false (by linarith) (by linarith))
    · exact iff_of_false (by norm_num) fun e => absurd (e.2 (by linarith)) (by linarith)
    · exact iff_of_false (by norm_num) fun e => absurd (e.1 (by linarith)) (by linarith)
    · exact iff_of_true rfl (iff_of_true (by linarith) (by linarith))

/-- **A second move along a segment.**  Let `(i, s)` and `(j, t)` be parameter points of `D`
whose images, passed once, are joined by a segment which meets the diagram nowhere else and to
which neither velocity is parallel, and let `u` be the vector of the segment.  Then a diagram
`D₁` plane isotopic to `D`, with every marking of a code by `D` as a marking, has the `i`-th
strand near `s` pushed over the `j`-th near `t` by a second move.  The first new crossing along
the upper strand is positive exactly if the lower strand crosses the segment from right to left,
and it comes first along the lower strand exactly if both strands cross it in the same
direction. -/
theorem exists_addsBigon_of_segment {k : ℕ} (D : PlaneDiagram k) (i j : Fin k) (s t : ℝ)
    (hu : D j t - D i s ≠ 0)
    (hoff : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ l v, D l v ≠ AffineMap.lineMap (D i s) (D j t) θ)
    (hs : D i s ∉ D.crossings) (ht : D j t ∉ D.crossings)
    (hi : planeDet (D j t - D i s) (deriv (D i) s) ≠ 0)
    (hj : planeDet (D j t - D i s) (deriv (D j) t) ≠ 0) :
    ∃ (D₁ D₂ : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (r a b a' b' : ℝ) (p q : ℝ × ℝ),
      D.PlaneIsotopic D₁ ∧
      (∀ (P : PD) (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
        P.IsMarking o D comp par → P.IsMarking o D₁ comp par) ∧
      D₁.AddsBigon D₂ c r i j a b a' b' p q ∧ s ∈ Ioo a b ∧ t ∈ Ioo a' b' ∧
      D₂.crossingNumber = D.crossingNumber + 2 ∧
      (0 < planeDet (deriv (D₂ i) p.1) (deriv (D₂ j) p.2) ↔
        0 < planeDet (D j t - D i s) (deriv (D j) t)) ∧
      (p.2 < q.2 ↔ (0 < planeDet (D j t - D i s) (deriv (D i) s) ↔
        0 < planeDet (D j t - D i s) (deriv (D j) t))) := by
  set u := D j t - D i s with hu'
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨α, hα⟩ := exists_roundCurve_eq (x := ‖u‖⁻¹ • u) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have hu0 : u 0 = ‖u‖ * Real.cos α := by
    have h : ‖u‖⁻¹ * u 0 = Real.cos α :=
      (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hα).symm
    rw [← h, mul_inv_cancel_left₀ hn.ne']
  have hu1 : u 1 = ‖u‖ * Real.sin α := by
    have h : ‖u‖⁻¹ * u 1 = Real.sin α :=
      (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hα).symm
    rw [← h, mul_inv_cancel_left₀ hn.ne']
  set θ := Real.pi / 2 - α with hθ
  set A := Real.log (2 / ‖u‖) with hA
  have hlin : affineMove A A θ 0 u = !₂[0, 2] := by
    have hc := Real.sin_sq_add_cos_sq α
    have e : Real.exp A * ‖u‖ = 2 := by
      rw [hA, Real.exp_log (by positivity), div_mul_cancel₀ _ hn.ne']
    ext l
    fin_cases l <;>
      simp [affineMove, hu0, hu1, hθ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    · ring
    · linear_combination e + Real.exp A * ‖u‖ * hc
  set m := (2 : ℝ)⁻¹ • (D i s + D j t) with hm
  set D₀ := D.moveAffine A A θ (-affineMove A A θ 0 m) with hD₀
  have hD₀e : ∀ l v, D₀ l v = affineMove A A θ 0 (D l v - m) := fun l v => by
    rw [hD₀, moveAffine_apply, ← affineMove_sub A A θ (-affineMove A A θ 0 m)]
    ext l'
    fin_cases l' <;> simp [affineMove]
  have hhalf : ∀ ε : ℝ, affineMove A A θ 0 (ε • u) = !₂[0, 2 * ε] := fun ε => by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hlin
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hlin
    simp [affineMove] at h0 h1
    ext l
    fin_cases l <;> simp [affineMove]
    · linear_combination ε * h0
    · linear_combination ε * h1
  have hend : D₀ i s = !₂[0, -1] ∧ D₀ j t = !₂[0, 1] := by
    have e1 : D i s - m = (-(1 / 2) : ℝ) • u := by rw [hm, hu']; module
    have e2 : D j t - m = (1 / 2 : ℝ) • u := by rw [hm, hu']; module
    constructor
    · rw [hD₀e, e1, hhalf]
      norm_num
    · rw [hD₀e, e2, hhalf]
      norm_num
  have hoff₀ : ∀ l v y, D₀ l v = !₂[0, y] → y ∉ Ioo (-1 : ℝ) 1 := by
    intro l v y hy hyI
    refine hoff ((y + 1) / 2) ⟨by linarith [hyI.1], by linarith [hyI.2]⟩ l v ?_
    refine (affineMoveDiffeo A A θ (-affineMove A A θ 0 m)).injective ?_
    show D₀ l v = affineMove A A θ (-affineMove A A θ 0 m) (AffineMap.lineMap _ _ _)
    rw [affineMove_lineMap, hy]
    show _ = AffineMap.lineMap (D₀ i s) (D₀ j t) _
    rw [hend.1, hend.2, AffineMap.lineMap_apply_module]
    ext l'
    fin_cases l' <;> simp
    ring
  have hdet : ∀ l v, (0 < planeDet u (deriv (D l) v) ↔ deriv (D₀ l) v 0 < 0) ∧
      (planeDet u (deriv (D l) v) ≠ 0 → deriv (D₀ l) v 0 ≠ 0) := by
    intro l v
    have e := planeDet_affineMove A A θ u (deriv (D l) v)
    rw [hlin, ← deriv_moveAffine (c := -affineMove A A θ 0 m), ← hD₀] at e
    simp [planeDet] at e
    have hpos : 0 < Real.exp A * Real.exp A := by positivity
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h h0 => h ?_⟩
    · simp only [planeDet] at h
      nlinarith [mul_pos hpos h]
    · simp only [planeDet]
      by_contra hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hle)]
    · rw [h0, mul_zero, neg_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hpos.ne'
  obtain ⟨B, D₂, c, r, a, b, a', b', p, q, hadd, hsab, htab, hsign, horder⟩ :=
    D₀.exists_addsBigon_of_vertical_segment hend.1 hend.2
      (fun h => hs ((D.moveAffine_mem_crossings_iff A A θ _ _).1 h))
      (fun h => ht ((D.moveAffine_mem_crossings_iff A A θ _ _).1 h))
      hoff₀ ((hdet i s).2 hi) ((hdet j t).2 hj)
  have hiso : D.PlaneIsotopic (D₀.moveAffine B 0 0 0) :=
    (D.planeIsotopic_moveAffine A A θ _).trans (D₀.planeIsotopic_moveAffine B 0 0 0)
  refine ⟨D₀.moveAffine B 0 0 0, D₂, c, r, a, b, a', b', p, q, hiso,
    fun P o comp par h => (h.moveAffine A A θ _).moveAffine B 0 0 0, hadd, hsab, htab, ?_, ?_, ?_⟩
  · rw [hadd.crossingNumber_eq, ← hiso.crossingNumber_eq]
  · rw [hsign, (hdet j t).1]
  · rw [horder, (hdet i s).1, (hdet j t).1]

end PlaneDiagram

end Diagram
