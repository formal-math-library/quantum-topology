/-
The regions of a picture and the flows on its arcs.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Regions
import Canon.Lemmas.BarNatan.ArcDrawing.StrandComponents
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.StrandArc
import Canon.Lemmas.Jordan.TwoPieces

/-!
# Flows on the arcs of a picture

Let an integer flow run through the arcs of a picture of a planar arc diagram so that no hole is a
source. Then there is a locally constant function on the disc without the holes and the strands that
jumps by the flow at each arc, with the larger values on one side of the arc from end to end. The
function is a winding number: for an arc from `a` to `b` there is a continuous logarithm of
`(a - w) / (b - w)` off the arc, and the sum of these logarithms, with the flow as multiplicities,
is compared with the sum of the logarithms of `a - w` in the circles of the marked points `a`. Both
jump at a marked point by half a turn, in opposite directions.

## Main results

* `RefinedNotions.ArcPicture.exists_flowPotential`.
-/

open Set Metric Filter BarNatan ArcDiagram Underlying Jordan
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- A logarithm of `(a - b) / (c - b)` off a set `K` is followed along arcs about `a` which miss
`K` and in the limit are half circles. -/
theorem tendsto_log_sub_log {K : Set ℂ} {a c v : ℂ} {Λ : ℂ → ℂ} {r φ : ℝ → ℝ} (hac : c ≠ a)
    (hv : v ≠ 0) (hΛ : ContinuousOn Λ Kᶜ)
    (hexp : ∀ b ∉ K, Complex.exp (Λ b) = (a - b) / (c - b))
    (hr : ∀ᶠ ε in 𝓝[>] 0, 0 < r ε) (hr0 : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 (Real.pi / 2)))
    (hK : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (-φ ε) (φ ε),
      a - v * (r ε * Complex.exp (t * Complex.I)) ∉ K) :
    Tendsto (fun ε => Λ (a - v * (r ε * Complex.exp (φ ε * Complex.I))) -
      Λ (a - v * (r ε * Complex.exp (-φ ε * Complex.I)))) (𝓝[>] 0) (𝓝 (Real.pi * Complex.I)) := by
  set ψ : ℂ → ℂ := fun b => Complex.log ((c - a) / (c - b)) with hψ
  have hca : c - a ≠ 0 := sub_ne_zero.2 hac
  have hψc : ∀ᶠ b in 𝓝 a, (c - a) / (c - b) ∈ Complex.slitPlane ∧ c - b ≠ 0 := by
    have h1 : ContinuousAt (fun b => (c - a) / (c - b)) a :=
      continuousAt_const.div (by fun_prop) hca
    refine (h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)).and
      ((continuous_const.sub continuous_id).continuousAt.eventually_ne hca)
    rw [div_self hca]
    exact Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hψc
  have hdist (ε t : ℝ) (h : 0 < r ε) :
      dist (a - v * (r ε * Complex.exp (t * Complex.I))) a = ‖v‖ * r ε := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
  have hsmall : ∀ᶠ ε in 𝓝[>] 0, ‖v‖ * r ε < δ := by
    have h1 := hr0.const_mul ‖v‖
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  have hpos : ∀ᶠ ε in 𝓝[>] 0, 0 < φ ε := hφ.eventually (lt_mem_nhds Real.pi_div_two_pos)
  have key : ∀ᶠ ε in 𝓝[>] 0, 2 * φ ε * Complex.I +
      (ψ (a - v * (r ε * Complex.exp (φ ε * Complex.I))) -
        ψ (a - v * (r ε * Complex.exp (-φ ε * Complex.I)))) =
      Λ (a - v * (r ε * Complex.exp (φ ε * Complex.I))) -
        Λ (a - v * (r ε * Complex.exp (-φ ε * Complex.I))) := by
    filter_upwards [hr, hsmall, hpos, hK] with ε h1 h2 h3 h4
    set b : ℝ → ℂ := fun t => a - v * (r ε * Complex.exp (t * Complex.I)) with hb
    have hbc : Continuous b := by fun_prop
    have hbψ (t) : (c - a) / (c - b t) ∈ Complex.slitPlane ∧ c - b t ≠ 0 :=
      hball (by rw [hdist ε t h1]; exact h2)
    have hc1 : ContinuousOn (fun t : ℝ => Λ (b t) - t * Complex.I - ψ (b t))
        (Icc (-φ ε) (φ ε)) := by
      refine ((hΛ.comp hbc.continuousOn h4).sub (by fun_prop)).sub ?_
      refine ContinuousOn.clog (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => (hbψ t).2)
        fun t _ => (hbψ t).1
    have he (t) (ht : t ∈ Icc (-φ ε) (φ ε)) :
        Complex.exp (Λ (b t) - t * Complex.I - ψ (b t)) = v * r ε / (c - a) := by
      have h5 := (hbψ t).2
      have h6 := Complex.exp_ne_zero (t * Complex.I)
      have h7 : a - b t = v * (r ε * Complex.exp (t * Complex.I)) := sub_sub_cancel _ _
      rw [Complex.exp_sub, Complex.exp_sub, hexp (b t) (h4 t ht), hψ,
        Complex.exp_log (div_ne_zero hca h5), h7]
      generalize b t = B at h5
      field_simp
    have hφm : φ ε ∈ Icc (-φ ε) (φ ε) := ⟨by linarith, le_rfl⟩
    have hφm' : -φ ε ∈ Icc (-φ ε) (φ ε) := ⟨le_rfl, by linarith⟩
    obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq isPreconnected_Icc hc1
      (continuousOn_const (c := Λ (b (φ ε)) - φ ε * Complex.I - ψ (b (φ ε))))
      (fun t ht => (he t ht).trans (he _ hφm).symm) hφm
    have h8 := (hn _ hφm).symm
    rw [add_eq_left] at h8
    have h9 := hn _ hφm'
    rw [h8, add_zero] at h9
    have h10 : b (-φ ε) = a - v * (r ε * Complex.exp (-φ ε * Complex.I)) := by simp [hb]
    rw [h10] at h9
    push_cast at h9
    linear_combination h9
  have hlim (σ : ℝ) : Tendsto (fun ε => ψ (a - v * (r ε * Complex.exp ((σ * φ ε : ℝ) * Complex.I))))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt ψ a := by
      refine ContinuousAt.clog (continuousAt_const.div (by fun_prop) hca) ?_
      rw [div_self hca]
      exact Complex.one_mem_slitPlane
    have h2 : ψ a = 0 := by simp [hψ]
    rw [← h2]
    refine h1.tendsto.comp (tendsto_iff_dist_tendsto_zero.2 ?_)
    have h3 := hr0.const_mul ‖v‖
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hr] with ε h4
    exact (hdist ε _ h4).symm
  refine Tendsto.congr' key ?_
  have h1 : Tendsto (fun ε => 2 * (φ ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (Real.pi * Complex.I)) := by
    have h2 : Tendsto (fun ε => ((2 * φ ε : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (((2 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (hφ.const_mul 2)).mul_const _
    simpa [mul_div_cancel₀] using h2
  simpa using h1.add ((hlim 1).sub (hlim (-1)))

/-- A chord of the unit circle from the point `1`, as a multiple of a unit vector. -/
theorem one_sub_exp_mul_I (δ : ℝ) : 1 - Complex.exp (δ * Complex.I) =
    -(2 * Real.sin (δ / 2) : ℝ) * Complex.exp ((Real.pi / 2 + δ / 2 : ℝ) * Complex.I) := by
  have h1 : Complex.exp (δ * Complex.I) =
      Complex.exp ((δ / 2 : ℝ) * Complex.I) * Complex.exp ((δ / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp ((Real.pi / 2 + δ / 2 : ℝ) * Complex.I) =
      Complex.I * Complex.exp ((δ / 2 : ℝ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h3 : ((Real.cos (δ / 2) : ℝ) : ℂ) ^ 2 + (Real.sin (δ / 2) : ℝ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  push_cast
  push_cast at h3
  linear_combination -h3 + (2 - 1) * Complex.sin (δ / 2) ^ 2 * Complex.I_sq

/-- The argument of `1 - b` jumps by `-π` when `b` passes through the point `1` of the unit
circle. -/
theorem log_one_sub_exp_sub {ε : ℝ} (hε : ε ∈ Ioo 0 Real.pi) :
    Complex.log (1 - Complex.exp (ε * Complex.I)) -
      Complex.log (1 - Complex.exp ((-ε : ℝ) * Complex.I)) = (ε - Real.pi : ℝ) * Complex.I := by
  have h0 : 0 < 2 * Real.sin (ε / 2) := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos]))
  have h1 : 1 - Complex.exp (ε * Complex.I) = (2 * Real.sin (ε / 2) : ℝ) *
      Complex.exp ((ε / 2 - Real.pi / 2 : ℝ) * Complex.I) := by
    rw [one_sub_exp_mul_I, show Real.pi / 2 + ε / 2 = (ε / 2 - Real.pi / 2) + Real.pi by ring,
      Complex.ofReal_add _ Real.pi, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h2 : 1 - Complex.exp ((-ε : ℝ) * Complex.I) = (2 * Real.sin (ε / 2) : ℝ) *
      Complex.exp ((Real.pi / 2 - ε / 2 : ℝ) * Complex.I) := by
    rw [one_sub_exp_mul_I, neg_div, Real.sin_neg, ← sub_eq_add_neg]
    push_cast
    ring
  have h3 (θ : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
      Complex.log (Complex.exp (θ * Complex.I)) = θ * Complex.I :=
    Complex.log_exp (by simpa using hθ.1) (by simpa using hθ.2)
  rw [h1, h2, Complex.log_ofReal_mul h0 (Complex.exp_ne_zero _),
    Complex.log_ofReal_mul h0 (Complex.exp_ne_zero _),
    h3 _ ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩,
    h3 _ ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1, Real.pi_pos]⟩]
  push_cast
  ring

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The centre of the circle on which a marked point lies. -/
def circleCenter : ArcEnd (Fin d) ks k → ℂ :=
  Sum.elim (fun _ => 0) fun x => P.center x.1

/-- The sign of a circle: the strands lie inside the unit circle and outside the others. -/
def circleSign : ArcEnd (Fin d) ks k → ℝ :=
  Sum.elim (fun _ => -1) fun _ => 1

/-- The points next to a marked point, in the circle of the marked point. -/
theorem nextTo_eq (ε : ℝ) (x : ArcEnd (Fin d) ks k) : P.nextTo ε x =
    P.circleCenter x + (P.point x - P.circleCenter x) *
      Complex.exp ((-(circleSign x * ε) : ℝ) * Complex.I) := by
  rcases x with j | ⟨i, j⟩
  · simp [nextTo, circleCenter, circleSign, point]
  · simp [nextTo, circleCenter, circleSign, point, hole, mul_assoc]

/-- The circles are not points. -/
theorem point_ne_circleCenter (x : ArcEnd (Fin d) ks k) : P.point x - P.circleCenter x ≠ 0 := by
  rcases x with j | ⟨i, j⟩
  · have := P.norm_mark j
    simpa [circleCenter, point] using norm_ne_zero_iff.1 (this ▸ one_ne_zero)
  · have : markedPoint (ks i) j ≠ 0 := norm_ne_zero_iff.1 (norm_markedPoint j ▸ one_ne_zero)
    simp [circleCenter, point, hole, P.axis_ne_zero, this]

/-- The strands and the regions lie on one side of each circle. -/
theorem circleSign_mul_nonneg {b : ℂ} (hb : b ∈ P.field ∪ P.strands) (x : ArcEnd (Fin d) ks k) :
    0 ≤ circleSign x * (‖b - P.circleCenter x‖ - ‖P.point x - P.circleCenter x‖) := by
  rw [field_union_strands] at hb
  rcases x with j | ⟨i, j⟩
  · have := P.norm_mark j
    have h1 := mem_closedBall_zero_iff.1 hb.1
    simp only [circleSign, circleCenter, point, Sum.elim_inl, sub_zero]
    linarith
  · have h1 : 2 ≤ ‖P.coord i b‖ := by
      by_contra! h
      exact hb.2 (mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2 h, P.hole_coord i b⟩)
    have h2 : ‖b - P.center i‖ = ‖P.axis i‖ * ‖P.coord i b‖ := P.norm_sub_center i b
    simp only [circleSign, circleCenter, point, Sum.elim_inr, hole, add_sub_cancel_left, norm_mul,
      norm_markedPoint, h2, one_mul, mul_one, RCLike.norm_ofNat]
    nlinarith [norm_nonneg (P.axis i)]

/-- The sign is `-1` or `1`. -/
theorem circleSign_eq (x : ArcEnd (Fin d) ks k) : circleSign x = -1 ∨ circleSign x = 1 := by
  rcases x with j | ⟨i, j⟩
  exacts [Or.inl rfl, Or.inr rfl]

/-- The points next to a marked point, from the marked point. -/
theorem nextTo_eq_sub (ε : ℝ) (x : ArcEnd (Fin d) ks k) : P.nextTo ε x =
    P.point x - circleSign x * (P.point x - P.circleCenter x) * ((2 * Real.sin (ε / 2) : ℝ) *
      Complex.exp ((Real.pi / 2 - circleSign x * ε / 2 : ℝ) * Complex.I)) := by
  have h := one_sub_exp_mul_I (-(circleSign x * ε))
  rw [P.nextTo_eq]
  rcases circleSign_eq x with h1 | h1 <;> rw [h1] at h ⊢
  · rw [show -(-1 * ε) / 2 = ε / 2 by ring] at h
    rw [show Real.pi / 2 - -1 * ε / 2 = Real.pi / 2 + ε / 2 by ring]
    push_cast at h ⊢
    linear_combination -(P.point x - P.circleCenter x) * h
  · rw [show -(1 * ε) / 2 = -(ε / 2) by ring, Real.sin_neg] at h
    rw [show Real.pi / 2 - 1 * ε / 2 = Real.pi / 2 + -(ε / 2) by ring]
    push_cast at h ⊢
    linear_combination -(P.point x - P.circleCenter x) * h

/-- The points next to a marked point on the other side. -/
theorem nextTo_neg_eq_sub (ε : ℝ) (x : ArcEnd (Fin d) ks k) : P.nextTo (-ε) x =
    P.point x - circleSign x * (P.point x - P.circleCenter x) * ((2 * Real.sin (ε / 2) : ℝ) *
      Complex.exp (-(Real.pi / 2 - circleSign x * ε / 2 : ℝ) * Complex.I)) := by
  rw [P.nextTo_eq_sub, neg_div, Real.sin_neg, show Real.pi / 2 - circleSign x * -ε / 2 =
    Real.pi + -(Real.pi / 2 - circleSign x * ε / 2) by ring, Complex.ofReal_add, add_mul,
    Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring_nf

/-- The marked point `x` can be avoided on the other side of its circle, where there are no
strands. -/
theorem eventually_arc_notMem (x : ArcEnd (Fin d) ks k) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ t ∈ Icc (-(Real.pi / 2 - circleSign x * ε / 2)) (Real.pi / 2 - circleSign x * ε / 2),
      P.point x - circleSign x * (P.point x - P.circleCenter x) *
        ((2 * Real.sin (ε / 2) : ℝ) * Complex.exp (t * Complex.I)) ∉ P.strands := by
  obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
  filter_upwards [hε, Ioo_mem_nhdsGT Real.pi_pos] with ε h1 h2 t ht h3
  set σ := circleSign x with hσ
  set φ := Real.pi / 2 - σ * ε / 2 with hφ
  set r := 2 * Real.sin (ε / 2) with hr
  have hr0 : 0 < r := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1])
    (by linarith [h2.2, Real.pi_pos]))
  have hσ2 : σ * σ = 1 := by rcases circleSign_eq x with h | h <;> rw [hσ, h] <;> norm_num
  have hφ0 : 0 ≤ φ ∧ φ ≤ Real.pi := by
    rcases circleSign_eq x with h | h <;> rw [hφ, hσ, h] <;> constructor <;>
      linarith [h2.1, h2.2, Real.pi_pos]
  have hcos : Real.cos φ = σ * r / 2 := by
    rcases circleSign_eq x with h | h <;> rw [hφ, hσ, h, hr]
    · rw [show Real.pi / 2 - -1 * ε / 2 = ε / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      ring
    · rw [show Real.pi / 2 - 1 * ε / 2 = Real.pi / 2 - ε / 2 by ring, Real.cos_pi_div_two_sub]
      ring
  have h4 := P.circleSign_mul_nonneg (Or.inr h3) x
  set v := P.point x - P.circleCenter x with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (P.point_ne_circleCenter x)
  rw [show P.point x - σ * v * (r * Complex.exp (t * Complex.I)) - P.circleCenter x =
    v * (1 - (σ * r : ℝ) * Complex.exp (t * Complex.I)) by rw [hv]; push_cast; ring, norm_mul,
    ← hσ] at h4
  have h5 : ‖1 - (σ * r : ℝ) * Complex.exp (t * Complex.I)‖ ^ 2 =
      1 - 2 * (σ * r) * Real.cos t + r ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (r ^ 2) * Real.cos_sq_add_sin_sq t +
      r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) * hσ2
  set n := ‖1 - (σ * r : ℝ) * Complex.exp (t * Complex.I)‖ with hn
  have h6 : 0 ≤ σ * (n - 1) := by
    by_contra! h
    nlinarith
  have h7 : Real.cos t ≤ Real.cos φ := by
    have h8 : 0 ≤ σ * (n - 1) * (n + 1) := mul_nonneg h6 (by positivity)
    have h9 : σ * (n - 1) * (n + 1) = σ * r ^ 2 - 2 * (σ * σ) * r * Real.cos t := by
      linear_combination σ * h5
    rw [h9, hσ2] at h8
    rw [hcos]
    nlinarith
  have h8 : |t| = φ := by
    refine (abs_le.2 ht).antisymm ?_
    by_contra! h
    refine h7.not_gt ?_
    rw [← Real.cos_abs t]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hφ0.2 h
  have h9 {b : ℂ} (hb : b ∈ P.field) : b ∉ P.strands := fun h => hb.2 (Or.inl h)
  rcases eq_or_eq_neg_of_abs_eq h8 with rfl | rfl
  · exact h9 (hV.subset_left h1.1) (by rwa [P.nextTo_eq_sub])
  · refine h9 (hV.subset_right h1.2) ?_
    rw [Complex.ofReal_neg] at h3
    rwa [P.nextTo_neg_eq_sub]

/-- A logarithm of `(P.point x - b) / (c - b)` off the strands jumps by `π i` at the marked point
`x`. -/
theorem tendsto_log_nextTo {K : Set ℂ} (hK : K ⊆ P.strands) {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ Kᶜ)
    {c : ℂ} {x : ArcEnd (Fin d) ks k} (hc : c ≠ P.point x)
    (hexp : ∀ b ∉ K, Complex.exp (Λ b) = (P.point x - b) / (c - b)) :
    Tendsto (fun ε => Λ (P.nextTo ε x) - Λ (P.nextTo (-ε) x)) (𝓝[>] 0)
      (𝓝 (Real.pi * Complex.I)) := by
  have hσ : (circleSign x : ℂ) ≠ 0 := by
    rcases circleSign_eq x with h | h <;> simp [h]
  simp only [P.nextTo_neg_eq_sub, P.nextTo_eq_sub _ x]
  refine tendsto_log_sub_log hc (mul_ne_zero hσ (P.point_ne_circleCenter x)) hΛ hexp ?_ ?_ ?_
    ((P.eventually_arc_notMem x).mono fun ε h t ht h1 => h t ht (hK h1))
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact mul_pos two_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos]))
  · have h : Continuous fun ε : ℝ => 2 * Real.sin (ε / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h : Continuous fun ε : ℝ => Real.pi / 2 - circleSign x * ε / 2 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A coordinate of the disc without the open holes in which the circle of the marked point `x` is
the unit circle and the marked point is `1`. -/
theorem exists_circleCoord (x : ArcEnd (Fin d) ks k) : ∃ u : ℂ → ℂ,
    ContinuousOn u (P.field ∪ P.strands) ∧ (∀ b ∈ P.field ∪ P.strands, ‖u b‖ ≤ 1 ∧
      1 - u b = (P.point x - b) / Sum.elim p (fun y => P.center y.1 - b) x ∧
      Sum.elim p (fun y => P.center y.1 - b) x ≠ 0) ∧
      ∀ ε, u (P.nextTo ε x) = Complex.exp (ε * Complex.I) := by
  rcases x with j | ⟨i, j⟩
  · have h0 : p j ≠ 0 := norm_ne_zero_iff.1 (P.norm_mark j ▸ one_ne_zero)
    refine ⟨fun b => b / p j, by fun_prop, fun b hb => ⟨?_, one_sub_div h0, h0⟩, fun ε => ?_⟩
    · have h1 := P.circleSign_mul_nonneg hb (Sum.inl j)
      simp only [circleSign, circleCenter, point, Sum.elim_inl, sub_zero, P.norm_mark] at h1
      rw [norm_div, P.norm_mark, div_one]
      linarith
    · simp [nextTo, h0]
  · set v := P.point (Sum.inr ⟨i, j⟩) - P.center i with hv
    have hv0 : v ≠ 0 := P.point_ne_circleCenter (Sum.inr ⟨i, j⟩)
    have hle {b : ℂ} (hb : b ∈ P.field ∪ P.strands) : ‖v‖ ≤ ‖b - P.center i‖ := by
      have h1 := P.circleSign_mul_nonneg hb (Sum.inr ⟨i, j⟩)
      simp only [circleSign, circleCenter, Sum.elim_inr, one_mul] at h1
      linarith
    have hne {b : ℂ} (hb : b ∈ P.field ∪ P.strands) : b - P.center i ≠ 0 :=
      norm_pos_iff.1 ((norm_pos_iff.2 hv0).trans_le (hle hb))
    refine ⟨fun b => v / (b - P.center i), continuousOn_const.div (by fun_prop) fun b => hne,
      fun b hb => ⟨?_, ?_, ?_⟩, fun ε => ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (hle hb) (norm_nonneg _)
    · have h1 := hne hb
      have h2 : P.center i - b ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
      rw [hv]
      simp only [Sum.elim_inr]
      field_simp
      ring
    · rw [← neg_ne_zero, Sum.elim_inr, neg_sub]
      exact hne hb
    · have h1 := P.nextTo_eq ε (Sum.inr ⟨i, j⟩)
      simp only [circleCenter, circleSign, Sum.elim_inr, one_mul, ← hv] at h1
      simp only [h1, add_sub_cancel_left, div_mul_cancel_left₀ hv0, Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, inv_inv]

/-- On the disc without the open holes the difference with a marked point has a logarithm up to a
factor that is the same for the marked points of one hole. It jumps by `-π i` at the marked
point. -/
theorem exists_circleLog (x : ArcEnd (Fin d) ks k) : ∃ ℓ : ℂ → ℂ,
    ContinuousOn ℓ ((P.field ∪ P.strands) \ {P.point x}) ∧
      (∀ b ∈ P.field ∪ P.strands, b ≠ P.point x → Complex.exp (ℓ b) =
        (P.point x - b) / Sum.elim p (fun y => P.center y.1 - b) x) ∧
      Tendsto (fun ε => ℓ (P.nextTo ε x) - ℓ (P.nextTo (-ε) x)) (𝓝[>] 0)
        (𝓝 (-(Real.pi * Complex.I))) := by
  obtain ⟨u, hu, hu1, hue⟩ := P.exists_circleCoord x
  have hne {b : ℂ} (hb : b ∈ P.field ∪ P.strands) (hbx : b ≠ P.point x) : 1 - u b ≠ 0 := by
    rw [(hu1 b hb).2.1]
    exact div_ne_zero (sub_ne_zero.2 hbx.symm) (hu1 b hb).2.2
  refine ⟨fun b => Complex.log (1 - u b), ContinuousOn.clog
    (continuousOn_const.sub (hu.mono sdiff_subset)) fun b hb => Or.inl ?_, fun b hb hbx => ?_, ?_⟩
  · rw [Complex.sub_re, Complex.one_re, sub_pos]
    refine ((Complex.re_le_norm _).trans (hu1 b hb.1).1).lt_of_ne fun h => hne hb.1 hb.2 ?_
    have h1 : ‖u b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hu1 b hb.1).1
    rw [Complex.sq_norm, Complex.normSq_apply, h] at h1
    exact sub_eq_zero.2 (Complex.ext h.symm (by rw [Complex.one_im]; nlinarith))
  · rw [Complex.exp_log (hne hb hbx), (hu1 b hb).2.1]
  · have h : Continuous fun ε : ℝ => ((ε - Real.pi : ℝ) : ℂ) * Complex.I := by fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_sub, Complex.ofReal_neg, neg_mul] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    rw [hue, hue, log_one_sub_exp_sub hε]

/-- The points next to a marked point tend to it. -/
theorem tendsto_nextTo (x : ArcEnd (Fin d) ks k) :
    Tendsto (fun ε => P.nextTo ε x) (𝓝 0) (𝓝 (P.point x)) := by
  have h : Continuous fun ε => P.nextTo ε x := by
    simp only [P.nextTo_eq]
    fun_prop
  simpa [P.nextTo_eq] using h.tendsto 0

variable {P} in
/-- A continuous function does not jump. -/
theorem tendsto_sub_nextTo {f : ℂ → ℂ} {S : Set ℂ} {x : ArcEnd (Fin d) ks k}
    (hf : ContinuousWithinAt f S (P.point x)) (hS : P.field ⊆ S) :
    Tendsto (fun ε => f (P.nextTo ε x) - f (P.nextTo (-ε) x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
  have h1 : Tendsto (fun ε => P.nextTo ε x) (𝓝[>] 0) (𝓝[S] P.point x) :=
    tendsto_nhdsWithin_iff.2 ⟨(P.tendsto_nextTo x).mono_left nhdsWithin_le_nhds,
      hε.mono fun ε h => hS (hV.subset_left h.1)⟩
  have h2 : Tendsto (fun ε => P.nextTo (-ε) x) (𝓝[>] 0) (𝓝[S] P.point x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(P.tendsto_nextTo x).comp ?_,
      hε.mono fun ε h => hS (hV.subset_right h.2)⟩
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using (hf.tendsto.comp h1).sub (hf.tendsto.comp h2)

variable {P} {D : ArcDiagram (Fin d) ks k}

/-- A logarithm off a strand of the quotient of the differences with its ends. It jumps at the
ends. -/
theorem IsPictureOf.exists_strandLog (hP : P.IsPictureOf D) (x : ArcEnd (Fin d) ks k) :
    ∃ Λ : ℂ → ℂ, ContinuousOn Λ (connectedComponentIn P.strands (P.point x))ᶜ ∧
      (∀ b ∉ connectedComponentIn P.strands (P.point x),
        Complex.exp (Λ b) = (P.point x - b) / (P.point (D.pair x) - b)) ∧
      ∀ y, Tendsto (fun ε => Λ (P.nextTo ε y) - Λ (P.nextTo (-ε) y)) (𝓝[>] 0)
        (𝓝 ((if x = y then Real.pi * Complex.I else 0) -
          if x = D.pair y then Real.pi * Complex.I else 0)) := by
  have hA := hP.isArc_strand x
  have hsub : connectedComponentIn P.strands (P.point x) ⊆ P.strands :=
    connectedComponentIn_subset _ _
  obtain ⟨Λ, hΛ, hexp, -⟩ := exists_continuousOn_logDiff hA.isLogTrivial hA.isCompact
    hA.isPreconnected hA.left_mem hA.right_mem
  refine ⟨Λ, hΛ, hexp, fun y => ?_⟩
  by_cases h1 : x = y
  · subst h1
    rw [if_pos rfl, if_neg (D.pair_ne x).symm, sub_zero]
    exact P.tendsto_log_nextTo hsub hΛ hA.ne.symm hexp
  rw [if_neg h1, zero_sub]
  by_cases h2 : x = D.pair y
  · rw [if_pos h2]
    subst h2
    rw [D.pair_pair] at hA hexp
    refine (P.tendsto_log_nextTo hsub (Λ := fun b => -Λ b) hΛ.neg hA.ne fun b hb => ?_).neg.congr
      fun ε => by ring
    rw [Complex.exp_neg, hexp b hb, inv_div]
  · rw [if_neg h2, neg_zero]
    have h3 : P.point y ∉ connectedComponentIn P.strands (P.point x) := fun h => by
      rcases (hP.mem_iff x y).1 h with rfl | rfl
      · exact h1 rfl
      · exact h2 (D.pair_pair x).symm
    exact tendsto_sub_nextTo (hΛ _ h3) fun b hb h => hb.2 (Or.inl (hsub h))

/-- The logarithms of the product of the numbers `q x`, with the multiplicities of a flow, that are
formed along the arcs and along the circles, differ by a multiple of `2 π i`. -/
theorem exists_int_sum_log {z s : ArcEnd (Fin d) ks k → ℤ} (hz : ∀ x, z (D.pair x) = -z x)
    (hi : ∀ i, ∑ j, z (Sum.inr ⟨i, j⟩) = 0) (hs : ∀ x, s x + s (D.pair x) = 1)
    {q a l : ArcEnd (Fin d) ks k → ℂ} {u : Fin k → ℂ} {v : Fin d → ℂ} (hq : ∀ x, q x ≠ 0)
    (ha : ∀ x, Complex.exp (a x) = q x / q (D.pair x))
    (hl : ∀ x, Complex.exp (l x) = q x / Sum.elim u (fun y => v y.1) x) :
    ∃ n : ℤ, ∑ x, (s x * z x : ℤ) * a x - ∑ x, z x * l x -
      ∑ j, z (Sum.inl j) * Complex.log (u j) = n * (2 * Real.pi * Complex.I) := by
  set w : ArcEnd (Fin d) ks k → ℂ := Sum.elim u fun y => v y.1 with hw
  have hw0 (x) : w x ≠ 0 := fun h => Complex.exp_ne_zero (l x) (by rw [hl, h, div_zero])
  have h1 (x) : ∃ n : ℤ, a x = Complex.log (q x) - Complex.log (q (D.pair x)) +
      n * (2 * Real.pi * Complex.I) := Complex.exp_eq_exp_iff_exists_int.1 (by
    rw [ha, Complex.exp_sub, Complex.exp_log (hq _), Complex.exp_log (hq _)])
  have h2 (x) : ∃ n : ℤ, l x = Complex.log (q x) - Complex.log (w x) +
      n * (2 * Real.pi * Complex.I) := Complex.exp_eq_exp_iff_exists_int.1 (by
    rw [hl, Complex.exp_sub, Complex.exp_log (hq _), Complex.exp_log (hw0 _)])
  choose n hn using h1
  choose m hm using h2
  refine ⟨∑ x, (s x * z x * n x - z x * m x), ?_⟩
  have h3 : ∑ x, ((s x * z x : ℤ) : ℂ) * Complex.log (q (D.pair x)) =
      ∑ x, ((s x - 1) * z x : ℤ) * Complex.log (q x) := by
    rw [← Equiv.sum_comp D.pairPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((s (D.pair x) * z (D.pair x) : ℤ) : ℂ) * Complex.log (q (D.pair (D.pair x))) = _
    rw [D.pair_pair, hz, ← hs x]
    push_cast
    ring
  have h4 : ∑ x, (z x : ℂ) * Complex.log (w x) = ∑ j, z (Sum.inl j) * Complex.log (u j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    simp only [hw, Sum.elim_inr]
    rw [← Finset.sum_mul, ← Int.cast_sum, hi, Int.cast_zero, zero_mul]
  have h5 : ∑ x, ((s x * z x : ℤ) : ℂ) * a x = ∑ x, (z x : ℂ) * Complex.log (q x) +
      ∑ x, ((s x * z x * n x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [hn, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3]
    rw [← Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> push_cast <;> ring
  have h6 : ∑ x, (z x : ℂ) * l x = ∑ x, (z x : ℂ) * Complex.log (q x) -
      ∑ j, z (Sum.inl j) * Complex.log (u j) +
      ∑ x, ((z x * m x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [hm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h4]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  rw [h5, h6, ← Finset.sum_mul, ← Finset.sum_mul]
  push_cast
  rw [Finset.sum_sub_distrib]
  ring

variable (P) in
/-- **Flows on the arcs are potentials of the regions.** Let an integer flow run through the arcs of
a picture so that no hole is a source. On the disc without the holes and the strands there is a
locally constant function which jumps at each marked point by the flow, and which has the same value
on one side of an arc at its two ends. It does not jump across closed strands. -/
theorem exists_flowPotential (hP : P.IsPictureOf D) (z : ArcEnd (Fin d) ks k → ℤ)
    (hz : ∀ x, z (D.pair x) = -z x) (hi : ∀ i, ∑ j, z (Sum.inr ⟨i, j⟩) = 0) :
    ∃ (f : ℂ → ℤ) (e : ArcEnd (Fin d) ks k → ℤ), ContinuousOn f P.field ∧
      (∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = e x) ∧
      (∀ x, e x - e (rotPerm _ _ _ x) = z x) ∧
      (∀ x, e (rotPerm _ _ _ (D.pair x)) = e x) ∧
      ∀ w ∈ P.strands, (∀ x, P.point x ∉ connectedComponentIn P.strands w) →
        ∃ c, valuesAt P.field f w = {c} := by
  choose Λ hΛ hΛe hΛj using fun x => hP.exists_strandLog x
  choose ℓ hℓ hℓe hℓj using P.exists_circleLog
  -- the jumps of the logarithms of the circles
  have hℓj' (x y : ArcEnd (Fin d) ks k) :
      Tendsto (fun ε => ℓ x (P.nextTo ε y) - ℓ x (P.nextTo (-ε) y)) (𝓝[>] 0)
        (𝓝 (if x = y then -(Real.pi * Complex.I) else 0)) := by
    split_ifs with h
    · exact h ▸ hℓj x
    · exact tendsto_sub_nextTo (hℓ x _ ⟨Or.inr (P.point_mem y), fun h' => h
        (P.point_injective h').symm⟩) fun b hb => ⟨Or.inl hb, fun h' => hb.2 (Or.inl
          ((show b = _ from h') ▸ P.point_mem x))⟩
  -- one end of each arc
  obtain ⟨s, hs⟩ : ∃ s : ArcEnd (Fin d) ks k → ℤ, ∀ x, s x + s (D.pair x) = 1 := by
    refine ⟨fun x => if Fintype.equivFin _ x < Fintype.equivFin _ (D.pair x) then 1 else 0,
      fun x => ?_⟩
    simp only [D.pair_pair]
    rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne (D.pair_ne x)) with h | h
    · rw [if_pos h, if_neg h.not_gt, zero_add]
    · rw [if_pos h, if_neg h.not_gt, add_zero]
  set G : ℂ → ℂ := fun b => ∑ x, (s x * z x : ℤ) * Λ x b - ∑ x, z x * ℓ x b -
    ∑ j, z (Sum.inl j) * Complex.log (p j) with hG
  set E : Set ℂ := (P.field ∪ P.strands) \ ⋃ x, connectedComponentIn P.strands (P.point x) with hE
  have hGc : ContinuousOn G E := by
    refine ((continuousOn_finsetSum _ fun x _ => continuousOn_const.mul ((hΛ x).mono fun b hb h =>
      hb.2 (mem_iUnion.2 ⟨x, h⟩))).sub (continuousOn_finsetSum _ fun x _ =>
        continuousOn_const.mul ((hℓ x).mono fun b hb => ⟨hb.1, fun h => hb.2
          (mem_iUnion.2 ⟨x, ?_⟩)⟩))).sub continuousOn_const
    rw [mem_singleton_iff.1 h]
    exact mem_connectedComponentIn (P.point_mem x)
  have hGi {b : ℂ} (hb : b ∈ E) : ∃ n : ℤ, G b = n * (2 * Real.pi * Complex.I) := by
    have h1 (x) : b ∉ connectedComponentIn P.strands (P.point x) := fun h =>
      hb.2 (mem_iUnion.2 ⟨x, h⟩)
    have h2 (x) : b ≠ P.point x := fun h => h1 x (by
      rw [h]
      exact mem_connectedComponentIn (P.point_mem x))
    exact exists_int_sum_log (q := fun x => P.point x - b) (v := fun i => P.center i - b) hz hi hs
      (fun x => sub_ne_zero.2 (h2 x).symm) (fun x => hΛe x b (h1 x)) fun x => hℓe x b hb.1 (h2 x)
  set f : ℂ → ℤ := fun b => round (G b / (2 * Real.pi * Complex.I)).re with hf
  have hGf {b : ℂ} (hb : b ∈ E) : G b = f b * (2 * Real.pi * Complex.I) := by
    obtain ⟨n, hn⟩ := hGi hb
    simp only [hf, hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
      round_intCast]
  have hfc : ContinuousOn f E := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    refine (Complex.continuous_re.comp_continuousOn
      (hGc.div_const (2 * Real.pi * Complex.I))).congr fun b hb => ?_
    simp only [Function.comp_apply, hGf hb, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero,
      Complex.intCast_re]
  have hEf : P.field ⊆ E := fun b hb => ⟨Or.inl hb, fun h => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 h
    exact hb.2 (Or.inl (connectedComponentIn_subset _ _ hx))⟩
  obtain ⟨e, he, hev⟩ := exists_corner (hfc.mono hEf)
  have hez (x) : e x - e (rotPerm _ _ _ x) = z x := by
    have h1 : Tendsto (fun ε => G (P.nextTo ε x) - G (P.nextTo (-ε) x)) (𝓝[>] 0)
        (𝓝 (∑ y, (s y * z y : ℤ) * ((if y = x then Real.pi * Complex.I else 0) -
          if y = D.pair x then Real.pi * Complex.I else 0) -
          ∑ y, z y * (if y = x then -(Real.pi * Complex.I) else 0))) := by
      refine ((tendsto_finsetSum _ fun y _ => (hΛj y x).const_mul _).sub
        (tendsto_finsetSum _ fun y _ => (hℓj' y x).const_mul _)).congr fun ε => ?_
      simp only [hG, mul_sub, Finset.sum_sub_distrib]
      ring
    have h2 : ∀ᶠ ε in 𝓝[>] 0, (e x - e (rotPerm _ _ _ x) : ℤ) * (2 * Real.pi * Complex.I) =
        G (P.nextTo ε x) - G (P.nextTo (-ε) x) := by
      obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
      filter_upwards [hε, he x, he (rotPerm _ _ _ x), eventually_eq_rotPerm (hfc.mono hEf) x]
        with ε h3 h4 h5 h6
      rw [hGf (hEf (hV.subset_left h3.1)), hGf (hEf (hV.subset_right h3.2)), h4, h6, h5]
      push_cast
      ring
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2) h1
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hz] at h3
    have h4 : (s (D.pair x) : ℂ) = 1 - s x := by
      rw [← Int.cast_one, ← hs x]
      push_cast
      ring
    have h5 : ((e x - e (rotPerm _ _ _ x) : ℤ) : ℂ) = z x := by
      refine mul_right_cancel₀ Complex.two_pi_I_ne_zero (h3.trans ?_)
      push_cast
      rw [h4]
      ring
    exact_mod_cast h5
  refine ⟨f, e, hfc.mono hEf, he, hez, fun x => ?_, fun w hw hwx => ?_⟩
  · have h1 := valuesAt_eq (hfc.mono hEf) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset P.strands (P.point x))
      ((hP.mem_iff x (D.pair x)).2 (Or.inr rfl)) (mem_connectedComponentIn (P.point_mem x))
    rw [hev, hev, pair_eq_pair_iff] at h1
    have h2 := hez x
    have h3 := hez (D.pair x)
    rw [hz] at h3
    omega
  · have hwE : w ∈ E := ⟨Or.inr hw, fun h => by
      obtain ⟨x, hx⟩ := mem_iUnion.1 h
      refine hwx x ?_
      rw [← connectedComponentIn_eq hx]
      exact mem_connectedComponentIn (P.point_mem x)⟩
    obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides hw
    have h1 : ∀ᶠ b in 𝓝 w, b ∈ P.field → f b = f w :=
      (eventually_nhdsWithin_iff.1 (hfc w hwE ((isOpen_discrete {f w}).mem_nhds rfl))).mono
        fun b h hb => h (hEf hb)
    have h2 : w ∈ closure P.field := closure_mono hV.subset_left (hV.mem_closure.self_of_nhds hw).1
    refine ⟨f w, ext fun c => ⟨fun hc => ?_, ?_⟩⟩
    · obtain ⟨b, hb, h3⟩ := ((mem_closure_iff_frequently.1 hc).and_eventually h1).exists
      exact hb.2.symm.trans (h3 hb.1)
    · rintro rfl
      exact mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 h2).and_eventually
        h1).mono fun b hb => ⟨hb.1, hb.2 hb.1⟩)

end ArcPicture

end RefinedNotions
