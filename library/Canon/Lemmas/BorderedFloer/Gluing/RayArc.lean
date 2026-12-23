/-
The α-arcs of a bordered diagram along their rays.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity

/-!
# The rays at the puncture on an arc

An arc leaves the puncture along the ray of one of its two ends and comes back along the other.
So outside a disc about the puncture it is one compact interval, whose parameter is strictly
monotone in the radius along either ray.

## Main definitions

* `BorderedFloer.Gluing.rayPoint`: the point of a ray at a radius.
* `BorderedFloer.Gluing.rayParameter`: the parameter of the arc there.

## Main results

* `BorderedFloer.Gluing.strictMono_or_strictAnti_rayParameter`: monotonicity.
* `BorderedFloer.Gluing.rayParameter_image`: the parameters of a ray near the puncture.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The point at radius `r` on the ray of the end `q`. -/
def rayPoint (q : Fin (4 * k)) (r : ℝ) : H.Surface :=
  H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))

/-- The angle in `(0, 2π]` of a point of the circle. -/
def circleAngle (u : Circle) : ℝ := Complex.arg (-(u : ℂ)) + π

/-- The parameter in `(0, 2π]` of the arc at the radius `r` of the ray of `q`. -/
def rayParameter (q : Fin (4 * k)) (r : ℝ) : ℝ :=
  circleAngle (Function.invFun (H.arc (Z.matching q)) (rayPoint H q r))

theorem exp_circleAngle (u : Circle) : Circle.exp (circleAngle u) = u := by
  refine Subtype.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, circleAngle, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, h]
  ring

theorem circleAngle_mem (u : Circle) : circleAngle u ∈ Ioc 0 (2 * π) := by
  constructor
  · simp only [circleAngle]; linarith [Complex.neg_pi_lt_arg (-(u : ℂ))]
  · simp only [circleAngle]; linarith [Complex.arg_le_pi (-(u : ℂ))]

/-- An angle in `(0, 2π)` is recovered from its point. -/
theorem circleAngle_exp {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) : circleAngle (Circle.exp θ) = θ := by
  have hneg : -(Circle.exp θ : ℂ) = Complex.exp (((θ - π : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [circleAngle, hneg, Complex.arg_exp_mul_I,
    toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
  ring

theorem continuousAt_circleAngle {u : Circle} (hu : u ≠ 1) : ContinuousAt circleAngle u := by
  refine ContinuousAt.add (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
    (by fun_prop)) continuousAt_const
  by_contra h
  rw [Complex.mem_slitPlane_iff_arg, not_and_or] at h
  rcases h with h | h
  · have h' : Complex.arg (-(u : ℂ)) = π := not_not.1 h
    have e := exp_circleAngle u
    rw [circleAngle, h'] at e
    exact hu (e.symm.trans (by rw [show π + π = 2 * π by ring, Circle.exp_two_pi]))
  · exact h (neg_ne_zero.2 (Circle.coe_ne_zero u))

/-- The ray lies in the chart, off the puncture, on its arc. -/
theorem rayPoint_spec (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    rayPoint H q r ∈ H.endChart.source ∧ rayPoint H q r ≠ H.puncture ∧
      H.endChart (rayPoint H q r) = (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ∧
      rayPoint H q r ∈ range (H.arc (Z.matching q)) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have hn : ‖(r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)‖ = r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1]
  have hb : (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hn]; exact hr.2
  have ht := htgt.symm ▸ hb
  refine ⟨H.endChart.map_target ht, fun h => ?_, H.endChart.right_inv ht, ?_⟩
  · have := H.endChart.right_inv ht
    rw [show H.endChart.symm _ = rayPoint H q r from rfl, h, hctr] at this
    rw [← this, norm_zero] at hn
    exact hr.1.ne hn
  · exact (H.arc_rays _ _ hb).2 (Or.inr ⟨q, rfl, by rw [hn]⟩)

/-- Rays are disjoint and their radii are determined. -/
theorem rayPoint_injective {q q' : Fin (4 * k)} {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) (h : rayPoint H q r = rayPoint H q' r') : q = q' ∧ r = r' := by
  have h1 := congrArg H.endChart h
  rw [(rayPoint_spec H q hr).2.2.1, (rayPoint_spec H q' hr').2.2.1] at h1
  have hrr : r = r' := by
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1, abs_of_pos hr'.1]
      using congrArg (‖·‖) h1
  subst hrr
  have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h1
  exact ⟨H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq
    ⟨(H.angle_spec.2 q).1, (H.angle_spec.2 q).2.le⟩ h2), rfl⟩

theorem continuousOn_rayPoint (q : Fin (4 * k)) : ContinuousOn (rayPoint H q) (Ioo 0 1) :=
  H.endChart.continuousOn_symm.comp (by fun_prop) fun r hr => by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1, hr.2]

/-- Towards radius zero the ray tends to the puncture. -/
theorem tendsto_rayPoint (q : Fin (4 * k)) :
    Tendsto (rayPoint H q) (𝓝[>] 0) (𝓝 H.puncture) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have h0 : ContinuousAt H.endChart.symm 0 :=
    H.endChart.continuousAt_symm (htgt ▸ Metric.mem_ball_self one_pos)
  have hp : H.endChart.symm 0 = H.puncture := by rw [← hctr, H.endChart.left_inv hsrc]
  have h1 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ =>
        (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hp ▸ h0.tendsto.comp h1

/-- A point of an arc in the chart, other than the puncture, is on one of its rays. -/
theorem exists_rayPoint {i : Fin (2 * k)} {x : H.Surface} (hx : x ∈ range (H.arc i))
    (hxs : x ∈ H.endChart.source) (hne : x ≠ H.puncture) :
    ∃ q, Z.matching q = i ∧ ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1 ∧
      x = rayPoint H q ‖H.endChart x‖ := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have hz := htgt ▸ H.endChart.map_source hxs
  have hz0 : H.endChart x ≠ 0 := fun h => hne (H.endChart.injOn hxs hsrc (h.trans hctr.symm))
  obtain ⟨q, hq, hzq⟩ := ((H.arc_rays i _ hz).1 (by rwa [H.endChart.left_inv hxs])).resolve_left hz0
  refine ⟨q, hq, ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, ?_⟩
  rw [rayPoint, ← hzq, H.endChart.left_inv hxs]

theorem arc_exp_ne (i : Fin (2 * k)) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    H.arc i (Circle.exp θ) ≠ H.puncture := by
  intro h
  have h1 := (H.arc_spec.1 i).1.injective (h.trans (H.arc_spec.1 i).2.1.symm)
  have h2 := circleAngle_exp hθ
  rw [h1] at h2
  simp [circleAngle] at h2
  linarith [hθ.2, Real.pi_pos]

/-- The parameter lies in `(0, 2π)` and gives the point of the ray. -/
theorem rayParameter_spec (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    rayParameter H q r ∈ Ioo 0 (2 * π) ∧
      H.arc (Z.matching q) (Circle.exp (rayParameter H q r)) = rayPoint H q r := by
  have he : H.arc (Z.matching q) (Function.invFun (H.arc (Z.matching q)) (rayPoint H q r)) =
      rayPoint H q r := Function.invFun_eq (rayPoint_spec H q hr).2.2.2
  have h2 : H.arc (Z.matching q) (Circle.exp (rayParameter H q r)) = rayPoint H q r := by
    rw [rayParameter, exp_circleAngle, he]
  refine ⟨⟨(circleAngle_mem _).1, lt_of_le_of_ne (circleAngle_mem _).2 fun h => ?_⟩, h2⟩
  rw [show rayParameter H q r = 2 * π from h, Circle.exp_two_pi,
    (H.arc_spec.1 (Z.matching q)).2.1] at h2
  exact (rayPoint_spec H q hr).2.1 h2.symm

theorem rayParameter_injective {q q' : Fin (4 * k)} (hi : Z.matching q = Z.matching q') {r r' : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (h : rayParameter H q r = rayParameter H q' r') : q = q' ∧ r = r' :=
  rayPoint_injective H hr hr' (by
    rw [← (rayParameter_spec H q hr).2, ← (rayParameter_spec H q' hr').2, hi, h])

theorem continuousOn_rayParameter (q : Fin (4 * k)) :
    ContinuousOn (rayParameter H q) (Ioo 0 1) := by
  have hinv : ContinuousOn (fun r => Function.invFun (H.arc (Z.matching q)) (rayPoint H q r))
      (Ioo 0 1) := (H.arc_spec.1 _).1.isInducing.continuousOn_iff.2
    ((continuousOn_rayPoint H q).congr fun r hr =>
      Function.invFun_eq (rayPoint_spec H q hr).2.2.2)
  intro r hr
  refine ContinuousAt.comp_continuousWithinAt (g := circleAngle) (continuousAt_circleAngle ?_)
    (hinv r hr)
  intro h
  have := Function.invFun_eq (rayPoint_spec H q hr).2.2.2
  rw [h, (H.arc_spec.1 (Z.matching q)).2.1] at this
  exact (rayPoint_spec H q hr).2.1 this.symm

/-- The parameter is strictly monotone in the radius. -/
theorem strictMono_or_strictAnti_rayParameter (q : Fin (4 * k)) :
    StrictMonoOn (rayParameter H q) (Ioo 0 1) ∨ StrictAntiOn (rayParameter H q) (Ioo 0 1) :=
  ContinuousOn.strictMonoOn_of_injOn_Ioo one_pos (continuousOn_rayParameter H q)
    fun _ ha _ hb h => (rayParameter_injective H rfl ha hb h).2

/-- Radii close to zero give parameters outside any compact interval inside `(0, 2π)`. -/
theorem eventually_rayParameter_notMem (q : Fin (4 * k)) {a b : ℝ} (ha : 0 < a) (hb : b < 2 * π) :
    ∀ᶠ r in 𝓝[>] 0, rayParameter H q r ∉ Icc a b := by
  set C : Set H.Surface := (fun θ => H.arc (Z.matching q) (Circle.exp θ)) '' Icc a b
  have hC : IsClosed C := (isCompact_Icc.image
    ((H.arc_spec.1 (Z.matching q)).1.continuous.comp Circle.exp.continuous)).isClosed
  have hp : H.puncture ∉ C := by
    rintro ⟨θ, hθ, he⟩
    exact arc_exp_ne H _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ he
  filter_upwards [tendsto_rayPoint H q (hC.isOpen_compl.mem_nhds hp),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr hr1 h
  exact hr ⟨_, h, (rayParameter_spec H q hr1).2⟩

/-- The parameters of a ray inside radius `ρ` are all those on one side of the one at `ρ`. -/
theorem rayParameter_image (q : Fin (4 * k)) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (StrictMonoOn (rayParameter H q) (Ioo 0 1) →
        rayParameter H q '' Ioo 0 ρ = Ioo 0 (rayParameter H q ρ)) ∧
      (StrictAntiOn (rayParameter H q) (Ioo 0 1) →
        rayParameter H q '' Ioo 0 ρ = Ioo (rayParameter H q ρ) (2 * π)) := by
  have hsub : Ioo 0 ρ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hρ.2.le
  have hcont : ∀ r ∈ Ioo 0 ρ, ContinuousOn (rayParameter H q) (Icc r ρ) := fun r hr =>
    (continuousOn_rayParameter H q).mono fun t ht => ⟨hr.1.trans_le ht.1, ht.2.trans_lt hρ.2⟩
  have hA := (rayParameter_spec H q hρ).1
  constructor <;> intro hmono <;> refine subset_antisymm ?_ fun θ hθ => ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨(rayParameter_spec H q (hsub hr)).1.1, hmono (hsub hr) hρ hr.2⟩
  · obtain ⟨r, hr, hr'⟩ := ((eventually_rayParameter_notMem H q hθ.1 hA.2).and
      (Ioo_mem_nhdsGT hρ.1)).exists
    have hlt : rayParameter H q r < θ := by
      by_contra h
      exact hr ⟨not_lt.1 h, (hmono (hsub hr') hρ hr'.2).le⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo hr'.2.le (hcont r hr') ⟨hlt, hθ.2⟩
    exact ⟨s, ⟨hr'.1.trans hs.1, hs.2⟩, he⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨hmono (hsub hr) hρ hr.2, (rayParameter_spec H q (hsub hr)).1.2⟩
  · obtain ⟨r, hr, hr'⟩ := ((eventually_rayParameter_notMem H q hA.1 hθ.2).and
      (Ioo_mem_nhdsGT hρ.1)).exists
    have hlt : θ < rayParameter H q r := by
      by_contra h
      exact hr ⟨(hmono (hsub hr') hρ hr'.2).le, not_lt.1 h⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo' hr'.2.le (hcont r hr') ⟨hθ.1, hlt⟩
    exact ⟨s, ⟨hr'.1.trans hs.1, hs.2⟩, he⟩

/-- Of the two rays of an arc one runs forwards and the other backwards. -/
theorem rayParameter_opposite {q q' : Fin (4 * k)} (hi : Z.matching q = Z.matching q')
    (hne : q ≠ q') :
    (StrictMonoOn (rayParameter H q) (Ioo 0 1) → StrictAntiOn (rayParameter H q') (Ioo 0 1)) ∧
      (StrictAntiOn (rayParameter H q) (Ioo 0 1) →
        StrictMonoOn (rayParameter H q') (Ioo 0 1)) := by
  have hρ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hA0, hA1⟩ := (rayParameter_spec H q hρ).1
  obtain ⟨hB0, hB1⟩ := (rayParameter_spec H q' hρ).1
  have hdis : ∀ θ, θ ∈ rayParameter H q '' Ioo 0 (1 / 2) →
      θ ∉ rayParameter H q' '' Ioo 0 (1 / 2) := by
    rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
    exact hne (rayParameter_injective H hi ⟨hr.1, by linarith [hr.2]⟩
      ⟨hr'.1, by linarith [hr'.2]⟩ he.symm).1
  constructor <;> intro h
  · refine (strictMono_or_strictAnti_rayParameter H q').resolve_left fun h' => ?_
    set m := min (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2)) with hm
    have hm0 : 0 < m := lt_min hA0 hB0
    refine hdis (m / 2) ?_ ?_
    · rw [(rayParameter_image H q hρ).1 h]
      have := min_le_left (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2))
      exact ⟨by linarith, by linarith⟩
    · rw [(rayParameter_image H q' hρ).1 h']
      have := min_le_right (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2))
      exact ⟨by linarith, by linarith⟩
  · refine (strictMono_or_strictAnti_rayParameter H q').resolve_right fun h' => ?_
    set m := max (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2)) with hm
    have hm0 : m < 2 * π := max_lt hA1 hB1
    refine hdis ((m + 2 * π) / 2) ?_ ?_
    · rw [(rayParameter_image H q hρ).2 h]
      have := le_max_left (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2))
      exact ⟨by linarith, by linarith⟩
    · rw [(rayParameter_image H q' hρ).2 h']
      have := le_max_right (rayParameter H q (1 / 2)) (rayParameter H q' (1 / 2))
      exact ⟨by linarith, by linarith⟩

/-- When the ray of `q` runs forwards, the arc outside the disc of radius `ρ` is the image of the
interval between the parameters at `ρ` of its two rays. -/
theorem arc_diff_disc {q : Fin (4 * k)} (hq : StrictMonoOn (rayParameter H q) (Ioo 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    rayParameter H q ρ < rayParameter H (Z.partner q) ρ ∧
      range (H.arc (Z.matching q)) \ H.endChart.symm '' Metric.ball 0 ρ =
        (fun θ => H.arc (Z.matching q) (Circle.exp θ)) ''
          Icc (rayParameter H q ρ) (rayParameter H (Z.partner q) ρ) := by
  have hi : Z.matching (Z.partner q) = Z.matching q := Z.matching_partner q
  have hne : q ≠ Z.partner q := (Z.partner_ne q).symm
  have hq' := (rayParameter_opposite H hi.symm hne).1 hq
  have e1 := (rayParameter_image H q hρ).1 hq
  have e2 := (rayParameter_image H (Z.partner q) hρ).2 hq'
  have hsub : Ioo 0 ρ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hρ.2.le
  obtain ⟨hA, -⟩ := rayParameter_spec H q hρ
  obtain ⟨hB, hBe⟩ := rayParameter_spec H (Z.partner q) hρ
  set A := rayParameter H q ρ with hAdef
  set B := rayParameter H (Z.partner q) ρ with hBdef
  have hAB : A < B := by
    rcases lt_trichotomy A B with h | h | h
    · exact h
    · exact absurd (rayParameter_injective H hi.symm hρ hρ h).1 hne
    · obtain ⟨r, hr, he⟩ := e1.symm.subset (show B ∈ Ioo 0 A from ⟨hB.1, h⟩)
      exact absurd (rayParameter_injective H hi.symm (hsub hr) hρ he).1 hne
  refine ⟨hAB, subset_antisymm ?_ ?_⟩
  · rintro x ⟨⟨u, rfl⟩, hx⟩
    have hu : u ≠ 1 := fun h => hx ⟨0, Metric.mem_ball_self hρ.1, by
      rw [h, (H.arc_spec.1 _).2.1, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]⟩
    refine ⟨circleAngle u, ⟨?_, ?_⟩, congrArg (H.arc _) (exp_circleAngle u)⟩
    · by_contra h
      obtain ⟨r, hr, he⟩ := e1.symm.subset ⟨(circleAngle_mem u).1, not_le.1 h⟩
      refine hx ⟨_, ?_, ((rayParameter_spec H q (hsub hr)).2.symm.trans ?_)⟩
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1, hr.2]
      · rw [he, exp_circleAngle]
    · by_contra h
      have hlt : circleAngle u < 2 * π := lt_of_le_of_ne (circleAngle_mem u).2 fun h' => hu (by
        rw [← exp_circleAngle u, h', Circle.exp_two_pi])
      obtain ⟨r, hr, he⟩ := e2.symm.subset ⟨not_le.1 h, hlt⟩
      refine hx ⟨_, ?_, ((rayParameter_spec H (Z.partner q) (hsub hr)).2.symm.trans ?_)⟩
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1, hr.2]
      · rw [he, exp_circleAngle, hi]
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rintro ⟨z, hz, he⟩
    have hθ' : θ ∈ Ioo 0 (2 * π) := ⟨hA.1.trans_le hθ.1, hθ.2.trans_lt hB.2⟩
    have hzt : z ∈ H.endChart.target := H.endChart_spec.2.2.1 ▸
      Metric.ball_subset_ball hρ.2.le hz
    obtain ⟨q₀, hq₀, hr₀, he₀⟩ := exists_rayPoint H (mem_range_self (Circle.exp θ))
      (he ▸ H.endChart.map_target hzt) (arc_exp_ne H _ hθ')
    set r₀ := ‖H.endChart (H.arc (Z.matching q) (Circle.exp θ))‖ with hr₀def
    have hlt : r₀ < ρ := by
      rw [hr₀def, show H.arc (Z.matching q) (Circle.exp θ) = H.endChart.symm z from he.symm,
        H.endChart.right_inv hzt]
      exact mem_ball_zero_iff.1 hz
    have hpar : rayParameter H q₀ r₀ = θ := by
      have h := (rayParameter_spec H q₀ hr₀).2
      rw [hq₀, ← he₀] at h
      rw [← circleAngle_exp (rayParameter_spec H q₀ hr₀).1, (H.arc_spec.1 _).1.injective h,
        circleAngle_exp hθ']
    rcases Z.eq_or_eq_partner hq₀ with rfl | rfl
    · exact absurd hθ.1 (not_le.2 (hpar ▸ hq hr₀ hρ hlt))
    · exact absurd hθ.2 (not_le.2 (hpar ▸ hq' hr₀ hρ hlt))

end BorderedFloer.Gluing
