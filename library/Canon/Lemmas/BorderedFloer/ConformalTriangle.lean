/-
The conformal map of the disc onto a triangle, with three marked points going to the vertices.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoundaryTurn
import Canon.Lemmas.FloerAnalysis.HS.TriangleDiscChart
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Port.Topology.Plane.Caratheodory
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Canon.Lemmas.Port.Topology.Plane.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The conformal triangle

By the theorems of Riemann and Carathéodory an embedding of the closed disc in the plane may be
replaced by one that is holomorphic inside.  When both turn the circle forwards, an automorphism of
the disc makes the latter agree with the former at `1`, `i`, `-1` and map the three arcs between
these points to the same arcs.  The triangle with vertices `π`, `0`, `-iπ` is the image of the
closed disc under an explicit homeomorphism, and every triangle is the image of this one under a
linear map.

## Main results

* `BorderedFloer.ConformalTriangle.exists_conformal_of_embedding`: the normalised conformal map.
* `BorderedFloer.ConformalTriangle.exists_conformal`: the triangle with vertices `π`, `0`, `-iπ`.
* `BorderedFloer.ConformalTriangle.exists_conformal_triangle`: every triangle.
-/

noncomputable section

open Set Filter Metric FloerAnalysis FloerAnalysis.NICE
open scoped ContDiff Topology Real

namespace BorderedFloer.ConformalTriangle

section General

variable {m : ℂ → ℂ}

/-- An embedding of the closed disc may be replaced by one that is holomorphic inside. -/
theorem exists_riemann (hm : Continuous m) (hmi : InjOn m (closedBall 0 1))
    (hΩ : IsOpen (m '' ball 0 1)) (hcc : IsPreconnected (m '' ball 0 1)ᶜ) :
    ∃ F g : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      DifferentiableOn ℂ F (ball 0 1) ∧ DifferentiableOn ℂ g (m '' ball 0 1) ∧
      F '' ball 0 1 = m '' ball 0 1 ∧ F '' sphere 0 1 = m '' sphere 0 1 ∧
      InvOn g F (ball 0 1) (m '' ball 0 1) := by
  have hΩc : IsConnected (m '' ball 0 1) :=
    ((convex_ball 0 1).isConnected (nonempty_ball.2 one_pos)).image _ hm.continuousOn
  have hΩb : Bornology.IsBounded (m '' ball 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hm).isBounded.subset (image_mono ball_subset_closedBall)
  obtain ⟨f, g, hf, hfm, hg, hgm, hinv⟩ := Port.exists_invOn_ball_of_hasLogOn hΩ hΩc hΩb
    fun h hh h0 => Port.hasLogOn_of_isPreconnected_compl hΩ hΩb hcc hh.continuousOn h0
  let γ : Circle → ℂ := fun u => m u
  have hγ : Continuous γ := hm.comp continuous_subtype_val
  have hball : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have hγi : Function.Injective γ := fun u v h => Subtype.ext (hmi (hball u) (hball v) h)
  have hrange : range γ = m '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩
  have hdisj : Disjoint (m '' ball 0 1) (range γ) := by
    rw [hrange]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have hwz := hmi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e
    rw [mem_ball_zero_iff] at hz
    rw [mem_sphere_zero_iff_norm, hwz] at hw
    exact hz.ne hw
  have hcl : closure (m '' ball 0 1) ⊆ m '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image hm).isClosed
  have hfr : frontier (m '' ball 0 1) ⊆ range γ := by
    rw [hΩ.frontier_eq, hrange]
    rintro w ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := hcl hw
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact mem_sphere_zero_iff_norm.2 (le_antisymm hz (not_lt.1 fun h =>
      hw' (mem_image_of_mem _ (mem_ball_zero_iff.2 h))))
  obtain ⟨F, hFc, hFi, hFeq, hFS⟩ := Port.exists_continuousOn_closedBall_extension hΩ
    hΩc.isPreconnected hfr hdisj hγ hγi hΩb hf hfm hg.continuousOn hgm hinv
  have him : F '' ball 0 1 = m '' ball 0 1 := by
    rw [hFeq.image_eq]
    exact hfm.image_subset.antisymm fun x hx => ⟨g x, hgm hx, hinv.2 hx⟩
  refine ⟨F, g, hFc, hFi, hf.congr hFeq, hg, him, ?_, ⟨fun z hz => ?_, fun x hx => ?_⟩⟩
  · refine Subset.antisymm (hrange ▸ hFS.image_subset) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hK : IsClosed (F '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn hFc).isClosed
    have hmem : m z ∈ closure (m '' ball 0 1) := by
      refine hm.continuousWithinAt.mem_closure_image ?_
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall hz
    obtain ⟨w, hw, e⟩ := closure_minimal (him ▸ image_mono ball_subset_closedBall) hK hmem
    refine ⟨w, ?_, e⟩
    rw [mem_closedBall_zero_iff] at hw
    refine mem_sphere_zero_iff_norm.2 (le_antisymm hw (not_lt.1 fun h => ?_))
    exact disjoint_left.1 hdisj (him ▸ e ▸ mem_image_of_mem F (mem_ball_zero_iff.2 h))
      (hrange ▸ mem_image_of_mem m hz)
  · rw [hFeq hz]; exact hinv.1 hz
  · rw [hFeq (hgm hx)]; exact hinv.2 hx

/-- **Three marked points.**  An embedding of the closed disc in the plane which turns forwards at
the centre may be replaced by one that is holomorphic inside, has the same values at `1`, `i`, `-1`,
and maps the arcs between these points to the same arcs. -/
theorem exists_conformal_of_embedding (hm : Continuous m) (hmi : InjOn m (closedBall 0 1))
    (hΩ : IsOpen (m '' ball 0 1)) (hcc : IsPreconnected (m '' ball 0 1)ᶜ) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt m L 0) (hLdet : 0 < L.det) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ Φ '' ball 0 1 = m '' ball 0 1 ∧
      Φ '' closedBall 0 1 = m '' closedBall 0 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im →
        (0 ≤ z.re → ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ w.im ∧ 0 ≤ w.re ∧ Φ z = m w) ∧
        (z.re ≤ 0 → ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ w.im ∧ w.re ≤ 0 ∧ Φ z = m w)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → ∃ w : ℂ, ‖w‖ = 1 ∧ w.im ≤ 0 ∧ Φ z = m w) ∧
      Φ 1 = m 1 ∧ Φ Complex.I = m Complex.I ∧ Φ (-1) = m (-1) := by
  obtain ⟨F, g, hFc, hFi, hFd, hgd, him, hsph, hinv⟩ := exists_riemann hm hmi hΩ hcc
  have hπ := Real.pi_pos
  have hB : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hcb : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 := fun h => mem_closedBall_zero_iff.2 h
  have himg : F '' closedBall 0 1 = m '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, image_union, him, hsph]
  set h : ℂ → ℂ := Function.invFunOn F (closedBall 0 1) ∘ m with hdef
  have hmem : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → m z ∈ F '' closedBall 0 1 :=
    fun hz => himg ▸ mem_image_of_mem _ hz
  have hF : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → h z ∈ closedBall (0 : ℂ) 1 ∧ F (h z) = m z :=
    fun hz => ⟨Function.invFunOn_mem (hmem hz), Function.invFunOn_eq (hmem hz)⟩
  have hc : ContinuousOn h (closedBall 0 1) :=
    (Jordan.continuousOn_invFunOn hB hFc hFi).comp hm.continuousOn fun _ hz => hmem hz
  have hi : InjOn h (closedBall 0 1) := fun a ha b hb e => hmi ha hb
    (by rw [← (hF ha).2, ← (hF hb).2, e])
  have hb : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨w, hw, e⟩ : m z ∈ F '' ball 0 1 := him ▸ mem_image_of_mem _ hz
    rwa [hFi (hF (ball_subset_closedBall hz)).1 (ball_subset_closedBall hw)
      ((hF (ball_subset_closedBall hz)).2.trans e.symm)]
  have hs : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz => by
    obtain ⟨w, hw, e⟩ : m z ∈ F '' sphere 0 1 := hsph ▸ mem_image_of_mem _ hz
    rwa [hFi (hF (sphere_subset_closedBall hz)).1 (sphere_subset_closedBall hw)
      ((hF (sphere_subset_closedBall hz)).2.trans e.symm)]
  -- the derivative at the centre
  have hm0 : m 0 ∈ m '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
  have h00 : h 0 = g (m 0) := by
    rw [← (hF (hcb (by simp))).2, hinv.1 (hb (mem_ball_self one_pos))]
  have hd0 : deriv g (m 0) ≠ 0 := fun h0 => by
    have hF0 : DifferentiableAt ℂ F (g (m 0)) :=
      hFd.differentiableAt (isOpen_ball.mem_nhds (h00 ▸ hb (mem_ball_self one_pos)))
    have hev : F ∘ g =ᶠ[𝓝 (m 0)] id := by
      filter_upwards [hΩ.mem_nhds hm0] with x hx using hinv.2 hx
    have := (hF0.hasDerivAt.comp (m 0)
      (hgd.differentiableAt (hΩ.mem_nhds hm0)).hasDerivAt).unique
        ((hasDerivAt_id (m 0)).congr_of_eventuallyEq hev)
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hd : HasFDerivAt h (deriv g (m 0) • L) 0 := by
    have h1 := ((hgd.differentiableAt (hΩ.mem_nhds hm0)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).comp (0 : ℂ) hL
    refine (h1.congr_fderiv (by ext v; simp [mul_comm])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [Function.comp_apply, ← (hF (ball_subset_closedBall hz)).2, hinv.1 (hb hz)]
  obtain ⟨ψ, hψ, hmono, hend⟩ := exists_increasing_boundary hc hi hs hb (by simp) hd
    (by rw [HeegaardFloer.ModelDisk.clm_det_smul]; exact mul_pos (Complex.normSq_pos.2 hd0) hLdet)
  have hI : ∀ {s t : ℝ}, -(π / 2) ≤ s → s ≤ t → t ≤ 3 * π / 2 → t < s + 2 * π →
      F '' arc (ψ s) (ψ t) = m '' arc s t := by
    intro s t h1 hst h2 hlt
    have hsub : Icc s t ⊆ Icc (-(π / 2)) (3 * π / 2) := Icc_subset_Icc h1 h2
    have hle : ψ t < ψ s + 2 * π := by
      have m1 := hmono.monotoneOn (left_mem_Icc.2 (by linarith)) (hsub (left_mem_Icc.2 hst)) h1
      have m2 := hmono.monotoneOn (hsub (right_mem_Icc.2 hst)) (right_mem_Icc.2 (by linarith)) h2
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · have := hmono (hsub (right_mem_Icc.2 hst)) (right_mem_Icc.2 (by linarith))
          (by linarith : t < 3 * π / 2)
        linarith
      · have := hmono (left_mem_Icc.2 (by linarith)) (hsub (left_mem_Icc.2 hst)) h1'
        linarith
    rw [← image_arc_of_mono (hc.mono sphere_subset_closedBall) (fun u hu => hψ u (hsub hu))
      (hmono.monotoneOn.mono hsub) hst hle, image_image]
    exact image_congr fun z hz => (hF (hcb (norm_of_mem_arc hz).le)).2
  have l1 : ψ π - 2 * π < ψ 0 := by
    have := hmono (show π ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith)
      (right_mem_Icc.2 (by linarith)) (by linarith : π < 3 * π / 2)
    have := hmono (left_mem_Icc.2 (by linarith))
      (show (0 : ℝ) ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith) (by linarith)
    linarith
  have l2 := hmono (show (0 : ℝ) ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith)
    (show π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith) (by linarith)
  have l3 := hmono (show π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith)
    (show π ∈ Icc (-(π / 2)) (3 * π / 2) by constructor <;> linarith) (by linarith)
  obtain ⟨f, f', hfc, hf'c, hfd, -, hfm, hf'm, hfb, hf'b, hlf, hrf, v0, v1, v2, a0, a1, a2⟩ :=
    exists_triangleAutomorphism l1 l2 (by linarith : ψ (π / 2) < ψ π - 2 * π + 2 * π)
  rw [show ψ π - 2 * π + 2 * π = ψ π by ring] at a2
  have hrot : ∀ {z : ℂ}, ‖z‖ ≤ 1 → Complex.I * z ∈ closedBall (0 : ℂ) 1 := fun h =>
    hcb (by simpa using h)
  have hpt : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), F (circlePoint (ψ t)) = m (circlePoint t) :=
    fun t ht => by rw [hψ t ht]; exact (hF (hcb (norm_circlePoint t).le)).2
  have hperiod : ∀ t, circlePoint (t - 2 * π) = circlePoint t := fun t => by
    rw [← circlePoint_add_two_pi (t - 2 * π), sub_add_cancel]
  have e1 : circlePoint 0 = 1 := by simp [circlePoint]
  have e2 : circlePoint (π / 2) = Complex.I := by simp [circlePoint, Complex.exp_pi_div_two_mul_I]
  have e3 : circlePoint π = -1 := Complex.exp_pi_mul_I
  have hw : ∀ {z : ℂ}, ‖z‖ = 1 → ‖Complex.I * z‖ = 1 := fun h => by simpa using h
  have hback : ∀ w ∈ closedBall (0 : ℂ) 1, F (f (Complex.I * (-Complex.I * f' w))) = F w :=
    fun w hw => by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, hrf w hw]
  refine ⟨fun z => F (f (Complex.I * z)), ?_, ?_, ?_, ?_, ?_, fun z hz hy => ⟨fun hx => ?_,
    fun hx => ?_⟩, fun z hz hy => ?_, ?_, ?_, ?_⟩
  · exact hFc.comp (hfc.comp (by fun_prop) fun z hz => hrot (mem_closedBall_zero_iff.1 hz))
      fun z hz => hfm (hrot (mem_closedBall_zero_iff.1 hz))
  · intro a ha b hb' e
    have ha' := hrot (mem_closedBall_zero_iff.1 ha)
    have hb'' := hrot (mem_closedBall_zero_iff.1 hb')
    have := congrArg f' (hFi (hfm ha') (hfm hb'') e)
    rw [hlf _ ha', hlf _ hb''] at this
    exact mul_left_cancel₀ Complex.I_ne_zero this
  · have hr : MapsTo (fun z : ℂ => Complex.I * z) (ball 0 1) (ball 0 1) := fun z hz => by
      simpa using hz
    exact hFd.comp (hfd.comp (by fun_prop) hr) (hfb.comp hr)
  · rw [← him]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hfb (show Complex.I * z ∈ ball (0 : ℂ) 1 by simpa using hz), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨-Complex.I * f' w, by simpa using hf'b hw, hback w (ball_subset_closedBall hw)⟩
  · rw [← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hfm (hrot (mem_closedBall_zero_iff.1 hz)), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨-Complex.I * f' w, by simpa using hf'm hw, hback w hw⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := (hI (s := 0) (t := π / 2) (by linarith) (by linarith)
      (by linarith) (by linarith)).le (mem_image_of_mem F (a1 _ (hw hz) (by simp; linarith)
        (by simp; linarith)))
    refine ⟨circlePoint t, norm_circlePoint t, ?_, ?_, e.symm⟩
    · rw [circlePoint, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    · rw [circlePoint, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := (hI (s := π / 2) (t := π) (by linarith) (by linarith)
      (by linarith) (by linarith)).le (mem_image_of_mem F (a2 _ (hw hz) (by simp; linarith)
        (by simp; linarith)))
    refine ⟨circlePoint t, norm_circlePoint t, ?_, ?_, e.symm⟩
    · rw [circlePoint, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
    · rw [circlePoint, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  · obtain ⟨θ, hθ, e⟩ := a0 (Complex.I * z) (hw hz) (by simp; linarith)
    rcases le_total θ (ψ (-(π / 2))) with hle | hle
    · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := (hI (s := π) (t := 3 * π / 2) (by linarith) (by linarith)
        le_rfl (by linarith)).le (mem_image_of_mem F (show f (Complex.I * z) ∈ arc _ _ from
          ⟨θ + 2 * π, ⟨by linarith [hθ.1], by linarith⟩, by rw [circlePoint_add_two_pi, e]⟩))
      refine ⟨circlePoint t, norm_circlePoint t, ?_, e'.symm⟩
      rw [circlePoint, Complex.exp_ofReal_mul_I_im, ← neg_neg (Real.sin t), ← Real.sin_sub_pi]
      exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2]))
    · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := (hI (s := -(π / 2)) (t := 0) le_rfl (by linarith)
        (by linarith) (by linarith)).le (mem_image_of_mem F
          (show f (Complex.I * z) ∈ arc _ _ from ⟨θ, ⟨hle, hθ.2⟩, e⟩))
      refine ⟨circlePoint t, norm_circlePoint t, ?_, e'.symm⟩
      rw [circlePoint, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 (by linarith [ht.1])
  · show F (f (Complex.I * 1)) = _
    rw [mul_one, v1, hpt 0 (by constructor <;> linarith), e1]
  · show F (f (Complex.I * Complex.I)) = _
    rw [Complex.I_mul_I, v2, hpt (π / 2) (by constructor <;> linarith), e2]
  · show F (f (Complex.I * -1)) = _
    rw [mul_neg_one, v0, hperiod, hpt π (by constructor <;> linarith), e3]

end General

/-- The open triangle with vertices `π`, `0`, `-iπ`. -/
def openTriangle : Set ℂ := {w | 0 < w.re ∧ w.im < 0 ∧ w.re - w.im < π}

/-- The sum of the two coordinates of the image, in units of `π`, squared. -/
def heightSq (z : ℂ) : ℝ := (1 + z.re ^ 2 - z.im * √(1 - z.re ^ 2)) / 2

/-- The image in the plane: with `S = √(heightSq z)`, the point
`(π (S + re z) / 2, π (re z - S) / 2)`. -/
def model (z : ℂ) : ℂ := ⟨π * (√(heightSq z) + z.re) / 2, π * (z.re - √(heightSq z)) / 2⟩

theorem normSq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg z]

theorem abs_im_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.im| ≤ √(1 - z.re ^ 2) :=
  Real.abs_le_sqrt (by linarith [normSq_le hz])

theorem sq_sqrt_re {z : ℂ} (hz : ‖z‖ ≤ 1) : √(1 - z.re ^ 2) ^ 2 = 1 - z.re ^ 2 :=
  Real.sq_sqrt (by nlinarith [normSq_le hz])

/-- The sum of the coordinates lies between the absolute value of their difference and one. -/
theorem re_sq_le_heightSq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z.re ^ 2 ≤ heightSq z ∧ heightSq z ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_im_le hz)
  have h0 := Real.sqrt_nonneg (1 - z.re ^ 2)
  have hs := sq_sqrt_re hz
  constructor <;> unfold heightSq <;> nlinarith

theorem sq_sqrt_heightSq {z : ℂ} (hz : ‖z‖ ≤ 1) : √(heightSq z) ^ 2 = heightSq z :=
  Real.sq_sqrt ((sq_nonneg _).trans (re_sq_le_heightSq hz).1)

theorem abs_re_le_height {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |z.re| ≤ √(heightSq z) ∧ √(heightSq z) ≤ 1 :=
  ⟨Real.abs_le_sqrt (re_sq_le_heightSq hz).1, Real.sqrt_le_one.2 (re_sq_le_heightSq hz).2⟩

/-- The image is in the closed triangle `0 ≤ a`, `b ≤ 0`, `a - b ≤ π`. -/
theorem model_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (model z).re ∧ (model z).im ≤ 0 ∧ (model z).re - (model z).im ≤ π := by
  obtain ⟨h1, h2⟩ := abs_re_le_height hz
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩ <;> simp only [model] <;> nlinarith

theorem model_injOn : InjOn model {z | ‖z‖ ≤ 1} := by
  intro z hz w hw h
  have hπ := Real.pi_ne_zero
  have e1 : π * (√(heightSq z) + z.re) / 2 = π * (√(heightSq w) + w.re) / 2 :=
    congrArg Complex.re h
  have e2 : π * (z.re - √(heightSq z)) / 2 = π * (w.re - √(heightSq w)) / 2 :=
    congrArg Complex.im h
  have hre : z.re = w.re := mul_left_cancel₀ hπ (by linarith)
  have hS : √(heightSq z) = √(heightSq w) := mul_left_cancel₀ hπ (by linarith)
  have hA : heightSq z = heightSq w := by
    rw [← sq_sqrt_heightSq hz, ← sq_sqrt_heightSq hw, hS]
  refine Complex.ext hre ?_
  rcases eq_or_ne (√(1 - z.re ^ 2)) 0 with h0 | h0
  · have a := abs_im_le hz
    have b := abs_im_le hw
    rw [h0, abs_nonpos_iff] at a
    rw [← hre, h0, abs_nonpos_iff] at b
    rw [a, b]
  · unfold heightSq at hA
    rw [← hre] at hA
    exact mul_right_cancel₀ h0 (by linarith)

/-- On the upper half circle a coordinate vanishes. -/
theorem model_upper {z : ℂ} (hz : ‖z‖ = 1) (hy : 0 ≤ z.im) :
    (z.re ≤ 0 → (model z).re = 0 ∧ (model z).im = π * z.re) ∧
      (0 ≤ z.re → (model z).im = 0 ∧ (model z).re = π * z.re) := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at h
  have hs : √(1 - z.re ^ 2) = z.im := by
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hy]
  have hA : √(heightSq z) = |z.re| := by
    rw [heightSq, hs, show (1 + z.re ^ 2 - z.im * z.im) / 2 = z.re ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  refine ⟨fun hx => ?_, fun hx => ?_⟩ <;>
    (refine ⟨?_, ?_⟩ <;> simp only [model, hA]) <;>
    first
    | (rw [abs_of_nonpos hx]; ring)
    | (rw [abs_of_nonneg hx]; ring)

/-- On the lower half circle the image is on the long side. -/
theorem model_lower {z : ℂ} (hz : ‖z‖ = 1) (hy : z.im ≤ 0) : (model z).re - (model z).im = π := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at h
  have hs : √(1 - z.re ^ 2) = -z.im := by
    rw [show 1 - z.re ^ 2 = (-z.im) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  have hA : √(heightSq z) = 1 := by
    rw [heightSq, hs, show (1 + z.re ^ 2 - z.im * -z.im) / 2 = 1 by linarith, Real.sqrt_one]
  simp only [model, hA]
  ring

/-- An interior point of the disc has its image in the open triangle. -/
theorem model_interior {z : ℂ} (hz : ‖z‖ < 1) :
    0 < 1 - z.re ^ 2 ∧ 0 < heightSq z ∧
      0 < (model z).re ∧ (model z).im < 0 ∧ (model z).re - (model z).im < π := by
  have hn : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have hy : |z.im| < √(1 - z.re ^ 2) :=
    (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have hs := sq_sqrt_re hz.le
  have hx : 0 < 1 - z.re ^ 2 := by nlinarith
  have hA : z.re ^ 2 < heightSq z ∧ heightSq z < 1 := by
    constructor <;> unfold heightSq <;> nlinarith
  have hS1 : |z.re| < √(heightSq z) := by
    refine (Real.lt_sqrt (abs_nonneg _)).2 ?_
    rw [sq_abs]
    exact hA.1
  have hS2 : √(heightSq z) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  obtain ⟨h3, h4⟩ := abs_lt.1 hS1
  have hπ := Real.pi_pos
  refine ⟨hx, by linarith [sq_nonneg z.re], ?_, ?_, ?_⟩ <;> simp only [model] <;> nlinarith

/-- Every point of the open triangle is the image of an interior point. -/
theorem exists_model_eq {w : ℂ} (h1 : 0 < w.re) (h2 : w.im < 0) (h3 : w.re - w.im < π) :
    ∃ z, ‖z‖ < 1 ∧ model z = w := by
  have hπ := Real.pi_pos
  set x := (w.re + w.im) / π with hxd
  set S := (w.re - w.im) / π with hSd
  have hS0 : 0 < S := div_pos (by linarith) hπ
  have hS1 : S < 1 := (div_lt_one hπ).2 h3
  have hxS : -S < x ∧ x < S := by
    constructor
    · rw [hxd, hSd, ← neg_div]; exact div_lt_div_of_pos_right (by linarith) hπ
    · exact div_lt_div_of_pos_right (by linarith) hπ
  have hx2 : x ^ 2 < S ^ 2 := by nlinarith
  have hS2 : S ^ 2 < 1 := by nlinarith
  set r := √(1 - x ^ 2) with hr
  have hr2 : r ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  let y := (1 + x ^ 2 - 2 * S ^ 2) / r
  have hy : y * r = 1 + x ^ 2 - 2 * S ^ 2 := div_mul_cancel₀ _ hr0.ne'
  have hlt : y ^ 2 < r ^ 2 := by
    have : (y * r) ^ 2 < (r ^ 2) ^ 2 := by rw [hy, hr2]; nlinarith
    nlinarith
  refine ⟨⟨x, y⟩, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_lt' one_pos]
    nlinarith
  · have hA : heightSq ⟨x, y⟩ = S ^ 2 := by
      simp only [heightSq, ← hr]
      linarith
    apply Complex.ext <;> simp only [model, hA, Real.sqrt_sq hS0.le] <;>
      rw [hxd, hSd] <;> field_simp <;> ring

theorem continuous_model : Continuous model := by
  have h : model = fun z => ((π * (√(heightSq z) + z.re) / 2 : ℝ) : ℂ) +
      ((π * (z.re - √(heightSq z)) / 2 : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.ext (by simp [model]) (by simp [model])
  have hA : Continuous heightSq := by unfold heightSq; fun_prop
  rw [h]
  fun_prop

theorem image_ball_model : model '' ball 0 1 = openTriangle := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (model_interior (mem_ball_zero_iff.1 hz)).2.2
  · obtain ⟨z, hz, e⟩ := exists_model_eq hw.1 hw.2.1 hw.2.2
    exact ⟨z, mem_ball_zero_iff.2 hz, e⟩

/-- The triangle is open, connected and bounded, and its complement is connected. -/
theorem openTriangle_spec : IsOpen openTriangle ∧ IsConnected openTriangle ∧
    Bornology.IsBounded openTriangle ∧ IsPreconnected openTriangleᶜ := by
  have hr := Complex.continuous_re
  have hi := Complex.continuous_im
  refine ⟨(isOpen_lt continuous_const hr).inter
      ((isOpen_lt hi continuous_const).inter (isOpen_lt (hr.sub hi) continuous_const)), ?_, ?_, ?_⟩
  · rw [← image_ball_model]
    exact ((convex_ball 0 1).isConnected (nonempty_ball.2 one_pos)).image _
      continuous_model.continuousOn
  · rw [← image_ball_model]
    exact (((isCompact_closedBall (0 : ℂ) 1).image continuous_model).isBounded).subset
      (image_mono ball_subset_closedBall)
  · have h : openTriangleᶜ = {w | w.re ≤ 0} ∪ {w | 0 ≤ w.im} ∪ {w | π ≤ w.re - w.im} := by
      ext w
      simp only [openTriangle, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt,
        or_assoc]
    rw [h]
    have c1 : IsPreconnected {w : ℂ | w.re ≤ 0} := (convex_halfSpace_re_le 0).isPreconnected
    have c2 : IsPreconnected {w : ℂ | 0 ≤ w.im} := (convex_halfSpace_im_ge 0).isPreconnected
    have c3 : IsPreconnected {w : ℂ | π ≤ w.re - w.im} :=
      (convex_halfSpace_ge (f := fun w : ℂ => w.re - w.im)
        ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ π).isPreconnected
    refine IsPreconnected.union ⟨0, -(π + 1)⟩ (Or.inl ?_) ?_ (c1.union 0 ?_ ?_ c2) c3 <;>
      simp [mem_ofPred_eq]

/-- The three marked points go to the vertices. -/
theorem model_vertices : model 1 = π ∧ model Complex.I = 0 ∧ model (-1) = -(π * Complex.I) := by
  obtain ⟨h1, h2⟩ := (model_upper (z := 1) (by simp) (by simp)).2 (by simp)
  obtain ⟨h3, h4⟩ := (model_upper (z := Complex.I) (by simp) (by simp)).1 (by simp)
  obtain ⟨h5, h6⟩ := (model_upper (z := -1) (by simp) (by simp)).1 (by simp)
  exact ⟨Complex.ext (by simp [h2]) (by simp [h1]), Complex.ext h3 (by simpa using h4),
    Complex.ext (by simp [h5]) (by simp [h6])⟩

/-- At the centre the model has positive determinant. -/
theorem hasFDerivAt_model_zero : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt model L 0 ∧ 0 < L.det := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM 0 := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM 0 := Complex.imCLM.hasFDerivAt
  have hA := ((((hre.pow 2).const_add (1 : ℝ)).fun_sub
    (him.fun_mul (((hre.pow 2).const_sub (1 : ℝ)).sqrt (by simp)))).const_mul (1 / 2 : ℝ)).sqrt
    (by simp)
  have h1 := ((hA.fun_add hre).const_mul (π / 2))
  have h2 := ((hre.fun_sub hA).const_mul (π / 2))
  have h := (Complex.ofRealCLM.hasFDerivAt.comp 0 h1).fun_add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 h2).mul_const Complex.I)
  refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_), ?_⟩
  · have hA : heightSq z = 1 / 2 * (1 + z.re ^ 2 - z.im * √(1 - z.re ^ 2)) := by
      unfold heightSq; ring
    apply Complex.ext <;>
      simp only [model, hA, Function.comp_apply, Complex.ofRealCLM_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  · rw [HeegaardFloer.ModelDisk.clm_det]
    simp [HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti, Complex.normSq_apply]
    have := mul_pos Real.pi_pos (mul_pos Real.pi_pos (Real.sqrt_pos.2 (zero_lt_two' ℝ)))
    nlinarith

/-- **The conformal triangle.**  A homeomorphism of the closed disc onto the closed triangle,
holomorphic inside, sends `1`, `i`, `-1` to `π`, `0`, `-iπ` and the arcs between them to the
sides. -/
theorem exists_conformal : ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧
    InjOn Φ {z | ‖z‖ ≤ 1} ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = openTriangle ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (Φ z).re ∧ (Φ z).im ≤ 0 ∧ (Φ z).re - (Φ z).im ≤ π) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im →
      (z.re ≤ 0 → (Φ z).re = 0) ∧ (0 ≤ z.re → (Φ z).im = 0)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (Φ z).re - (Φ z).im = π) ∧
    Φ 1 = π ∧ Φ Complex.I = 0 ∧ Φ (-1) = -(π * Complex.I) := by
  obtain ⟨hΩ, -, -, hcc⟩ := openTriangle_spec
  obtain ⟨L, hL, hLdet⟩ := hasFDerivAt_model_zero
  have hcb : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1} := by
    ext z
    exact mem_closedBall_zero_iff
  obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, h1, h2, h3⟩ := exists_conformal_of_embedding
    continuous_model (hcb ▸ model_injOn) (image_ball_model ▸ hΩ) (image_ball_model ▸ hcc) hL hLdet
  obtain ⟨e1, e2, e3⟩ := model_vertices
  refine ⟨Φ, hc, hcb ▸ hi, hd, hb.trans image_ball_model, fun z hz => ?_, fun z hz hy =>
    ⟨fun hx => ?_, fun hx => ?_⟩, fun z hz hy => ?_, h1.trans e1, h2.trans e2, h3.trans e3⟩
  · obtain ⟨w, hw, e⟩ := hcl.le (mem_image_of_mem Φ (mem_closedBall_zero_iff.2 hz))
    exact e ▸ model_mem (mem_closedBall_zero_iff.1 hw)
  · obtain ⟨w, hw, hwy, hwx, e⟩ := (hup z hz hy).2 hx
    exact e ▸ ((model_upper hw hwy).1 hwx).1
  · obtain ⟨w, hw, hwy, hwx, e⟩ := (hup z hz hy).1 hx
    exact e ▸ ((model_upper hw hwy).2 hwx).1
  · obtain ⟨w, hw, hwy, e⟩ := hlow z hz hy
    exact e ▸ model_lower hw hwy

/-- The real linear map which sends `π` to `a` and `-iπ` to `b`. -/
def toVertices (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (π⁻¹ • a) - Complex.imCLM.smulRight (π⁻¹ • b)

theorem toVertices_apply (a b w : ℂ) :
    toVertices a b w = (w.re / π) • a + (-w.im / π) • b := by
  show w.re • (π⁻¹ • a) - w.im • (π⁻¹ • b) = _
  module

theorem det_toVertices (a b : ℂ) :
    (toVertices a b).det = -((starRingEnd ℂ) a * b).im / π ^ 2 := by
  rw [HeegaardFloer.ModelDisk.clm_det]
  simp [HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti, Complex.normSq_apply,
    toVertices]
  field_simp
  ring

/-- The closed triangle is the image of the closed disc. -/
theorem exists_model_eq_of_le {w : ℂ} (h1 : 0 ≤ w.re) (h2 : w.im ≤ 0) (h3 : w.re - w.im ≤ π) :
    w ∈ model '' closedBall 0 1 := by
  have hπ := Real.pi_pos
  have hK : IsClosed (model '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image continuous_model).isClosed
  let c : ℂ := ⟨π / 4, -(π / 4)⟩
  have hlim : Tendsto (fun t : ℝ => w + t • (c - w)) (𝓝[>] 0) (𝓝 w) := by
    have h : Continuous fun t : ℝ => w + t • (c - w) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hK.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  refine image_mono ball_subset_closedBall (image_ball_model.ge ⟨?_, ?_, ?_⟩) <;>
    simp only [c, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
      Complex.sub_im, smul_eq_mul] <;>
    nlinarith [ht.1, ht.2]

/-- **Every triangle is conformal to the disc**: a homeomorphism of the closed disc onto the closed
triangle with vertices `a`, `0`, `b`, in this order round it, holomorphic inside, sends `1`, `i`,
`-1` to the vertices and the arcs between them to the sides. -/
theorem exists_conformal_triangle {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im < 0) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧
      Φ '' ball 0 1 = {w | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ w = s • a + t • b} ∧
      Φ '' closedBall 0 1 = {w | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ w = s • a + t • b} ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (0 ≤ z.re → Φ z ∈ segment ℝ 0 a) ∧
        (z.re ≤ 0 → Φ z ∈ segment ℝ 0 b)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → Φ z ∈ segment ℝ a b) ∧
      Φ 1 = a ∧ Φ Complex.I = 0 ∧ Φ (-1) = b := by
  have hπ := Real.pi_pos
  have hdet : 0 < (toVertices a b).det := by
    rw [det_toVertices]
    exact div_pos (neg_pos.2 h) (by positivity)
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hdet.ne'
  have he : ∀ w, e w = (w.re / π) • a + (-w.im / π) • b := toVertices_apply a b
  have hpt : ∀ s t : ℝ, e ⟨π * s, -(π * t)⟩ = s • a + t • b := fun s t => by
    rw [he, neg_neg, mul_div_cancel_left₀ _ hπ.ne', mul_div_cancel_left₀ _ hπ.ne']
  obtain ⟨hΩ, -, -, hcc⟩ := openTriangle_spec
  obtain ⟨L, hL, hLdet⟩ := hasFDerivAt_model_zero
  have hcb : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1} := by
    ext z
    exact mem_closedBall_zero_iff
  have him : (e ∘ model) '' ball 0 1 = e '' openTriangle := by
    rw [image_comp, image_ball_model]
  obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, h1, h2, h3⟩ := exists_conformal_of_embedding
    (m := e ∘ model) (e.continuous.comp continuous_model)
    (e.injective.comp_injOn (hcb ▸ model_injOn)) (him ▸ e.toHomeomorph.isOpenMap _ hΩ)
    (him ▸ by
      rw [← image_compl_eq e.bijective]
      exact hcc.image _ e.continuous.continuousOn)
    ((toVertices a b).hasFDerivAt.comp 0 hL) (by
      show 0 < LinearMap.det ((toVertices a b).toLinearMap ∘ₗ L.toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos hdet hLdet)
  obtain ⟨e1, e2, e3⟩ := model_vertices
  refine ⟨Φ, hc, hi, hd, ?_, ?_, fun z hz hy => ⟨fun hx => ?_, fun hx => ?_⟩, fun z hz hy => ?_,
    h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · rw [hb, him]
    ext w
    constructor
    · rintro ⟨v, ⟨h4, h5, h6⟩, rfl⟩
      exact ⟨_, _, div_pos h4 hπ, div_pos (neg_pos.2 h5) hπ,
        by rw [← add_div, div_lt_one hπ]; linarith, he v⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨⟨π * s, -(π * t)⟩, ⟨mul_pos hπ hs, neg_lt_zero.2 (mul_pos hπ ht),
        by show π * s - -(π * t) < π; nlinarith⟩, hpt s t⟩
  · rw [hcl]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h4, h5, h6⟩ := model_mem (mem_closedBall_zero_iff.1 hz)
      exact ⟨_, _, div_nonneg h4 hπ.le, div_nonneg (neg_nonneg.2 h5) hπ.le,
        by rw [← add_div, div_le_one hπ]; linarith, he _⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      obtain ⟨z, hz, ez⟩ := exists_model_eq_of_le (w := ⟨π * s, -(π * t)⟩) (mul_nonneg hπ.le hs)
        (neg_nonpos.2 (mul_nonneg hπ.le ht)) (by show π * s - -(π * t) ≤ π; nlinarith)
      exact ⟨z, hz, (congrArg e ez).trans (hpt s t)⟩
  · obtain ⟨w, hw, hwy, hwx, ew⟩ := (hup z hz hy).1 hx
    obtain ⟨h4, h5⟩ := (model_upper hw hwy).2 hwx
    refine ⟨1 - w.re, w.re, sub_nonneg.2 ((Complex.re_le_norm w).trans hw.le), hwx, by ring, ?_⟩
    rw [ew, Function.comp_apply, he, h4, h5, mul_div_cancel_left₀ _ hπ.ne']
    simp
  · obtain ⟨w, hw, hwy, hwx, ew⟩ := (hup z hz hy).2 hx
    obtain ⟨h4, h5⟩ := (model_upper hw hwy).1 hwx
    refine ⟨1 + w.re, -w.re, ?_, neg_nonneg.2 hwx, by ring, ?_⟩
    · linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm w).trans hw.le)]
    · rw [ew, Function.comp_apply, he, h4, h5, neg_div, mul_div_cancel_left₀ _ hπ.ne']
      simp
  · obtain ⟨w, hw, hwy, ew⟩ := hlow z hz hy
    obtain ⟨h4, h5, -⟩ := model_mem hw.le
    refine ⟨_, _, div_nonneg h4 hπ.le, div_nonneg (neg_nonneg.2 h5) hπ.le, ?_, ?_⟩
    · rw [← add_div, ← sub_eq_add_neg, model_lower hw hwy, div_self hπ.ne']
    · rw [ew, Function.comp_apply, he]
  · rw [Function.comp_apply, e1, he]
    simp [hπ.ne']
  · rw [Function.comp_apply, e2, map_zero]
  · rw [Function.comp_apply, e3, he]
    simp [hπ.ne']

end BorderedFloer.ConformalTriangle
