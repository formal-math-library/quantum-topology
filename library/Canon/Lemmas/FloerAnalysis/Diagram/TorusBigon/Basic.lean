/-
Definitions and first lemmas: the torus diagram with two bigons.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The torus diagram with two bigons: definitions and first lemmas
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer

namespace FloerAnalysis.TorusBigon

/-- The circle `x = 0`. -/
noncomputable def lowerCurve (_ : Fin 1) (u : Circle) : AngleTorus := AngleTorus.mk 1 u

/-- The circle `x = sin y`. -/
noncomputable def upperCurve (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk (Circle.exp (u : ℂ).im) u

/-! ### The crossings -/

/-- At a crossing, a function of the form `F - G` on a neighbourhood `U`, with `F` locally
constant off the lower and `G` off the upper set, has vanishing alternating sum. -/
theorem sum_quarter_eq_zero {M : Type*} [TopologicalSpace M] {A B : Set M} {p : M}
    {c : OpenPartialHomeomorph ↥(univ : Set M) ℂ}
    (hc : Manifold3.IsCrossingChart univ A B p c) {φ F G : M → ℤ} {U : Set M} (hU : U ∈ 𝓝 p)
    (hφ : ∀ x ∈ univ \ (A ∪ B), ∀ y ∈ connectedComponentIn (univ \ (A ∪ B)) x, φ y = φ x)
    (heq : ∀ y ∈ U, φ y = F y - G y) (hF : ContinuousOn F (U \ A)) (hG : ContinuousOn G (U \ B))
    (q : ZMod 4 → M) (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0 := by
  classical
  have hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, ContinuousAt (fun z => ((c.symm z : _) : M)) z :=
    fun z hz => continuous_subtype_val.continuousAt.comp
      (c.continuousAt_symm (by rw [hc.target_eq]; exact hz))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      z ∈ Metric.ball (0 : ℂ) 1 ∧ ((c.symm z : _) : M) ∈ U := by
    have h1 := (hs 0 h0).preimage_mem_nhds (t := U) (by simpa only [hc.symm_zero] using hU)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.isOpen_ball.mem_nhds h0) h1)
    exact ⟨ρ, hρ, fun z hz => hsub hz⟩
  -- The point `z` of the half disc sees only one of the two sets.
  have half : ∀ (H : M → ℤ) (C : Set M) (W : Set ℂ), Convex ℝ W → W ⊆ Metric.ball 0 ρ →
      ContinuousOn H (U \ C) → (∀ z ∈ W, ((c.symm z : _) : M) ∉ C) →
      ∀ z ∈ W, ∀ z' ∈ W, H (c.symm z : _) = H (c.symm z' : _) := by
    intro H C W hW hWsub hH hWC z hz z' hz'
    refine (hW.isPreconnected.image (fun z => ((c.symm z : _) : M)) fun x hx =>
      (hs x (hρU x (hWsub hx)).1).continuousWithinAt).constant ?_ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact hH.mono fun _ ⟨x, hx, e⟩ => e ▸ ⟨(hρU x (hWsub hx)).2, hWC x hx⟩
  -- a point of the small disc in the same region as `q j`
  have key : ∀ j : ZMod 4, ∀ z, z ∈ HeegaardFloer.sector j → ‖z‖ < ρ →
      φ (q j) = F (c.symm z : _) - G (c.symm z : _) := by
    intro j z hz hzρ
    have hoff : ∀ w ∈ HeegaardFloer.sector j, ‖w‖ < 1 ∧ w.re ≠ 0 ∧ w.im ≠ 0 := by
      intro w hw
      fin_cases j
      · obtain ⟨a, b, c⟩ := (Manifold3.mem_sector_zero_iff w).1 hw; exact ⟨a, b.ne', c.ne'⟩
      · obtain ⟨a, b, c⟩ := (Manifold3.mem_sector_one_iff w).1 hw; exact ⟨a, b.ne, c.ne'⟩
      · obtain ⟨a, b, c⟩ := (Manifold3.mem_sector_two_iff w).1 hw; exact ⟨a, b.ne, c.ne⟩
      · obtain ⟨a, b, c⟩ := (Manifold3.mem_sector_three_iff w).1 hw; exact ⟨a, b.ne', c.ne⟩
    have hconv : Convex ℝ (HeegaardFloer.sector j) := by
      have hb : Convex ℝ (Metric.ball (0 : ℂ) 1) := convex_ball _ _
      fin_cases j
      · convert (hb.inter (convex_halfSpace_re_gt 0)).inter (convex_halfSpace_im_gt 0) using 1
        ext w; exact (Manifold3.mem_sector_zero_iff w).trans (by simp [and_assoc])
      · convert (hb.inter (convex_halfSpace_re_lt 0)).inter (convex_halfSpace_im_gt 0) using 1
        ext w; exact (Manifold3.mem_sector_one_iff w).trans (by simp [and_assoc])
      · convert (hb.inter (convex_halfSpace_re_lt 0)).inter (convex_halfSpace_im_lt 0) using 1
        ext w; exact (Manifold3.mem_sector_two_iff w).trans (by simp [and_assoc])
      · convert (hb.inter (convex_halfSpace_re_gt 0)).inter (convex_halfSpace_im_lt 0) using 1
        ext w; exact (Manifold3.mem_sector_three_iff w).trans (by simp [and_assoc])
    have hmem : ∀ w ∈ HeegaardFloer.sector j, ((c.symm w : _) : M) ∈ univ \ (A ∪ B) := by
      intro w hw
      obtain ⟨h1, h2, h3⟩ := hoff w hw
      have hb : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
      exact ⟨mem_univ _, fun h => h.elim (fun h => h3 ((hc.mem_lower_iff hb).1 h))
        fun h => h2 ((hc.mem_upper_iff hb).1 h)⟩
    obtain ⟨w, hw, hwq⟩ := hq j
    rw [← hwq, ← heq _ (hρU z (mem_ball_zero_iff.2 hzρ)).2]
    refine hφ _ (hmem z hz) _ ?_
    exact (hconv.isPreconnected.image (fun z => ((c.symm z : _) : M)) fun x hx =>
      (hs x (mem_ball_zero_iff.2 (hoff x hx).1)).continuousWithinAt).subset_connectedComponentIn
      ⟨z, hz, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx) ⟨w, hw, rfl⟩
  set r := min ρ 1 / 4 with hr
  have hrpos : 0 < r := by positivity
  have hnorm : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → ‖(⟨a, b⟩ : ℂ)‖ < min ρ 1 := fun a b ha hb =>
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
      show |a| + |b| < min ρ 1
      linarith [hr])
  have hlt : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → ‖(⟨a, b⟩ : ℂ)‖ < 1 ∧ ‖(⟨a, b⟩ : ℂ)‖ < ρ :=
    fun a b ha hb => ⟨(hnorm a b ha hb).trans_le (min_le_right _ _),
      (hnorm a b ha hb).trans_le (min_le_left _ _)⟩
  have hr' : |r| ≤ r := (abs_of_pos hrpos).le
  have hr'' : |(-r)| ≤ r := by rw [abs_neg]; exact hr'
  have k0 := key 0 ⟨r, r⟩ ((Manifold3.mem_sector_zero_iff _).2
    ⟨(hlt r r hr' hr').1, hrpos, hrpos⟩) (hlt r r hr' hr').2
  have k1 := key 1 ⟨-r, r⟩ ((Manifold3.mem_sector_one_iff _).2
    ⟨(hlt (-r) r hr'' hr').1, neg_lt_zero.2 hrpos, hrpos⟩) (hlt (-r) r hr'' hr').2
  have k2 := key 2 ⟨-r, -r⟩ ((Manifold3.mem_sector_two_iff _).2
    ⟨(hlt (-r) (-r) hr'' hr'').1, neg_lt_zero.2 hrpos, neg_lt_zero.2 hrpos⟩)
    (hlt (-r) (-r) hr'' hr'').2
  have k3 := key 3 ⟨r, -r⟩ ((Manifold3.mem_sector_three_iff _).2
    ⟨(hlt r (-r) hr' hr'').1, hrpos, neg_lt_zero.2 hrpos⟩) (hlt r (-r) hr' hr'').2
  have hA : ∀ W : Set ℂ, W ⊆ Metric.ball 0 ρ → (∀ z ∈ W, z.im ≠ 0) →
      ∀ z ∈ W, ((c.symm z : _) : M) ∉ A := fun W hW hne z hz h =>
    hne z hz ((hc.mem_lower_iff (hρU z (hW hz)).1).1 h)
  have hB : ∀ W : Set ℂ, W ⊆ Metric.ball 0 ρ → (∀ z ∈ W, z.re ≠ 0) →
      ∀ z ∈ W, ((c.symm z : _) : M) ∉ B := fun W hW hne z hz h =>
    hne z hz ((hc.mem_upper_iff (hρU z (hW hz)).1).1 h)
  have hb : Convex ℝ (Metric.ball (0 : ℂ) ρ) := convex_ball _ _
  have f1 := half F A _ (hb.inter (convex_halfSpace_im_gt 0)) inter_subset_left hF
    (hA _ inter_subset_left fun z hz => ne_of_gt hz.2)
    ⟨r, r⟩ ⟨mem_ball_zero_iff.2 (hlt r r hr' hr').2, hrpos⟩
    ⟨-r, r⟩ ⟨mem_ball_zero_iff.2 (hlt (-r) r hr'' hr').2, hrpos⟩
  have f2 := half F A _ (hb.inter (convex_halfSpace_im_lt 0)) inter_subset_left hF
    (hA _ inter_subset_left fun z hz => ne_of_lt hz.2)
    ⟨r, -r⟩ ⟨mem_ball_zero_iff.2 (hlt r (-r) hr' hr'').2, neg_lt_zero.2 hrpos⟩
    ⟨-r, -r⟩ ⟨mem_ball_zero_iff.2 (hlt (-r) (-r) hr'' hr'').2, neg_lt_zero.2 hrpos⟩
  have g1 := half G B _ (hb.inter (convex_halfSpace_re_gt 0)) inter_subset_left hG
    (hB _ inter_subset_left fun z hz => ne_of_gt hz.2)
    ⟨r, r⟩ ⟨mem_ball_zero_iff.2 (hlt r r hr' hr').2, hrpos⟩
    ⟨r, -r⟩ ⟨mem_ball_zero_iff.2 (hlt r (-r) hr' hr'').2, hrpos⟩
  have g2 := half G B _ (hb.inter (convex_halfSpace_re_lt 0)) inter_subset_left hG
    (hB _ inter_subset_left fun z hz => ne_of_lt hz.2)
    ⟨-r, r⟩ ⟨mem_ball_zero_iff.2 (hlt (-r) r hr'' hr').2, neg_lt_zero.2 hrpos⟩
    ⟨-r, -r⟩ ⟨mem_ball_zero_iff.2 (hlt (-r) (-r) hr'' hr'').2, neg_lt_zero.2 hrpos⟩
  rw [Manifold3.sum_neg_one_pow_mul_quarter fun j => φ (q j), k0, k1, k2, k3, f1, f2, g1, g2]
  ring

/-! ### The curves -/

/-- The lower circle has velocity `i`. -/
theorem velocity_lowerCurve (i : Fin 1) (s : Circle) :
    HeegaardFloer.velocity (lowerCurve i) s = Complex.I :=
  AngleTorus.deriv_chartAt_snd 1 s

/-- The upper circle is, near a parameter, the projection of the graph of the sine. -/
theorem upperCurve_exp (i : Fin 1) (a θ : ℝ) :
    upperCurve i (Circle.exp (a + θ)) =
      AngleTorus.proj ((Real.sin (a + θ) : ℂ) + ((a + θ : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add]
  simp only [upperCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the upper circle at `e^{iy}` is `cos y + i`. -/
theorem velocity_upperCurve (i : Fin 1) (s : Circle) :
    HeegaardFloer.velocity (upperCurve i) s = ((s : ℂ).re : ℂ) + Complex.I := by
  have h : HasDerivAt (fun θ : ℝ => (Real.sin ((s : ℂ).arg + θ) : ℂ) +
      (((s : ℂ).arg + θ : ℝ) : ℂ) * Complex.I) (((s : ℂ).re : ℂ) + Complex.I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ).arg + θ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add _
    have h2 := h1.sin.ofReal_comp.add (h1.ofReal_comp.mul_const Complex.I)
    have e : Real.cos (s : ℂ).arg = (s : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero s), Circle.norm_coe, div_one]
    simpa [e, Pi.add_def] using h2
  refine AngleTorus.deriv_chartAt_of_eq_proj (fun θ => ?_) h
  rw [← upperCurve_exp i, Circle.exp_add, Circle.exp_arg]

/-- Where the two circles meet, their velocities are a real basis. -/
theorem velocity_cross (i j : Fin 1) {s t : Circle} (h : lowerCurve i s = upperCurve j t) :
    (starRingEnd ℂ (HeegaardFloer.velocity (lowerCurve i) s) *
      HeegaardFloer.velocity (upperCurve j) t).im ≠ 0 := by
  rw [velocity_lowerCurve, velocity_upperCurve]
  have him : (t : ℂ).im = 0 := by
    have h1 : (1 : Circle) = Circle.exp (t : ℂ).im := congrArg Prod.fst h
    have h2 := (Complex.abs_im_le_norm (t : ℂ)).trans_eq (Circle.norm_coe t)
    rw [abs_le] at h2
    have h3 := congrArg (fun u : Circle => (u : ℂ).arg) h1
    simp only [Circle.arg_exp (show -π < (t : ℂ).im from
        (neg_lt_neg (lt_of_le_of_lt (by norm_num) Real.pi_gt_three)).trans_le h2.1)
      (show (t : ℂ).im ≤ π from (h2.2.trans (by norm_num)).trans Real.pi_gt_three.le)] at h3
    simpa using h3.symm
  have hre : (t : ℂ).re ≠ 0 := fun h0 => Circle.coe_ne_zero t (Complex.ext h0 him)
  simpa using hre

end FloerAnalysis.TorusBigon
