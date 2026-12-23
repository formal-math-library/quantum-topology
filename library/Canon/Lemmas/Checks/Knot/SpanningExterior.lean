import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.EdgeFunction
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A spanning surface in the exterior of its link

A spanning surface of a link is defined as a surface with boundary the link. The other usual form
takes a surface in the exterior of the link that meets every meridian of the boundary tori in one
point. The first form gives the second: a spanning surface meets the boundary of every thin enough
tube in closed curves that meet each meridian in exactly one point.

## Main results

* `Checks.SpanningExterior.eventually_existsUnique_meridian`
* `Checks.SpanningExterior.exists_boundaryCurve`
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SpanningExterior

/-- A map of the plane that is close to the identity carries exactly one point of every small circle
about the origin into the half-line of the nonnegative real numbers. -/
theorem existsUnique_norm_eq {g : ℂ → ℂ} {ρ : ℝ} (h0 : g 0 = 0)
    (hg : ∀ w ∈ ball (0 : ℂ) ρ, ∀ w' ∈ ball (0 : ℂ) ρ, ‖g w - g w' - (w - w')‖ ≤ 1 / 4 * ‖w - w'‖)
    {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃! u : Circle, (g (r * u)).im = 0 ∧ 0 ≤ (g (r * u)).re := by
  have hnorm : ∀ u : Circle, ‖(r * u : ℂ)‖ = r := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hmem : ∀ u : Circle, (r * u : ℂ) ∈ ball (0 : ℂ) ρ := fun u => by
    rw [mem_ball_zero_iff, hnorm]
    exact hrρ
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (hr.trans hrρ)
  have hnear : ∀ u : Circle, ‖g (r * u) - r * u‖ ≤ r / 4 := fun u => by
    have h := hg _ (hmem u) 0 hz
    rw [h0, sub_zero, sub_zero, hnorm] at h
    linarith
  have hre : ∀ u : Circle, |(g (r * u)).re - (r * u : ℂ).re| ≤ r / 4 := fun u =>
    (Complex.abs_re_le_norm _).trans (hnear u)
  have him : ∀ u : Circle, |(g (r * u)).im - (r * u : ℂ).im| ≤ r / 4 := fun u =>
    (Complex.abs_im_le_norm _).trans (hnear u)
  have hsq : ∀ u : Circle, (r * u : ℂ).re ^ 2 + (r * u : ℂ).im ^ 2 = r ^ 2 := fun u => by
    have h := Complex.sq_norm (r * u : ℂ)
    rw [hnorm, Complex.normSq_apply] at h
    linarith
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hcont : ContinuousOn (fun θ : ℝ => (g (r * Circle.exp θ)).im)
        (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
      have hgc : ContinuousOn g (ball 0 ρ) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun w hw w' hw' => ?_).continuousOn
        have h := hg w hw w' hw'
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : ‖g w - g w'‖ ≤ ‖g w - g w' - (w - w')‖ + ‖w - w'‖ := by
          simpa using norm_add_le (g w - g w' - (w - w')) (w - w')
        have h2 := norm_nonneg (w - w')
        push_cast
        linarith
      refine (Complex.continuous_im.comp_continuousOn (hgc.comp (f := fun θ : ℝ =>
        (r * Circle.exp θ : ℂ)) (by fun_prop) fun θ _ => hmem _))
    have h1 : (0 : ℝ) ∈ Icc (g (r * Circle.exp (-(Real.pi / 2)))).im
        (g (r * Circle.exp (Real.pi / 2))).im := by
      have ha := him (Circle.exp (-(Real.pi / 2)))
      have hb := him (Circle.exp (Real.pi / 2))
      have hca : (r * Circle.exp (-(Real.pi / 2)) : ℂ).im = -r := by
        rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
          Real.sin_pi_div_two]
        ring
      have hcb : (r * Circle.exp (Real.pi / 2) : ℂ).im = r := by
        rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Real.sin_pi_div_two, mul_one]
      rw [hca] at ha
      rw [hcb] at hb
      have ha' := abs_le.1 ha
      have hb' := abs_le.1 hb
      constructor <;> linarith
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hcont h1
    have hcos : 0 ≤ (r * Circle.exp θ : ℂ).re := by
      rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc hθ)
    refine ⟨Circle.exp θ, hθ0, ?_⟩
    have h2 := abs_le.1 (him (Circle.exp θ))
    have h3 := abs_le.1 (hre (Circle.exp θ))
    have h4 := hsq (Circle.exp θ)
    simp only at hθ0
    rw [hθ0] at h2
    nlinarith
  · rintro u v ⟨hu0, hu⟩ ⟨hv0, hv⟩
    set a : ℂ := r * u
    set b : ℂ := r * v
    have h := hg a (hmem u) b (hmem v)
    have hab : ‖a - b‖ ≤ 4 / 3 * |(g a).re - (g b).re| := by
      have h1 : g a - g b = (((g a).re - (g b).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hu0, hv0]
      have h2 : ‖a - b‖ ≤ ‖g a - g b‖ + ‖g a - g b - (a - b)‖ := by
        simpa using norm_sub_le (g a - g b) (g a - g b - (a - b))
      rw [h1, Complex.norm_real, Real.norm_eq_abs, ← h1] at h2
      linarith
    have hhalf : ∀ w : Circle, (g (r * w)).im = 0 → 0 ≤ (g (r * w)).re → r / 2 ≤ (r * w : ℂ).re ∧
        |(r * w : ℂ).im| ≤ r / 4 := by
      intro w hw0 hw
      have h2 := him w
      have h3 := abs_le.1 (hre w)
      have h4 := hsq w
      rw [hw0, zero_sub, abs_neg] at h2
      refine ⟨?_, h2⟩
      have h5 := abs_le.1 h2
      by_contra hlt
      nlinarith
    obtain ⟨ha1, ha2⟩ := hhalf u hu0 hu
    obtain ⟨hb1, hb2⟩ := hhalf v hv0 hv
    have hx := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
    have hy := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
    simp only [Complex.sub_re, Complex.sub_im, hu0, hv0] at hx hy
    have hab2 : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2 := (hsq u).trans (hsq v).symm
    have hs : (g a).re = (g b).re := by
      set d := |(g a).re - (g b).re| with hd
      have h6 : 2 / 3 * d ≤ |a.re - b.re| := by
        have h := abs_sub_abs_le_abs_sub ((g a).re - (g b).re) (a.re - b.re)
        have h' := abs_le.2 hx
        linarith
      have h7 : |a.im - b.im| ≤ d / 3 := by
        have h' := abs_le.2 hy
        rw [sub_self, zero_sub, abs_neg] at h'
        linarith
      have h8 : |a.im + b.im| ≤ r / 2 := (abs_add_le _ _).trans (by linarith)
      have h9 : r ≤ |a.re + b.re| := (by linarith : r ≤ a.re + b.re).trans (le_abs_self _)
      have h10 : |a.re - b.re| * |a.re + b.re| = |a.im - b.im| * |a.im + b.im| := by
        rw [← abs_mul, ← abs_mul, ← abs_neg]
        congr 1
        linarith
      have hd0 : 0 ≤ d := abs_nonneg _
      have h11 : 2 / 3 * d * r ≤ |a.re - b.re| * |a.re + b.re| :=
        mul_le_mul h6 h9 hr.le (abs_nonneg _)
      have h12 : |a.im - b.im| * |a.im + b.im| ≤ d / 3 * (r / 2) :=
        mul_le_mul h7 h8 (abs_nonneg _) (by positivity)
      have h13 : d = 0 := by nlinarith
      exact sub_eq_zero.1 (abs_eq_zero.1 h13)
    have : a = b := by
      rw [hs, sub_self, abs_zero, mul_zero] at hab
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hab)
    exact Circle.coe_injective (mul_left_cancel₀ (by exact_mod_cast hr.ne') this)

/-- The preceding lemma for a family of maps of the plane which fix the origin, near a parameter at
which the differential along the plane is injective. -/
theorem exists_eventually_existsUnique {H : ℝ × ℂ → ℂ} {D : ℝ × ℂ →L[ℝ] ℂ} {t₀ : ℝ}
    (hH : HasStrictFDerivAt H D (t₀, 0)) (hD : ∀ w, D (0, w) = 0 → w = 0)
    (h0 : ∀ᶠ t in 𝓝 t₀, H (t, 0) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ t in 𝓝 t₀, ∀ r : ℝ, r ∈ Ioo 0 ρ →
      ∃! u : Circle, (H (t, r * u)).im = 0 ∧ 0 ≤ (H (t, r * u)).re := by
  let B₀ : ℂ →ₗ[ℝ] ℂ := D.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ ℂ
  have hB₀ : Function.Injective B₀ := (injective_iff_map_eq_zero B₀).2 fun w hw => hD w hw
  let B : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo B₀ hB₀).toContinuousLinearEquiv
  have hB : ∀ w, B w = D (0, w) := fun w => rfl
  let c : ℂ := B.symm 1
  have hc : c ≠ 0 := fun h => one_ne_zero (B.symm.injective (h.trans (map_zero _).symm))
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  -- the maps are close to their differential at the origin
  have hε : 0 < (1 / (4 * (‖(B.symm : ℂ →L[ℝ] ℂ)‖₊ + 1)) : NNReal) := by positivity
  obtain ⟨S, hS, hap⟩ := hH.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h0, Metric.ball_mem_nhds t₀ hδ] with t ht0 ht r hr
  have hmem : ∀ w ∈ ball (0 : ℂ) δ, (t, w) ∈ S := fun w hw =>
    hball (by rw [← ball_prod_same]; exact ⟨ht, hw⟩)
  have hmul : ∀ w ∈ ball (0 : ℂ) (δ / ‖c‖), c * w ∈ ball (0 : ℂ) δ := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, mul_comm]
    exact (lt_div_iff₀ hcn).1 hw
  let g : ℂ → ℂ := fun w => c⁻¹ * B.symm (H (t, c * w))
  have hg0 : g 0 = 0 := by simp [g, ht0]
  have hg : ∀ w ∈ ball (0 : ℂ) (δ / ‖c‖), ∀ w' ∈ ball (0 : ℂ) (δ / ‖c‖),
      ‖g w - g w' - (w - w')‖ ≤ 1 / 4 * ‖w - w'‖ := by
    intro w hw w' hw'
    have h := hap _ (hmem _ (hmul w hw)) _ (hmem _ (hmul w' hw'))
    have he : g w - g w' - (w - w') = c⁻¹ * B.symm (H (t, c * w) - H (t, c * w') -
        D ((t, c * w) - (t, c * w'))) := by
      have h2 : c⁻¹ * (c * w - c * w') = w - w' := by rw [← mul_sub, inv_mul_cancel_left₀ hc]
      rw [Prod.mk_sub_mk, sub_self, ← hB, map_sub, map_sub, B.symm_apply_apply, mul_sub, h2,
        mul_sub]
    have hsub : ‖((t, c * w) - (t, c * w') : ℝ × ℂ)‖ = ‖c‖ * ‖w - w'‖ := by
      rw [Prod.mk_sub_mk, sub_self, ← mul_sub, Prod.norm_mk, norm_zero, norm_mul,
        max_eq_right (by positivity)]
    rw [hsub] at h
    rw [he, norm_mul, norm_inv]
    have h1 := (B.symm : ℂ →L[ℝ] ℂ).le_opNorm_of_le h
    set N : ℝ := ‖(B.symm : ℂ →L[ℝ] ℂ)‖
    have hN : 0 ≤ N := norm_nonneg _
    have h3 : ((1 / (4 * (‖(B.symm : ℂ →L[ℝ] ℂ)‖₊ + 1)) : NNReal) : ℝ) = 1 / (4 * (N + 1)) := by
      push_cast
      rfl
    rw [h3] at h1
    have h4 : N * (1 / (4 * (N + 1)) * (‖c‖ * ‖w - w'‖)) ≤ 1 / 4 * (‖c‖ * ‖w - w'‖) := by
      have h5 : N * (1 / (4 * (N + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    refine (mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- the half-line of the real numbers is kept
  have hreal : ∀ z : ℂ, (z.im = 0 ∧ 0 ≤ z.re) ↔
      ((c⁻¹ * B.symm z).im = 0 ∧ 0 ≤ (c⁻¹ * B.symm z).re) := by
    have hs : ∀ s : ℝ, c⁻¹ * B.symm (s : ℂ) = s := fun s => by
      have h1 : (s : ℂ) = s • (1 : ℂ) := by simp
      rw [h1, map_smul]
      show c⁻¹ * (s • c) = s • 1
      rw [mul_smul_comm, inv_mul_cancel₀ hc]
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : z = (z.re : ℂ) := Complex.ext rfl h1
      rw [h3, hs]
      exact ⟨Complex.ofReal_im _, h2⟩
    · rintro ⟨h1, h2⟩
      set s : ℝ := (c⁻¹ * B.symm z).re
      have h3 : c⁻¹ * B.symm z = c⁻¹ * B.symm (s : ℂ) :=
        (Complex.ext rfl h1 : c⁻¹ * B.symm z = (s : ℂ)).trans (hs s).symm
      have h4 : z = (s : ℂ) := B.symm.injective (mul_left_cancel₀ (inv_ne_zero hc) h3)
      rw [h4]
      exact ⟨Complex.ofReal_im _, h2⟩
  let v : Circle := ⟨c / ‖c‖, by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [hcn.ne']⟩
  have key := existsUnique_norm_eq (r := r / ‖c‖) hg0 hg (div_pos hr.1 hcn)
    ((div_lt_div_iff_of_pos_right hcn).2 hr.2)
  refine ((Equiv.mulLeft v).existsUnique_congr fun {u} => ?_).1 key
  have h1 : (r * ((v * u : Circle) : ℂ)) = c * (((r / ‖c‖ : ℝ) : ℂ) * u) := by
    rw [Circle.coe_mul]
    show (r : ℂ) * (c / ‖c‖ * u) = _
    push_cast
    ring
  rw [Equiv.coe_mulLeft, h1]
  exact (hreal _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {F : Set M}

/-- Near a point of the link a spanning surface meets each short meridian in exactly one point. -/
theorem exists_eventually_existsUnique_meridian (hF : L.IsSpanningSurface F) (T : Knot.Tube L)
    (i : Fin n) (t₀ : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ t in 𝓝 t₀, ∀ r : ℝ, r ∈ Ioo 0 ρ → ∃! u : Circle, T i (t, r * u) ∈ F := by
  have hcar : ∀ t, T i (t, 0) ∈ L.carrier := fun t => by
    rw [T.core]
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨φ, hφ, hp, h1, h2⟩ := hF.2.2.2 (T i (t₀, 0)) (hcar t₀)
  have hedge : Manifold.IsEdgeChart F L.carrier φ := ⟨hφ, h1, h2⟩
  have hTc : Continuous (T i) := (T.contMDiff_self i).continuous
  -- the tube in the chart
  let Θ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q => φ (T i q)
  have hΘ : ContDiffAt ℝ ∞ Θ (t₀, 0) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_of_mem_maximalAtlas hφ hp).comp (t₀, 0) (T.contMDiff_self i (t₀, 0))
  let A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ Θ (t₀, 0)
  have hA : Function.Injective A := by
    have hφd : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    have h3 : A = (mfderiv (𝓡 3) (𝓡 3) φ (T i (t₀, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t₀, 0)) := by
      rw [← mfderiv_comp (t₀, 0) (hφd.mdifferentiableAt hp)
        ((T.contMDiff_self i).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    rw [h3]
    exact (hφd.mfderiv_injective hp).comp (T.mfderiv_self_injective i (t₀, 0))
  let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 1) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
  have hlre : ∀ y, (l y).re = y 1 := fun y => by simp [l]
  have hlim : ∀ y, (l y).im = y 0 := fun y => by simp [l]
  have hsrc : ∀ᶠ q in 𝓝 ((t₀, 0) : ℝ × ℂ), T i q ∈ φ.source :=
    hTc.continuousAt.eventually (φ.open_source.mem_nhds hp)
  have hH : HasStrictFDerivAt (fun q => l (Θ q)) (l.comp A) (t₀, 0) :=
    l.hasStrictFDerivAt.comp _ (hΘ.hasStrictFDerivAt (by simp))
  have h0 : ∀ᶠ t in 𝓝 t₀, l (Θ (t, 0)) = 0 := by
    have h3 : ∀ᶠ t in 𝓝 t₀, T i (t, 0) ∈ φ.source :=
      (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually hsrc
    filter_upwards [h3] with t ht
    have h4 := hedge.apply_of_mem_edge ht (hcar t)
    exact Complex.ext ((hlre _).trans h4.2) ((hlim _).trans h4.1)
  have hcore : l (A (1, 0)) = 0 := by
    have h3 : HasDerivAt (fun t : ℝ => l (Θ (t, 0))) (l.comp A (1, 0)) t₀ :=
      hH.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ)))
    exact h3.unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq h0)
  have hthree : ∀ y, l y = 0 → y = y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro y hy
    have h3 := hlre y
    have h4 := hlim y
    rw [hy] at h3 h4
    ext j
    fin_cases j
    · simpa using h4.symm
    · simpa using h3.symm
    · simp
  have hD : ∀ w, l.comp A (0, w) = 0 → w = 0 := by
    intro w hw
    have h3 := hthree _ hcore
    have h4 := hthree (A (0, w)) hw
    have h5 : A ((A (0, w)) 2, -((A (1, 0)) 2 • w)) = A 0 := by
      have h6 : (((A (0, w)) 2, -((A (1, 0)) 2 • w)) : ℝ × ℂ) =
          (A (0, w)) 2 • ((1, 0) : ℝ × ℂ) - (A (1, 0)) 2 • ((0, w) : ℝ × ℂ) := by
        simp
      rw [h6, map_sub, map_smul, map_smul, map_zero, sub_eq_zero]
      conv_lhs => rw [h3]
      conv_rhs => rw [h4]
      rw [smul_smul, smul_smul, mul_comm]
    have h7 : (A (0, w)) 2 = 0 := congrArg Prod.fst (hA h5)
    rw [h7, zero_smul] at h4
    exact congrArg Prod.snd (hA (h4.trans (map_zero A).symm))
  obtain ⟨ρ, hρ, hev⟩ := exists_eventually_existsUnique hH hD h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hsrc
  refine ⟨min ρ δ, lt_min hρ hδ, ?_⟩
  filter_upwards [hev, Metric.ball_mem_nhds t₀ hδ] with t ht htδ r hr
  have h3 := ht r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  refine (Equiv.refl Circle).existsUnique_congr (fun {u} => ?_) |>.1 h3
  have h4 : T i (t, r * u) ∈ φ.source := by
    refine hball ?_
    rw [← ball_prod_same]
    refine ⟨htδ, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_right _ _)
  rw [hlre, hlim]
  exact ⟨fun h => hedge.mem_of_apply h4 h.1 h.2, fun h => hedge.apply_of_mem h4 h⟩

/-- **A spanning surface meets every meridian in one point.** For every tube of the link and all
small radii, each meridian circle of that radius meets the spanning surface in exactly one point. -/
theorem eventually_existsUnique_meridian (hF : L.IsSpanningSurface F) (T : Knot.Tube L) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (i : Fin n) (t : ℝ), ∃! u : Circle, T i (t, r * u) ∈ F := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r : ℝ, r ∈ Ioo 0 ρ →
      ∃! u : Circle, T i (t, r * u) ∈ F := by
    refine isCompact_Icc.induction_on ⟨1, one_pos, fun t ht => absurd ht (notMem_empty t)⟩
      (fun s s' hs ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, fun t ht => h t (hs ht)⟩)
      (fun s s' ⟨ρ, hρ, h⟩ ⟨ρ', hρ', h'⟩ => ⟨min ρ ρ', lt_min hρ hρ', fun t ht r hr => ?_⟩)
      fun t₀ _ => ?_
    · exact ht.elim (fun ht => h t ht r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
        fun ht => h' t ht r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    · obtain ⟨ρ, hρ, h⟩ := exists_eventually_existsUnique_meridian hF T i t₀
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ρ, hρ, fun t ht => ht⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr t
  have hper : Function.Periodic (fun (t : ℝ) (w : ℂ) => T i (t, w)) (2 * Real.pi) :=
    fun t => funext fun w => T.periodic i t w
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  simp only [congrFun hst]
  exact h s (Ico_subset_Icc_self hs) r hr

/-- The part of a spanning surface on the boundary of a thin tube consists of one closed curve on
each torus, which runs once along the component of the link. -/
theorem exists_boundaryCurve [T2Space M] (hF : L.IsSpanningSurface F) (T : Knot.Tube L) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ z : Fin n → ℝ → Circle, ∀ i, Continuous (z i) ∧
      (∀ t, z i (t + 2 * Real.pi) = z i t) ∧
        ∀ t (u : Circle), T i (t, r * u) ∈ F ↔ u = z i t := by
  filter_upwards [eventually_existsUnique_meridian hF T] with r hr
  choose z hz hu using fun i t => hr i t
  have hiff : ∀ i t (u : Circle), T i (t, r * u) ∈ F ↔ u = z i t := fun i t u =>
    ⟨hu i t u, fun h => h ▸ hz i t⟩
  refine ⟨z, fun i => ⟨continuous_iff_isClosed.2 fun C hC => ?_, fun t => ?_, hiff i⟩⟩
  · have hg : IsClosed {p : ℝ × Circle | T i (p.1, r * p.2) ∈ F} :=
      hF.1.isClosed.preimage ((T.contMDiff_self i).continuous.comp (by fun_prop))
    have h := isClosedMap_fst_of_compactSpace _ (hg.inter (hC.preimage continuous_snd))
    convert h using 1
    ext t
    constructor
    · exact fun ht => ⟨(t, z i t), ⟨hz i t, ht⟩, rfl⟩
    · rintro ⟨⟨t, u⟩, ⟨h1, h2⟩, rfl⟩
      exact (hiff i t u).1 h1 ▸ h2
  · exact (hu i t _ (by simpa only [T.periodic] using hz i (t + 2 * Real.pi)))

end Checks.SpanningExterior

end
