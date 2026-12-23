/-
Families of solutions on a half disc are smooth up to the edge.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.EdgeDerivative
import Canon.Lemmas.Analysis.HolomorphicDisc.SlideFamily
import Canon.Lemmas.Analysis.SemilinearFlow.EdgeSmoothness

/-!
# Families of solutions are smooth up to the edge

Let `ζ x` be solutions of quasilinear Cauchy-Riemann equations on a half disc, which depend smoothly
on a parameter `x` as maps with differential in `L⁴`.  Then `ζ x t` is a smooth function of `x` and
`t`, up to the edge.

## Main definitions

* `HolomorphicDisc.edgeDeriv`: the derivative across the edge which the equation gives.

## Main results

* `HolomorphicDisc.IsSolutionFamily.exists_contDiffOn`: solutions are smooth functions of `x` and
  `t`.
* `HolomorphicDisc.IsSolutionFamily.eq_zero_of_contDiffOn`: they solve the equation at each point
  where they are smooth.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The coefficient of the derivative across the edge. -/
def edgePart (L : (ℂ →L[ℝ] W) × ℝ →L[ℝ] W) : W →L[ℝ] W := L ∘L inl ℝ _ _ ∘L smulRightL ℝ ℂ W reCLM

/-- The derivative across the edge which the equation `L (a, 1) = 0` gives for `a I = v`. -/
def edgeDeriv (L : (ℂ →L[ℝ] W) × ℝ →L[ℝ] W) (v : W) : W :=
  -Ring.inverse (edgePart L) (L (imCLM.smulRight v, 1))

theorem eq_edgeDeriv {L : (ℂ →L[ℝ] W) × ℝ →L[ℝ] W} (hL : IsUnit (edgePart L)) {a : ℂ →L[ℝ] W}
    (h : L (a, 1) = 0) : a 1 = edgeDeriv L (a I) := by
  have h1 : (a, (1 : ℝ)) = (reCLM.smulRight (a 1), 0) + (imCLM.smulRight (a I), 1) := by
    refine Prod.ext (ContinuousLinearMap.ext fun z => ?_) (zero_add _).symm
    show a z = z.re • a 1 + z.im • a I
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h2 : edgePart L (a 1) = -L (imCLM.smulRight (a I), 1) := by
    rw [h1, map_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have h3 : Ring.inverse (edgePart L) (edgePart L (a 1)) = a 1 :=
    congrArg (fun A : W →L[ℝ] W => A (a 1)) (Ring.inverse_mul_cancel _ hL)
  rw [← h3, h2, map_neg, edgeDeriv]

theorem contDiffAt_edgeDeriv [CompleteSpace W] {L : (ℂ →L[ℝ] W) × ℝ →L[ℝ] W}
    (hL : IsUnit (edgePart L)) (v : W) :
    ContDiffAt ℝ ∞ (fun q : ((ℂ →L[ℝ] W) × ℝ →L[ℝ] W) × W => edgeDeriv q.1 q.2) (L, v) := by
  obtain ⟨A, hA⟩ := hL
  have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (W →L[ℝ] W) → W →L[ℝ] W) (edgePart L) :=
    hA ▸ contDiffAt_ringInverse ℝ A
  have h2 : ContDiffAt ℝ ∞ (fun q : ((ℂ →L[ℝ] W) × ℝ →L[ℝ] W) × W => Ring.inverse (edgePart q.1))
      (L, v) := ContDiffAt.comp (g := Ring.inverse)
    (f := fun q : ((ℂ →L[ℝ] W) × ℝ →L[ℝ] W) × W => edgePart q.1) (L, v) h1
      (contDiff_fst.clm_comp contDiff_const).contDiffAt
  exact (h2.clm_apply (contDiff_fst.clm_apply (((smulRightL ℝ ℂ W imCLM).contDiff.comp
    contDiff_snd).prodMk contDiff_const)).contDiffAt).neg

/-- **Families of solutions are smooth up to the edge.** -/
theorem IsSolutionFamily.exists_contDiffOn [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    [FiniteDimensional ℝ W] [CompleteSpace X] {σ : W →L[ℝ] W} (hσn : ∀ x, ‖σ x‖ = ‖x‖)
    (hσ : ∀ x, σ (I • x) = -(I • σ x)) {K : Set ℂ} {ρ : ℝ}
    {c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W} {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (h : IsSolutionFamily σ K ρ c ζ ξ) {t₀ : ℂ}
    (ht₀ : t₀ ∈ K) (ht₀re : 0 ≤ t₀.re) : ∃ r > 0,
      ContDiffOn ℝ ∞ (fun q : X × ℂ => ζ q.1 q.2) (ball 0 r ×ˢ (ball t₀ r ∩ {t | 0 ≤ t.re})) := by
  obtain ⟨r₁, hr₁, F, hF, hFζ⟩ := h.exists_slide_family hσn hσ ht₀
  obtain ⟨hK, -, hρ, hc, hc0, hζ, -, hζ0, -, hE, hc1⟩ := h
  -- the derivative across the edge which the equation gives
  have h1 : ∀ᶠ q in 𝓝 ((0 : X), t₀, (0 : W)), 0 ≤ q.2.1.re →
      q ∈ ball (0 : X) ρ ×ˢ K ×ˢ ball (0 : W) ρ ∧ IsUnit (edgePart (c q)) := by
    have h2 := (isOpen_ball.prod (hK.prod isOpen_ball)).mem_nhds (x := ((0 : X), t₀, (0 : W)))
      ⟨mem_ball_self hρ, ht₀, mem_ball_self hρ⟩
    have h3 : edgePart (c (0, t₀, 0)) = 1 := by
      ext v
      refine (hc0 t₀ ht₀ ht₀re _).trans ?_
      simp [dbar_apply]
    have h4 : ContinuousWithinAt (fun q => edgePart (c q)) {q | 0 ≤ q.2.1.re}
        ((0 : X), t₀, (0 : W)) :=
      ((hc.continuousOn (0, t₀, 0) ⟨mem_ball_self hρ, ht₀re, mem_ball_self hρ⟩)
        |>.mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with q h5 h6
          using ⟨h6.1, h5, h6.2.2⟩)).clm_comp continuousWithinAt_const
    filter_upwards [h2, eventually_nhdsWithin_iff.1 (h4.eventually (Units.isOpen.mem_nhds
      (show IsUnit (edgePart (c (0, t₀, 0))) from h3 ▸ isUnit_one)))]
      with q h5 h6 h7 using ⟨h5, h6 h7⟩
  obtain ⟨r₂, hr₂, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ᶠ x in 𝓝 (0 : X), ‖ζ x‖ < r₂ := by
    refine (hζ.contDiffAt (ball_mem_nhds 0 hρ)).continuousAt.norm.eventually (gt_mem_nhds ?_)
    simpa [hζ0]
  obtain ⟨r₃, hr₃, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨d, hd, hd1, hd2, hd3, hdρ⟩ : ∃ d > 0, 2 * d < r₁ ∧ 2 * d < r₂ ∧ d < r₃ ∧ d < ρ := by
    refine ⟨min (min r₁ r₂) (min r₃ ρ) / 3, by positivity, ?_⟩
    have e1 := min_le_left (min r₁ r₂) (min r₃ ρ)
    have e2 := min_le_right (min r₁ r₂) (min r₃ ρ)
    have e3 := min_le_left r₁ r₂
    have e4 := min_le_right r₁ r₂
    have e5 := min_le_left r₃ ρ
    have e6 := min_le_right r₃ ρ
    have e7 : 0 < min (min r₁ r₂) (min r₃ ρ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  let e : X × ℝ := (0, 1)
  let q (y : X × ℝ) (s : ℝ) (v : W) : X × ℂ × W := (y.1, s + (t₀.im + y.2 : ℝ) * I, v)
  let G (p : ℝ × (X × ℝ) × W × W) : W := edgeDeriv (c (q p.2.1 p.1 p.2.2.1)) p.2.2.2
  let N : Set (ℝ × (X × ℝ) × W × W) := {p | q p.2.1 p.1 p.2.2.1 ∈ ball (0, t₀, 0) r₂}
  have hq : ContDiff ℝ ∞ fun p : ℝ × (X × ℝ) × W × W => q p.2.1 p.1 p.2.2.1 := by
    have h3 : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
    fun_prop
  have hN : IsOpen N := isOpen_ball.preimage hq.continuous
  have hqre (y : X × ℝ) {s : ℝ} (hs : 0 ≤ s) (v : W) : 0 ≤ (q y s v).2.1.re := by simpa [q] using hs
  let j (s : ℝ) : ℂ := s + t₀.im * I
  have hj : Continuous j := by fun_prop
  obtain ⟨a, b, hab, habd, hdab⟩ : ∃ a b : ℝ, a < b ∧ (∀ s ∈ Icc a b, 0 ≤ s ∧ |s - t₀.re| ≤ d) ∧
      ∀ s, 0 ≤ s → |s - t₀.re| < d → s ∈ Icc a b := by
    refine ⟨max 0 (t₀.re - d), t₀.re + d, max_lt (by linarith) (by linarith), fun s hs => ?_,
      fun s hs hsd => ?_⟩
    · have h3 := max_le_iff.1 hs.1
      exact ⟨h3.1, abs_le.2 ⟨by linarith, by linarith [hs.2]⟩⟩
    · have h3 := abs_lt.1 hsd
      exact ⟨max_le hs (by linarith), by linarith⟩
  have hG : ContDiffOn ℝ ∞ G (Icc a b ×ˢ univ ∩ N) := fun p hp => by
    have h3 {p : ℝ × (X × ℝ) × W × W} (hp : p ∈ Icc a b ×ˢ univ ∩ N) :=
      h1 _ hp.2 (hqre p.2.1 (habd _ hp.1.1).1 p.2.2.1)
    have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × (X × ℝ) × W × W => c (q p.2.1 p.1 p.2.2.1))
        (Icc a b ×ˢ univ ∩ N) := hc.comp hq.contDiffOn fun p hp =>
      ⟨(h3 hp).1.1, hqre p.2.1 (habd _ hp.1.1).1 p.2.2.1, (h3 hp).1.2.2⟩
    exact ContDiffAt.comp_contDiffWithinAt
      (g := fun r : ((ℂ →L[ℝ] W) × ℝ →L[ℝ] W) × W => edgeDeriv r.1 r.2) p
      (contDiffAt_edgeDeriv (h3 hp).2 p.2.2.2) ((h4 p hp).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt)
  have hmem {x : X} (hx : ‖x‖ < d) {τ : ℝ} (hτ : |τ| ≤ d) {s : ℝ} (hs : s ∈ Icc a b) :
      (x, τ) ∈ ball (0 : X × ℝ) r₁ ∧ F (x, τ) (j s) = ζ x (s + (t₀.im + τ : ℝ) * I) ∧
        q (x, τ) s (F (x, τ) (j s)) ∈ ball ((0 : X), t₀, (0 : W)) r₂ := by
    have h3 : (x, τ) ∈ ball (0 : X × ℝ) r₁ := by
      rw [mem_ball_zero_iff, Prod.norm_mk]
      exact max_lt (by linarith) (by rw [Real.norm_eq_abs]; linarith)
    have hd (τ : ℝ) : dist (s + (t₀.im + τ : ℝ) * I) t₀ ≤ d + |τ| := by
      rw [dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simpa using (habd s hs).2
    have h4 : F (x, τ) (j s) = ζ x (s + (t₀.im + τ : ℝ) * I) := by
      have h5 := hd 0
      rw [add_zero, abs_zero, add_zero] at h5
      rw [hFζ _ h3 (j s) (h5.trans_lt (by linarith)) (by simpa [j] using (habd s hs).1)]
      congr 1
      push_cast
      ring
    refine ⟨h3, h4, max_lt ?_ (max_lt ((hd τ).trans_lt (by linarith)) ?_)⟩
    · rw [dist_zero_right]
      exact hx.trans (by linarith)
    · rw [dist_zero_right, h4]
      exact ((ζ x).norm_coe_le_norm _).trans_lt (h2 x (mem_ball_zero_iff.2 (hx.trans hd3)))
  have key {x : X} (hx : ‖x‖ < d) {τ : ℝ} (hτ : |τ| < d) {s : ℝ} (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun r : ℝ => ζ x (r + (t₀.im + τ : ℝ) * I))
        (G (s, (x, τ), F (x, τ) (j s), fderiv ℝ F (x, τ) e (j s))) (Icc a b) s := by
    let S (t : ℂ) : Icc a b := projIcc a b hab.le t.re
    let T (t : ℂ) : Icc (-d) d := projIcc (-d) d (by linarith) (t.im - t₀.im)
    have hS : Continuous S := continuous_projIcc.comp continuous_re
    have hT : Continuous T := continuous_projIcc.comp (continuous_im.sub continuous_const)
    let Y (t : ℂ) : X × ℝ := (x, T t)
    have hY : Continuous Y := continuous_const.prodMk (continuous_subtype_val.comp hT)
    have hYm (t : ℂ) := hmem hx (abs_le.2 ⟨(T t).2.1, (T t).2.2⟩) (S t).2
    let g (t : ℂ) : W := G (S t, Y t, F (Y t) (j (S t)), fderiv ℝ F (Y t) e (j (S t)))
    have hjS : Continuous fun t => j (S t) := hj.comp (continuous_subtype_val.comp hS)
    have hFY : Continuous fun t => F (Y t) :=
      hF.continuousOn.comp_continuous hY fun t => (hYm t).1
    have hdF : Continuous fun t => fderiv ℝ F (Y t) e (j (S t)) :=
      (((hF.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp_continuous hY fun t =>
        (hYm t).1).clm_apply continuous_const).eval hjS
    have hg : Continuous g := hG.continuousOn.comp_continuous
      ((continuous_subtype_val.comp hS).prodMk (hY.prodMk ((hFY.eval hjS).prodMk hdF)))
      fun t => ⟨⟨(S t).2, mem_univ _⟩, (hYm t).2.2⟩
    have hU {t : ℂ} (ht : t ∈ Icc a b ×ℂ Ioo (t₀.im - d) (t₀.im + d)) :
        (S t : ℝ) = t.re ∧ (T t : ℝ) = t.im - t₀.im ∧
          q (Y t) (S t) (F (Y t) (j (S t))) = (x, t, ζ x t) := by
      have h3 : (S t : ℝ) = t.re := congrArg Subtype.val (projIcc_of_mem hab.le ht.1)
      have h4 : (T t : ℝ) = t.im - t₀.im := congrArg Subtype.val (projIcc_of_mem _
        ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩)
      have h5 : (S t + (t₀.im + T t : ℝ) * I : ℂ) = t := by
        rw [h3, h4, add_sub_cancel, re_add_im]
      refine ⟨h3, h4, ?_⟩
      simp only [q, Y, (hYm t).2.1, h5]
    have hx' : x ∈ ball 0 ρ := mem_ball_zero_iff.2 (hx.trans hdρ)
    have hτ' : t₀.im + τ ∈ Ioo (t₀.im - d) (t₀.im + d) := by
      have h4 := abs_lt.1 hτ
      exact ⟨by linarith, by linarith⟩
    have hUK {t : ℂ} (ht : t ∈ Icc a b ×ℂ Ioo (t₀.im - d) (t₀.im + d)) :
        t ∈ {t ∈ K | 0 ≤ t.re} ∧ IsUnit (edgePart (c (x, t, ζ x t))) := by
      have h3 := h1 _ (hYm t).2.2 (hqre _ (habd _ (S t).2).1 _)
      rw [(hU ht).2.2] at h3
      exact ⟨⟨h3.1.2.1, (habd _ ht.1).1⟩, h3.2⟩
    have h3 := (hE x hx').hasDerivWithinAt hK (ζ x).continuous hab.le (g := g)
      (fun t ht => (hUK ht).1) hg ?_ hs hτ'
    · have h4 := hU (t := s + (t₀.im + τ : ℝ) * I) ⟨by simpa using hs, by simpa using hτ'⟩
      have h5 : g (s + (t₀.im + τ : ℝ) * I) =
          G (s, (x, τ), F (x, τ) (j s), fderiv ℝ F (x, τ) e (j s)) := by
        simp only [g, Y, h4.1, h4.2.1]
        simp
      rwa [h5] at h3
    · have hsub {t : ℂ} (ht : t ∈ Ioo a b ×ℂ Ioo (t₀.im - d) (t₀.im + d)) :
          t ∈ Icc a b ×ℂ Ioo (t₀.im - d) (t₀.im + d) := ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
      have h4 := (hE x hx').ae_eq_of_hasLineDerivAt hK (ζ x).continuous
        (isOpen_Ioo.reProdIm isOpen_Ioo) (fun t ht => (hUK (hsub ht)).1) hdF.continuousOn (v := I)
        fun t ht => ?_
      · filter_upwards [h4, hc1 x hx'] with t e1 e2 ht
        obtain ⟨e3, e4⟩ := hUK (hsub ht)
        rw [eq_edgeDeriv e4 (e2 e3.1 e3.2), e1 ht, ← (hU (hsub ht)).2.2]
      · have h5 : HasDerivAt (fun ε : ℝ => (x, (T t : ℝ) + ε)) e 0 :=
          (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_add _)
        have h6 : HasFDerivAt F (fderiv ℝ F (Y t)) (x, (T t : ℝ) + 0) := by
          rw [add_zero]
          exact ((hF.contDiffAt (isOpen_ball.mem_nhds (hYm t).1)).differentiableAt
            (by simp)).hasFDerivAt
        have h7 := (BoundedContinuousFunction.evalCLM ℝ (j (S t))).hasFDerivAt.comp_hasDerivAt 0
          (h6.comp_hasDerivAt 0 h5)
        refine HasDerivAt.congr_of_eventuallyEq h7 ?_
        have h8 : |(T t : ℝ) + 0| < d := by
          rw [add_zero, (hU (hsub ht)).2.1]
          exact abs_lt.2 ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
        have h9 : ∀ᶠ ε : ℝ in 𝓝 0, |(T t : ℝ) + ε| < d :=
          (continuous_const.add continuous_id).abs.continuousAt.eventually (gt_mem_nhds h8)
        filter_upwards [h9] with ε hε
        refine Eq.trans ?_ (hmem hx hε.le (S t).2).2.1.symm
        congr 1
        rw [(hU (hsub ht)).1, (hU (hsub ht)).2.1]
        nth_rw 1 [← re_add_im t]
        rw [real_smul]
        push_cast
        ring
  let R : (ℂ →ᵇ W) →L[ℝ] Icc a b →ᵇ W := BoundedContinuousFunction.compContinuousCLM W ℝ
    ⟨fun s => j s, hj.comp continuous_subtype_val⟩
  have hO {y : X × ℝ} (hy : y ∈ ball 0 d) : ‖y.1‖ < d ∧ |y.2| < d := by
    rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hy
  have h3 := contDiffOn_of_hasDerivWithinAt_apply hab (isOpen_ball (x := (0 : X × ℝ)) (ε := d))
    (R.contDiff.comp_contDiffOn (hF.mono (ball_subset_ball (by linarith)))) e hN hG fun y hy s => by
      obtain ⟨h3, h4⟩ := hO hy
      obtain ⟨h5, h6, h7⟩ := hmem h3 h4.le s.2
      have h8 : fderiv ℝ (R ∘ F) y = R ∘L fderiv ℝ F y :=
        (R.hasFDerivAt.comp y ((hF.contDiffAt (isOpen_ball.mem_nhds h5)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
      rw [h8]
      refine ⟨h7, (key h3 h4 s.2).congr (fun r hr => ?_) ?_⟩
      · rw [projIcc_of_mem hab.le hr]
        exact (hmem h3 h4.le hr).2.1
      · rw [projIcc_val]
        exact h6
  have hp {p : X × ℂ} (hp : p ∈ ball 0 d ×ˢ (ball t₀ d ∩ {t | 0 ≤ t.re})) :
      ‖p.1‖ < d ∧ |p.2.im - t₀.im| < d ∧ p.2.re ∈ Icc a b := by
    have h4 := mem_ball_iff_norm.1 hp.2.1
    exact ⟨mem_ball_zero_iff.1 hp.1, (abs_im_le_norm (p.2 - t₀)).trans_lt h4,
      hdab _ hp.2.2 ((abs_re_le_norm (p.2 - t₀)).trans_lt h4)⟩
  refine ⟨d, hd, (h3.comp (f := fun p : X × ℂ => ((p.1, p.2.im - t₀.im), p.2.re)) ?_
    fun p h4 => ?_).congr fun p h4 => ?_⟩
  · exact ((contDiff_fst.prodMk ((imCLM.contDiff.comp contDiff_snd).sub contDiff_const)).prodMk
      (reCLM.contDiff.comp contDiff_snd)).contDiffOn
  · obtain ⟨h5, h6, h7⟩ := hp h4
    exact ⟨mem_ball_zero_iff.2 (max_lt h5 h6), h7⟩
  · obtain ⟨h5, h6, h7⟩ := hp h4
    rw [Function.comp_apply, projIcc_of_mem hab.le h7]
    refine Eq.trans ?_ (hmem h5 h6.le h7).2.1.symm
    rw [add_sub_cancel, re_add_im]

/-- **Solutions solve the equation** where they are smooth. -/
theorem IsSolutionFamily.eq_zero_of_contDiffOn [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    [FiniteDimensional ℝ W] {σ : W →L[ℝ] W} {K : Set ℂ} {ρ : ℝ}
    {c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W} {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (h : IsSolutionFamily σ K ρ c ζ ξ) {x : X}
    (hx : x ∈ ball 0 ρ) (hζρ : ∀ t, ζ x t ∈ ball 0 ρ) {U : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ {t ∈ K | 0 ≤ t.re}) (hζ : ContDiffOn ℝ ∞ (ζ x) U) {t : ℂ} (ht : t ∈ U) :
    c (x, t, ζ x t) (fderiv ℝ (ζ x) t, 1) = 0 := by
  have h1 : ContinuousOn (fderiv ℝ (ζ x)) U := hζ.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 (v : ℂ) : ∀ᵐ t, t ∈ U → ξ x t v = fderiv ℝ (ζ x) t v :=
    (h.isEdgeMap x hx).ae_eq_of_hasLineDerivAt h.isOpen (ζ x).continuous hU hUK
      (h1.clm_apply continuousOn_const) fun t ht =>
        ((hζ.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
  have h3 : ContinuousOn (fun t => c (x, t, ζ x t) (fderiv ℝ (ζ x) t, 1)) U :=
    (h.contDiffOn_coefficient.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
      (ζ x).continuous.continuousOn)) fun t ht => ⟨hx, (hUK ht).2, hζρ t⟩).clm_apply
        (h1.prodMk continuousOn_const)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hU.measurableSet).2 ?_) hU h3
    continuousOn_const ht
  filter_upwards [h2 1, h2 I, h.equation x hx] with t e1 e2 e3 ht
  have e4 : fderiv ℝ (ζ x) t = ξ x t := ContinuousLinearMap.ext fun v => by
    have e5 : v = v.re • (1 : ℂ) + v.im • I := by simp [re_add_im]
    rw [e5, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e1 ht, e2 ht]
  rw [e4]
  exact e3 (hUK ht).1 (hUK ht).2

end HolomorphicDisc
