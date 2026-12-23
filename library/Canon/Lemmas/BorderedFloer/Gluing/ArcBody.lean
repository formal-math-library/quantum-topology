/-
The part of an α-arc away from the puncture as a regular interval.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RayArc
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# The body of an arc

Outside a disc about the puncture an arc is an embedded interval, regular up to a little past its
ends, on which near the ends the radius in the chart increases away from the middle ray point.
This is the form in which arcs of two diagrams are joined across a neck.

## Main results

* `BorderedFloer.Gluing.exists_arcBody`: the body of an arc, starting on either of its rays.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A regular parametrisation `b` of the arc of `q` outside the disc of radius `ρ`, from the ray
of `q` to that of its partner, with the radii `r₀`, `r₁` near the two ends. -/
structure IsArcBody (q : Fin (4 * k)) (ρ δ : ℝ) (b : ℝ → H.Surface) (r₀ r₁ : ℝ → ℝ) : Prop where
  /-- The interval goes a little past its ends. -/
  pos : 0 < δ
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ b (Ioo (-δ) (1 + δ))
  /-- Its velocity does not vanish. -/
  mfderiv_ne_zero : ∀ t ∈ Ioo (-δ) (1 + δ), mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) b t ≠ 0
  /-- It is injective. -/
  injOn : InjOn b (Ioo (-δ) (1 + δ))
  /-- It covers exactly the arc outside the disc. -/
  image_eq : b '' Icc 0 1 = range (H.arc (Z.matching q)) \ H.endChart.symm '' Metric.ball 0 ρ
  /-- Near its start it runs out along the ray of `q`. -/
  start : ∀ᶠ t in 𝓝 (0 : ℝ), r₀ t ∈ Ioo (0 : ℝ) 1 ∧ b t = rayPoint H q (r₀ t) ∧
    ContDiffAt ℝ ∞ r₀ t ∧ 0 < deriv r₀ t
  /-- It starts at radius `ρ`. -/
  start_eq : r₀ 0 = ρ
  /-- Near its end it runs in along the ray of the partner. -/
  finish : ∀ᶠ t in 𝓝 (1 : ℝ), r₁ t ∈ Ioo (0 : ℝ) 1 ∧ b t = rayPoint H (Z.partner q) (r₁ t) ∧
    ContDiffAt ℝ ∞ r₁ t ∧ deriv r₁ t < 0
  /-- It ends at radius `ρ`. -/
  finish_eq : r₁ 1 = ρ

/-- The chart at the puncture is smooth over the reals, with injective derivative. -/
theorem contMDiffOn_endChart :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart H.endChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm H.endChart.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_source
      H.endChart_spec.2.2.2.1,
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_target
      H.endChart_spec.2.2.2.2⟩

/-- The arc composed with the exponential is smooth and regular inside `(0, 2π)`. -/
theorem arc_exp_regular (i : Fin (2 * k)) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => H.arc i (Circle.exp t)) θ ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => H.arc i (Circle.exp t)) θ ≠ 0 := by
  have hne : Circle.exp θ ≠ 1 := fun h => arc_exp_ne H i hθ (by
    rw [h, (H.arc_spec.1 i).2.1])
  obtain ⟨hsm, hv⟩ := (H.arc_spec.1 i).2.2.1 _ hne
  have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => H.arc i (Circle.exp t)) θ :=
    hsm.comp θ ((contMDiff_circleExp.of_le le_top) θ)
  exact ⟨h, fun h0 => hv (SmoothEmbedding.deriv_chartAt_eq_zero_of_mfderiv_eq_zero
    (h.mdifferentiableAt (by simp)) h0)⟩

/-- A linear map of the line that kills a non-zero vector is zero. -/
theorem eq_zero_of_comp_toSpanSingleton {c : ℝ} (hc : c ≠ 0) (M : ℝ →L[ℝ] ℂ)
    (h : M.comp (ContinuousLinearMap.toSpanSingleton ℝ c) = 0) : M = 0 := by
  refine ContinuousLinearMap.ext_ring ?_
  have h1 : M (c⁻¹ * c) = 0 := by simpa using DFunLike.congr_fun h (c⁻¹)
  simpa [hc] using h1

/-- On an interval where a regular curve follows a ray, the radius is regular. -/
theorem radius_regular {q : Fin (4 * k)} {b : ℝ → H.Surface} {r : ℝ → ℝ} {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, r u ∈ Ioo (0 : ℝ) 1 ∧ b u = rayPoint H q (r u))
    (hsm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ b t) (hne : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) b t ≠ 0) :
    ContDiffAt ℝ ∞ r t ∧ deriv r t ≠ 0 := by
  obtain ⟨hrt, hbt⟩ := h.self_of_nhds
  have hsrc : b t ∈ H.endChart.source := hbt ▸ (rayPoint_spec H q hrt).1
  obtain ⟨he, he'⟩ := contMDiffOn_endChart H
  have hz : ContDiffAt ℝ ∞ (H.endChart ∘ b) t := contMDiffAt_iff_contDiffAt.1
    ((he.contMDiffAt (H.endChart.open_source.mem_nhds hsrc)).comp t hsm)
  set e₀ : ℂ := Complex.exp ((H.angle q : ℂ) * Complex.I) with he₀
  have he₀ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  have heq : (H.endChart ∘ b) =ᶠ[𝓝 t] fun u => (r u : ℂ) * e₀ := by
    filter_upwards [h] with u hu
    rw [Function.comp_apply, hu.2, (rayPoint_spec H q hu.1).2.2.1]
  have hre : r =ᶠ[𝓝 t] fun u => ((H.endChart ∘ b) u * e₀⁻¹).re := by
    filter_upwards [heq] with u hu
    rw [hu, mul_inv_cancel_right₀ he₀ne, Complex.ofReal_re]
  have hr : ContDiffAt ℝ ∞ r t :=
    ((Complex.reCLM.contDiff.contDiffAt).comp t (hz.mul contDiffAt_const)).congr_of_eventuallyEq hre
  refine ⟨hr, fun h0 => ?_⟩
  have hd : HasDerivAt r 0 t := h0 ▸ (hr.differentiableAt (by simp)).hasDerivAt
  have hdz : HasDerivAt (H.endChart ∘ b) (((0 : ℝ) : ℂ) * e₀) t :=
    ((hd.ofReal_comp).mul_const e₀).congr_of_eventuallyEq heq
  rw [Complex.ofReal_zero, zero_mul] at hdz
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart (b t)) :=
    ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩) hsrc).1
  refine SmoothEmbedding.mfderiv_comp_ne_zero_of_injective
    ((he.contMDiffAt (H.endChart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp))
    (hsm.mdifferentiableAt (by simp)) hinj hne ?_
  rw [mfderiv_eq_fderiv, hdz.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext_ring (by simp; rfl)

/-- A reparametrised arc that stays inside one ray for a while follows it with a regular radius,
which increases with the parameter exactly when the two directions agree. -/
theorem exists_radius {q : Fin (4 * k)} {a c u₀ : ℝ} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (h0 : a + u₀ * c = rayParameter H q ρ) :
    ∃ r : ℝ → ℝ, r u₀ = ρ ∧ ∀ᶠ t in 𝓝 u₀, r t ∈ Ioo (0 : ℝ) 1 ∧
      H.arc (Z.matching q) (Circle.exp (a + t * c)) = rayPoint H q (r t) ∧
      ContDiffAt ℝ ∞ r t ∧
      ((StrictMonoOn (rayParameter H q) (Ioo 0 1) → 0 < c * deriv r t) ∧
        (StrictAntiOn (rayParameter H q) (Ioo 0 1) → c * deriv r t < 0)) := by
  set P := rayParameter H q
  have hnhds : P '' Ioo 0 1 ∈ 𝓝 (P ρ) := by
    obtain ⟨ρ', hρρ', hρ'1⟩ := exists_between hρ.2
    have hρ' : ρ' ∈ Ioo (0 : ℝ) 1 := ⟨hρ.1.trans hρρ', hρ'1⟩
    refine mem_of_superset ?_ (image_mono (Ioo_subset_Ioo le_rfl hρ'1.le))
    rcases strictMono_or_strictAnti_rayParameter H q with hP | hP
    · rw [(rayParameter_image H q hρ').1 hP]
      exact Ioo_mem_nhds (rayParameter_spec H q hρ).1.1 (hP hρ hρ' hρρ')
    · rw [(rayParameter_image H q hρ').2 hP]
      exact Ioo_mem_nhds (hP hρ hρ' hρρ') (rayParameter_spec H q hρ).1.2
  have hinj : InjOn P (Ioo 0 1) := fun _ ha _ hb h => (rayParameter_injective H rfl ha hb h).2
  set r : ℝ → ℝ := fun t => Function.invFunOn P (Ioo 0 1) (a + t * c) with hrdef
  set b : ℝ → H.Surface := fun t => H.arc (Z.matching q) (Circle.exp (a + t * c)) with hbdef
  have hT : ∀ᶠ t in 𝓝 u₀, a + t * c ∈ P '' Ioo 0 1 := by
    have hcont : Continuous fun t : ℝ => a + t * c := by fun_prop
    exact (hcont.tendsto u₀).eventually (h0.symm ▸ hnhds)
  have hmem : ∀ t, a + t * c ∈ P '' Ioo 0 1 →
      r t ∈ Ioo (0 : ℝ) 1 ∧ P (r t) = a + t * c ∧ b t = rayPoint H q (r t) := fun t ht => by
    refine ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht, ?_⟩
    rw [← (rayParameter_spec H q (Function.invFunOn_mem ht)).2]
    exact congrArg (fun θ => H.arc (Z.matching q) (Circle.exp θ)) (Function.invFunOn_eq ht).symm
  refine ⟨r, ?_, ?_⟩
  · show Function.invFunOn P (Ioo 0 1) (a + u₀ * c) = ρ
    rw [h0]
    exact hinj.leftInvOn_invFunOn hρ
  have hb : ∀ t, a + t * c ∈ P '' Ioo 0 1 → ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ b t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) b t ≠ 0 := fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have hθ : a + t * c ∈ Ioo 0 (2 * π) := hst ▸ (rayParameter_spec H q hs).1
    obtain ⟨h1, h2⟩ := arc_exp_regular H (Z.matching q) hθ
    have hA : HasDerivAt (fun t : ℝ => a + t * c) (1 * c) t :=
      ((hasDerivAt_id t).mul_const c).const_add a
    have hAc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => a + t * c) t :=
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.contMDiffAt
    refine ⟨h1.comp (f := fun t : ℝ => a + t * c) t hAc, fun h => h2 ?_⟩
    rw [show b = (fun θ => H.arc (Z.matching q) (Circle.exp θ)) ∘ fun t : ℝ => a + t * c from rfl,
      mfderiv_comp t (h1.mdifferentiableAt (by simp)) (hAc.mdifferentiableAt (by simp))] at h
    rw [mfderiv_eq_fderiv, hA.hasFDerivAt.fderiv, one_mul] at h
    exact eq_zero_of_comp_toSpanSingleton hc _ h
  filter_upwards [hT, eventually_eventually_nhds.2 hT] with t ht htt
  obtain ⟨hr, hP', hbe⟩ := hmem t ht
  obtain ⟨hsm, hd⟩ := radius_regular H (b := b) (r := r) (q := q)
    (by filter_upwards [htt] with u hu; exact ⟨(hmem u hu).1, (hmem u hu).2.2⟩)
    (hb t ht).1 (hb t ht).2
  refine ⟨hr, hbe, hsm, fun hP => ?_, fun hP => ?_⟩
  all_goals
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 htt
    have hdd := (hsm.differentiableAt (by simp)).hasDerivAt
  · rcases hc.lt_or_gt with hcn | hcp
    · have hanti : AntitoneOn r (Metric.ball t ε) := fun u hu v hv huv => by
        by_contra hlt
        have h2 := hP (hmem u (hball u hu)).1 (hmem v (hball v hv)).1 (not_le.1 hlt)
        rw [(hmem u (hball u hu)).2.1, (hmem v (hball v hv)).2.1] at h2
        nlinarith
      have h2 : deriv r t ≤ 0 := by
        rw [← derivWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
        exact hanti.derivWithin_nonpos
      exact mul_pos_of_neg_of_neg hcn (lt_of_le_of_ne h2 hd)
    · have hmono : MonotoneOn r (Metric.ball t ε) := fun u hu v hv huv => by
        by_contra hlt
        have h2 := hP (hmem v (hball v hv)).1 (hmem u (hball u hu)).1 (not_le.1 hlt)
        rw [(hmem u (hball u hu)).2.1, (hmem v (hball v hv)).2.1] at h2
        nlinarith
      have h2 : 0 ≤ deriv r t := by
        rw [← derivWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
        exact hmono.derivWithin_nonneg
      exact mul_pos hcp (lt_of_le_of_ne h2 (Ne.symm hd))
  · rcases hc.lt_or_gt with hcn | hcp
    · have hmono : MonotoneOn r (Metric.ball t ε) := fun u hu v hv huv => by
        by_contra hlt
        have h2 := hP (hmem v (hball v hv)).1 (hmem u (hball u hu)).1 (not_le.1 hlt)
        rw [(hmem u (hball u hu)).2.1, (hmem v (hball v hv)).2.1] at h2
        nlinarith
      have h2 : 0 ≤ deriv r t := by
        rw [← derivWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
        exact hmono.derivWithin_nonneg
      exact mul_neg_of_neg_of_pos hcn (lt_of_le_of_ne h2 (Ne.symm hd))
    · have hanti : AntitoneOn r (Metric.ball t ε) := fun u hu v hv huv => by
        by_contra hlt
        have h2 := hP (hmem u (hball u hu)).1 (hmem v (hball v hv)).1 (not_le.1 hlt)
        rw [(hmem u (hball u hu)).2.1, (hmem v (hball v hv)).2.1] at h2
        nlinarith
      have h2 : deriv r t ≤ 0 := by
        rw [← derivWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
        exact hanti.derivWithin_nonpos
      exact mul_neg_of_pos_of_neg hcp (lt_of_le_of_ne h2 hd)

/-- **The body of an arc.**  Outside the disc of radius `ρ` the arc of `q` is a regular embedded
interval from the ray of `q` to the ray of its partner. -/
theorem exists_arcBody (q : Fin (4 * k)) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ b r₀ r₁, IsArcBody H q ρ δ b r₀ r₁ := by
  have hi : Z.matching (Z.partner q) = Z.matching q := Z.matching_partner q
  have hne : q ≠ Z.partner q := (Z.partner_ne q).symm
  obtain ⟨hA, -⟩ := rayParameter_spec H q hρ
  obtain ⟨hB, -⟩ := rayParameter_spec H (Z.partner q) hρ
  set A := rayParameter H q ρ with hAdef
  set B := rayParameter H (Z.partner q) ρ with hBdef
  have hkey : B - A ≠ 0 ∧
      (range (H.arc (Z.matching q)) \ H.endChart.symm '' Metric.ball 0 ρ =
        (fun θ => H.arc (Z.matching q) (Circle.exp θ)) '' uIcc A B) ∧
      ((StrictMonoOn (rayParameter H q) (Ioo 0 1) ∧
          StrictAntiOn (rayParameter H (Z.partner q)) (Ioo 0 1) ∧ A < B) ∨
        (StrictAntiOn (rayParameter H q) (Ioo 0 1) ∧
          StrictMonoOn (rayParameter H (Z.partner q)) (Ioo 0 1) ∧ B < A)) := by
    rcases strictMono_or_strictAnti_rayParameter H q with h | h
    · obtain ⟨hlt, he⟩ := arc_diff_disc H h hρ
      exact ⟨sub_ne_zero.2 hlt.ne', by rw [he, uIcc_of_le hlt.le],
        .inl ⟨h, (rayParameter_opposite H hi.symm hne).1 h, hlt⟩⟩
    · have h' := (rayParameter_opposite H hi.symm hne).2 h
      obtain ⟨hlt, he⟩ := arc_diff_disc H h' hρ
      rw [Z.partner_partner] at hlt he
      rw [hi] at he
      exact ⟨sub_ne_zero.2 hlt.ne, by rw [he, uIcc_of_ge hlt.le], .inr ⟨h, h', hlt⟩⟩
  obtain ⟨hc, himage, hdir⟩ := hkey
  obtain ⟨r₀, hr₀, hev₀⟩ := exists_radius H (q := q) (a := A) (c := B - A) (u₀ := 0) hρ hc
    (by simp [hAdef])
  obtain ⟨r₁, hr₁, hev₁⟩ := exists_radius H (q := Z.partner q) (a := A) (c := B - A) (u₀ := 1) hρ hc
    (by rw [← hBdef]; ring)
  set L : ℝ → ℝ := fun t => A + t * (B - A) with hL
  obtain ⟨δ, hδ, hLmem⟩ : ∃ δ > 0, ∀ t ∈ Ioo (-δ) (1 + δ), L t ∈ Ioo 0 (2 * π) := by
    have hopen : IsOpen (L ⁻¹' Ioo 0 (2 * π)) := isOpen_Ioo.preimage (by fun_prop)
    have hsub : Icc (0 : ℝ) 1 ⊆ L ⁻¹' Ioo 0 (2 * π) := fun t ht => by
      constructor
      · simp only [hL]
        rcases le_total A B with h | h
        · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h), hA.1]
        · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h), hB.1]
      · simp only [hL]
        rcases le_total A B with h | h
        · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h), hB.2]
        · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h), hA.2]
    obtain ⟨δ, hδ, h⟩ := isCompact_Icc.exists_thickening_subset_open hopen hsub
    refine ⟨δ, hδ, fun t ht => h (Metric.mem_thickening_iff.2 ?_)⟩
    refine ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le one_pos.le (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_or_gt t 0 with h0 | h0
    · rw [max_eq_left ((min_le_right 1 t).trans h0)]
      constructor <;> linarith [ht.1, ht.2]
    · rcases le_or_gt t 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right h0.le]
        constructor <;> linarith
      · rw [min_eq_left h1.le, max_eq_right one_pos.le]
        constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ, fun t => H.arc (Z.matching q) (Circle.exp (L t)), r₀, r₁,
    hδ, fun t ht => ?_, fun t ht => ?_, fun s hs t ht he => ?_, ?_, ?_, hr₀, ?_, hr₁⟩
  · exact ((arc_exp_regular H _ (hLmem t ht)).1.comp t
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.contMDiffAt).contMDiffWithinAt
  · obtain ⟨h1, h2⟩ := arc_exp_regular H (Z.matching q) (hLmem t ht)
    intro h
    refine h2 ?_
    have hd : HasDerivAt L (1 * (B - A)) t := ((hasDerivAt_id t).mul_const _).const_add _
    rw [show (fun t => H.arc (Z.matching q) (Circle.exp (L t))) =
        (fun θ => H.arc (Z.matching q) (Circle.exp θ)) ∘ L from rfl,
      mfderiv_comp t (h1.mdifferentiableAt (by simp))
        hd.differentiableAt.mdifferentiableAt] at h
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, one_mul] at h
    exact eq_zero_of_comp_toSpanSingleton hc _ h
  · have h1 := congrArg circleAngle ((H.arc_spec.1 _).1.injective he)
    rw [circleAngle_exp (hLmem s hs), circleAngle_exp (hLmem t ht)] at h1
    exact mul_right_cancel₀ hc (add_left_cancel h1)
  · rw [himage, ← image_image (fun θ => H.arc (Z.matching q) (Circle.exp θ)) L]
    congr 1
    rw [hL, ← image_image (fun x => A + x) fun t => t * (B - A)]
    rw [show (fun t => t * (B - A)) = fun t => (B - A) * t from funext fun t => mul_comm _ _]
    rw [← segment_eq_uIcc, segment_eq_image']
    simp only [smul_eq_mul, image_image]
    exact image_congr fun t _ => by ring
  · filter_upwards [hev₀] with t ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases hdir with ⟨h, -, hlt⟩ | ⟨h, -, hlt⟩
    · exact (pos_iff_pos_of_mul_pos (h4 h)).1 (sub_pos.2 hlt)
    · have := h5 h
      nlinarith [sub_neg.2 hlt]
  · filter_upwards [hev₁] with t ⟨h1, h2, h3, h4, h5⟩
    rw [hi] at h2
    refine ⟨h1, h2, h3, ?_⟩
    rcases hdir with ⟨-, h, hlt⟩ | ⟨-, h, hlt⟩
    · exact neg_of_mul_neg_right (h5 h) (sub_pos.2 hlt).le
    · have := h4 h
      nlinarith [sub_neg.2 hlt]

end BorderedFloer.Gluing
