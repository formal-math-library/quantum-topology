/-
Smooth compactly supported maps with framed boundary conditions are dense on the strip.
-/
import Canon.Lemmas.FloerAnalysis.LP.EdgeDensity

/-!
# Density on the strip

Let two frames `N 0`, `N 1` be smooth, bounded with their derivatives and inverses, and let `σ` be
an involution.  A map of the strip `[0, 1] × ℝ`, continuous up to the edges, with weak partials in
`L^p`, whose values on the edge `s = j` are carried by `N j` to vectors fixed by `σ`, is the limit,
with both derivatives, of smooth compactly supported maps with the same edge conditions.

## Main result

* `FloerAnalysis.LP.exists_contDiff_tendsto_strip`
-/

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The inverse of a frame has derivative bounded by those of the frame and the inverse. -/
theorem norm_deriv_inverse_frame_le {N M : ℝ → V →L[ℝ] V} {b : ℝ} (hN : Differentiable ℝ N)
    (hM : Differentiable ℝ M) (hMN : ∀ t v, M t (N t v) = v) (hNM : ∀ t v, N t (M t v) = v)
    {t : ℝ} (hNb : ‖deriv N t‖ ≤ b) (hMb : ‖M t‖ ≤ b) : ‖deriv M t‖ ≤ b * b * b := by
  have h1 : HasDerivAt (fun s => (M s).comp (N s))
      ((deriv M t).comp (N t) + (M t).comp (deriv N t)) t :=
    (hM t).hasDerivAt.clm_comp (hN t).hasDerivAt
  have h2 : HasDerivAt (fun s => (M s).comp (N s)) 0 t := by
    have he : (fun s => (M s).comp (N s)) = fun _ => ContinuousLinearMap.id ℝ V :=
      funext fun s => ContinuousLinearMap.ext (hMN s)
    rw [he]
    exact hasDerivAt_const t _
  have h3 := h1.unique h2
  have h4 : deriv M t = -((M t).comp ((deriv N t).comp (M t))) := by
    ext v
    have h := congrArg (fun L : V →L[ℝ] V => L (M t v)) h3
    simp only [add_apply, ContinuousLinearMap.comp_apply, hNM, zero_apply] at h
    simpa using eq_neg_of_add_eq_zero_left h
  have hb : 0 ≤ b := (norm_nonneg _).trans hMb
  rw [h4, norm_neg]
  calc ‖(M t).comp ((deriv N t).comp (M t))‖ ≤ ‖M t‖ * (‖deriv N t‖ * ‖M t‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ b * (b * b) := by gcongr
    _ = b * b * b := (mul_assoc b b b).symm

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The sum of an approximation near one edge and of a turned approximation near the other one
converges to the sum of the two limits. -/
theorem tendsto_eLpNorm_add_turn {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℕ → ℝ × ℝ → V}
    {f g h : ℝ × ℝ → V}
    (hf : ∀ n, AEStronglyMeasurable (fun x => a n x - f x)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hg : ∀ n, AEStronglyMeasurable (fun x => b n x - g x)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (ha : Tendsto (fun n => eLpNorm (fun x => a n x - f x) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (fun x => b n x - g x) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0))
    (he : ∀ x : ℝ × ℝ, f x + g ((1, 0) - x) = h x) :
    Tendsto (fun n => eLpNorm (fun x => (a n x + b n ((1, 0) - x)) - h x) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) := by
  have hT : MeasurePreserving (fun x : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - x)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    measurePreserving_strip_turn
  have hab := ha.add hb
  rw [add_zero] at hab
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab (fun n => zero_le)
    fun n => ?_
  have hsplit : (fun x => (a n x + b n ((1, 0) - x)) - h x) = (fun x => a n x - f x) +
      fun x => b n ((1, 0) - x) - g ((1, 0) - x) := by
    funext x
    simp only [Pi.add_apply, ← he]
    abel
  rw [hsplit]
  exact (eLpNorm_add_le (hf n) ((hg n).comp_measurePreserving hT) hp).trans
    (add_le_add le_rfl (le_of_eq (eLpNorm_comp_measurePreserving (hg n) hT)))

/-- **Density on the strip.** A map of the strip with weak partials in `L^p`, continuous up to the
edges, whose value at `s = j` is carried by `N j` to a vector fixed by `σ`, is a limit, with both
derivatives, of smooth compactly supported maps with the same two edge conditions. -/
theorem exists_contDiff_tendsto_strip {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ (⊤ : ℝ≥0∞))
    {σ : V →L[ℝ] V} (hσ : ∀ x, σ (σ x) = x) {N M : Fin 2 → ℝ → V →L[ℝ] V} {b : ℝ}
    (hN : ∀ j, ContDiff ℝ ∞ (N j)) (hM : ∀ j, ContDiff ℝ ∞ (M j))
    (hMN : ∀ j t v, M j t (N j t v) = v)
    (hb : ∀ j t, ‖N j t‖ ≤ b ∧ ‖deriv (N j) t‖ ≤ b ∧ ‖M j t‖ ≤ b)
    {u u₁ u₂ : ℝ × ℝ → V} (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hu₀ : MemLp u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hu₁ : MemLp u₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hu₂ : MemLp u₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (h₁ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) u u₁)
    (h₂ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) u u₂)
    (hbd : ∀ t, σ (N 0 t (u (0, t))) = N 0 t (u (0, t)) ∧
      σ (N 1 t (u (1, t))) = N 1 t (u (1, t))) :
    ∃ a : ℕ → ℝ × ℝ → V, (∀ n, ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n) ∧
        ∀ t, σ (N 0 t (a n (0, t))) = N 0 t (a n (0, t)) ∧
          σ (N 1 t (a n (1, t))) = N 1 t (a n (1, t))) ∧
      Tendsto (fun n => eLpNorm (a n - u) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop
        (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (1, 0)) - u₁) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (0, 1)) - u₂) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0).1
  have hNM : ∀ j t v, N j t (M j t v) = v := fun j t v => by
    have hinj : Function.Injective (N j t).toLinearMap := fun x y h => by
      rw [← hMN j t x, ← hMN j t y]
      exact congrArg _ h
    obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective hinj v
    exact congrArg _ (hMN j t w)
  set B := b + b * b * b with hB
  have hB0 : 0 ≤ b * b * b := by positivity
  have hNb : ∀ j t, ‖N j t‖ ≤ B ∧ ‖deriv (N j) t‖ ≤ B := fun j t =>
    ⟨by linarith [(hb j t).1], by linarith [(hb j t).2.1]⟩
  have hMb : ∀ j t, ‖M j t‖ ≤ B ∧ ‖deriv (M j) t‖ ≤ B := fun j t =>
    ⟨by linarith [(hb j t).2.2], by
      linarith [norm_deriv_inverse_frame_le ((hN j).differentiable (by simp))
        ((hM j).differentiable (by simp)) (hMN j) (hNM j) (hb j t).2.1 (hb j t).2.2]⟩
  set φ : ℝ → ℝ := fun s => Real.smoothTransition (3 / 2 - 2 * s) with hφdef
  set χ : ℝ → ℝ := fun s => 1 - φ (1 - s) with hχdef
  have hφ : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (hφ.comp (contDiff_const.sub contDiff_id))
  have hφ1 : ∀ s, s ≤ 1 / 4 → φ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hφ0 : ∀ s, 3 / 4 ≤ s → φ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ0 : ∀ s, 3 / 4 ≤ s → χ s = 0 := fun s hs => by
    rw [hχdef]
    simp [hφ1 (1 - s) (by linarith)]
  have hdχ : ∀ s, deriv χ s = deriv φ (1 - s) := fun s => by
    have h := (((hφ.differentiable (by simp)) (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)).const_sub 1
    exact h.deriv.trans (by simp)
  obtain ⟨c, hc⟩ : ∃ c, ∀ s, |φ s| ≤ c ∧ |deriv φ s| ≤ c := by
    have hcs : HasCompactSupport (deriv φ) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ) / 4) (b := 3 / 4)) fun s hs => ?_
      rcases not_and_or.1 hs with h | h
      · have he : φ =ᶠ[𝓝 s] fun _ => 1 :=
          (eventually_lt_nhds (not_le.1 h)).mono fun y hy => hφ1 y hy.le
        rw [he.deriv_eq, deriv_const]
      · have he : φ =ᶠ[𝓝 s] fun _ => 0 :=
          (eventually_gt_nhds (not_le.1 h)).mono fun y hy => hφ0 y hy.le
        rw [he.deriv_eq, deriv_const]
    obtain ⟨C, hC⟩ := (hφ.continuous_deriv (by simp)).bounded_above_of_compact_support hcs
    refine ⟨max C 1, fun s => ⟨?_, (hC s).trans (le_max_left _ _)⟩⟩
    rw [hφdef, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (le_max_right _ _)
  have hχb : ∀ s, |χ s| ≤ c + 1 ∧ |deriv χ s| ≤ c + 1 := fun s =>
    ⟨(abs_sub _ _).trans (by rw [abs_one]; linarith [(hc (1 - s)).1]),
      by rw [hdχ]; linarith [(hc (1 - s)).2]⟩
  have hT : MeasurePreserving (fun x : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - x)
      (volume.restrict S) (volume.restrict S) := measurePreserving_strip_turn
  have hu' : ContinuousOn (fun x => u ((1, 0) - x)) S :=
    hu.comp (continuousOn_const.sub continuousOn_id) fun x hx => by
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · simp only [Prod.fst_sub]
        linarith [hx.1.2]
      · simp only [Prod.fst_sub]
        linarith [hx.1.1]
  obtain ⟨e, he, te₀, te₁, te₂⟩ := exists_contDiff_tendsto_edge hp hp' hσ (hN 0) (hM 0) (hMN 0)
    (hNM 0) (hNb 0) (hMb 0) hφ hφ0 hc hu hu₀ hu₁ hu₂ h₁ h₂ fun t => (hbd t).1
  obtain ⟨f, hf, tf₀, tf₁, tf₂⟩ := exists_contDiff_tendsto_edge hp hp' hσ
    ((hN 1).comp contDiff_neg) ((hM 1).comp contDiff_neg) (fun t => hMN 1 (-t))
    (fun t => hNM 1 (-t))
    (fun t => ⟨(hNb 1 (-t)).1, by
      rw [show N 1 ∘ Neg.neg = fun t => N 1 (-t) from rfl, deriv_comp_neg, norm_neg]
      exact (hNb 1 (-t)).2⟩)
    (fun t => ⟨(hMb 1 (-t)).1, by
      rw [show M 1 ∘ Neg.neg = fun t => M 1 (-t) from rfl, deriv_comp_neg, norm_neg]
      exact (hMb 1 (-t)).2⟩)
    hχ hχ0 hχb hu' (hu₀.comp_measurePreserving hT) (hu₁.comp_measurePreserving hT).neg
    (hu₂.comp_measurePreserving hT).neg (hasWeakPartial_strip_turn h₁)
    (hasWeakPartial_strip_turn h₂) fun t => by
      have h := (hbd (-t)).2
      simpa using h
  have hd : ∀ n (x v : ℝ × ℝ), fderiv ℝ (fun x => e n x + f n ((1, 0) - x)) x v =
      fderiv ℝ (e n) x v + -fderiv ℝ (f n) ((1, 0) - x) v := fun n x v => by
    have h : HasFDerivAt (fun x => e n x + f n ((1, 0) - x))
        (fderiv ℝ (e n) x + (fderiv ℝ (f n) ((1, 0) - x)).comp
          (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) x :=
      ((he n).1.differentiable (by simp) x).hasFDerivAt.add
        (((hf n).1.differentiable (by simp) _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_sub _))
    rw [h.fderiv]
    simp
  have cm : ∀ (g : ℝ → ℝ), Continuous g → ∀ w : ℝ × ℝ → V, MemLp w p (volume.restrict S) →
      AEStronglyMeasurable (fun x => g x.1 • w x) (volume.restrict S) := fun g hg w hw =>
    (hg.comp continuous_fst).aestronglyMeasurable.smul hw.1
  have hdφc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdχc : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have mT₀ := hu₀.comp_measurePreserving hT
  have mT₁ := (hu₁.comp_measurePreserving hT).neg
  have mT₂ := (hu₂.comp_measurePreserving hT).neg
  have dm : ∀ (g : ℕ → ℝ × ℝ → V), (∀ n, ContDiff ℝ ∞ (g n)) → ∀ n (v : ℝ × ℝ),
      AEStronglyMeasurable (fun x => fderiv ℝ (g n) x v) (volume.restrict S) := fun g hg n v =>
    (((hg n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  refine ⟨fun n x => e n x + f n ((1, 0) - x), fun n => ⟨(he n).1.add
    ((hf n).1.comp (contDiff_const.sub contDiff_id)), (he n).2.1.add ((hf n).2.1.comp_homeomorph
      (Homeomorph.subLeft ((1, 0) : ℝ × ℝ))), fun t => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · have h0 : f n ((1, 0) - (0, t)) = 0 := (hf n).2.2.2 _ (by simp; norm_num)
    simp only [h0, add_zero]
    exact (he n).2.2.1 t
  · have h0 : e n (1, t) = 0 := (he n).2.2.2 _ (by norm_num)
    have h1 := (hf n).2.2.1 (-t)
    simp only [Function.comp_apply, neg_neg] at h1
    simpa [h0] using h1
  · refine tendsto_eLpNorm_add_turn hp
      (fun n => (he n).1.continuous.aestronglyMeasurable.sub (cm φ hφ.continuous u hu₀))
      (fun n => (hf n).1.continuous.aestronglyMeasurable.sub (cm χ hχ.continuous _ mT₀))
      te₀ tf₀ fun x => ?_
    simp only [hχdef, Function.comp_apply, Prod.fst_sub, sub_sub_cancel, sub_smul, one_smul]
    abel
  · simp only [hd]
    refine tendsto_eLpNorm_add_turn hp
      (fun n => (dm e (fun n => (he n).1) n _).sub
        ((cm φ hφ.continuous u₁ hu₁).add (cm _ hdφc u hu₀)))
      (b := fun n x => -fderiv ℝ (f n) x (1, 0))
      (g := fun x => -(χ x.1 • -u₁ ((1, 0) - x) + deriv χ x.1 • u ((1, 0) - x)))
      (fun n => ((dm f (fun n => (hf n).1) n _).neg.sub
        ((cm χ hχ.continuous _ mT₁).add (cm _ hdχc _ mT₀)).neg))
      te₁ ?_ fun x => ?_
    · refine tf₁.congr fun n => ?_
      rw [← eLpNorm_neg]
      congr 1
      funext y
      simp only [Pi.neg_apply, Function.comp_apply]
      abel
    · simp only [Pi.add_apply, hdχ, Prod.fst_sub, sub_sub_cancel]
      simp only [hχdef, sub_sub_cancel, sub_smul, one_smul, smul_neg]
      abel
  · simp only [hd]
    refine tendsto_eLpNorm_add_turn hp
      (fun n => (dm e (fun n => (he n).1) n _).sub (cm φ hφ.continuous u₂ hu₂))
      (b := fun n x => -fderiv ℝ (f n) x (0, 1))
      (g := fun x => -(χ x.1 • -u₂ ((1, 0) - x)))
      (fun n => ((dm f (fun n => (hf n).1) n _).neg.sub (cm χ hχ.continuous _ mT₂).neg))
      te₂ ?_ fun x => ?_
    · refine tf₂.congr fun n => ?_
      rw [← eLpNorm_neg]
      congr 1
      funext y
      simp only [Pi.neg_apply, Function.comp_apply]
      abel
    · simp only [Prod.fst_sub, sub_sub_cancel, hχdef, sub_smul, one_smul, smul_neg]
      abel

end FloerAnalysis.LP
