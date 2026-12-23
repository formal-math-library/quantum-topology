/-
Maps of the punctured strip that decay in every end decay with one constant.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceDecay

/-!
# Decay from the ends

A map of class `C¹` on the punctured strip, real on the edges, whose value and differential decay
exponentially beyond some time at the two ends of the strip and in the coordinate at each puncture
has decay with one constant: the rest of each chart is compact.  A graph over an end that tends to
a point exponentially, measured in the normed space of the target, is read with exponential decay
where the chart is static and vanishes at that point.

## Main results

* `FloerAnalysis.Punctured.exists_hasPuncturedDecay_of_ends`: one constant.
* `FloerAnalysis.IsStripTarget.exists_reading_end_bound`: decay of a reading at an end.
-/

open Set Filter Metric Topology HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

namespace Punctured

variable {C : Finset ℝ} {d : ℕ}

/-- The strip without the punctures is a neighbourhood of its points in the strip. -/
theorem puncturedStrip_mem_nhdsWithin {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    puncturedStrip C ∈ 𝓝[strip] x := by
  have h : IsOpen (⋂ c ∈ C, {y : ℝ × ℝ | cornerSize c (Complex.equivRealProdCLM.symm y) ≠ 0}) :=
    isOpen_biInter_finset fun c _ =>
      isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
  exact mem_nhdsWithin.2 ⟨_, h, mem_iInter₂.2 hx.2, fun y hy => ⟨hy.2, mem_iInter₂.1 hy.1⟩⟩

/-- **One constant.**  Exponential decay beyond a time in every end gives decay. -/
theorem exists_hasPuncturedDecay_of_ends (hC : IsSpaced C) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiffOn ℝ 1 f (puncturedStrip C))
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → f x ∈ CR.realSubspace d)
    {δ R₀ K₀ : ℝ} (hδ : 0 < δ)
    (hmain : ∀ x ∈ puncturedStrip C, R₀ ≤ |x.2| →
      ‖f x‖ ≤ K₀ * Real.exp (-δ * |x.2|) ∧
        ‖fderivWithin ℝ f strip x‖ ≤ K₀ * Real.exp (-δ * |x.2|))
    (hcorner : ∀ c ∈ C, ∀ y ∈ strip, y.2 ≤ -R₀ →
      ‖f (holoMap (cornerInv c) y)‖ ≤ K₀ * Real.exp (δ * y.2) ∧
        ‖fderivWithin ℝ (fun w => f (holoMap (cornerInv c) w)) strip y‖ ≤
          K₀ * Real.exp (δ * y.2)) :
    ∃ K, 0 ≤ K ∧ HasPuncturedDecay C K δ f := by
  set M : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-|R₀|) |R₀|) ∩
    {x | ∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)}
  have hM : IsCompact M := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_biInter fun c _ => isClosed_le continuous_const (contDiff_cornerSize c).continuous
  have hMP : M ⊆ puncturedStrip C := fun x hx => ⟨⟨hx.1.1, mem_univ _⟩, fun c hc h0 => by
    have := hx.2 c hc
    rw [h0] at this
    norm_num at this⟩
  obtain ⟨B₀, hB₀⟩ := hM.exists_bound_of_continuousOn (hf.continuousOn.mono hMP)
  obtain ⟨B₁, hB₁⟩ := hM.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin (uniqueDiffOn_puncturedStrip C) le_rfl).mono hMP)
  set Y : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-|R₀|) 0) ∩ {y | Real.exp (2 * π * y.2) ≤ 1 / 16}
  have hY : IsCompact Y :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_const)
  set O : Set (ℝ × ℝ) := strip ∩ {y | Real.exp (2 * π * y.2) < 1 / 12}
  have hO : UniqueDiffOn ℝ O := TR.uniqueDiffOn_strip.inter isOpen_deep
  have hYO : Y ⊆ O := fun y hy => ⟨⟨hy.1.1, mem_univ _⟩,
    (show Real.exp (2 * π * y.2) ≤ 1 / 16 from hy.2).trans_lt (by norm_num)⟩
  have hneg : ∀ y ∈ O, y.2 < 0 := fun y hy => by
    have h' : Real.exp (2 * π * y.2) < 1 :=
      (show Real.exp (2 * π * y.2) < 1 / 12 from hy.2).trans (by norm_num)
    nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos]
  have hg : ∀ c ∈ C, ContDiffOn ℝ 1 (fun w => f (holoMap (cornerInv c) w)) O := fun c hc y hy =>
    (hf _ (cornerInv_mem hC hc hy.1 hy.2).1).comp y
      (contDiffAt_cornerInv (hneg y hy)).contDiffWithinAt fun w hw => (cornerInv_mem hC hc hw.1 hw.2).1
  choose! D₀ hD₀ using fun c hc => hY.exists_bound_of_continuousOn
    ((hg c hc).continuousOn.mono hYO)
  choose! D₁ hD₁ using fun c hc => hY.exists_bound_of_continuousOn
    (((hg c hc).continuousOn_fderivWithin hO le_rfl).mono hYO)
  set B := |B₀| + |B₁| + ∑ c ∈ C, (|D₀ c| + |D₁ c|) with hB
  have hBpos : 0 ≤ B := by positivity
  have hBc : ∀ c ∈ C, |D₀ c| ≤ B ∧ |D₁ c| ≤ B := fun c hc => by
    have := Finset.single_le_sum (f := fun c => |D₀ c| + |D₁ c|) (fun a _ => by positivity) hc
    constructor <;> linarith [abs_nonneg (D₀ c), abs_nonneg (D₁ c), abs_nonneg B₀, abs_nonneg B₁]
  set K := |K₀| + B * Real.exp (δ * |R₀|) with hK
  have hmid : ∀ {a s : ℝ}, a ≤ B → s ≤ |R₀| → a ≤ K * Real.exp (-(δ * s)) := by
    intro a s ha hs
    calc a ≤ B * Real.exp (δ * |R₀| + -(δ * s)) :=
          ha.trans (le_mul_of_one_le_right hBpos (Real.one_le_exp (by nlinarith)))
      _ ≤ K * Real.exp (-(δ * s)) := by
          rw [Real.exp_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
            (Real.exp_pos _).le
  have hfar : ∀ {a E : ℝ}, 0 ≤ E → a ≤ K₀ * E → a ≤ K * E := fun hE ha =>
    ha.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self K₀).trans (le_add_of_nonneg_right (by positivity))) hE)
  refine ⟨K, by positivity, hf, hedge, fun x hx hge => ?_, fun c hc y hy hle => ?_⟩
  · rcases le_or_gt |R₀| |x.2| with hx' | hx'
    · obtain ⟨h₁, h₂⟩ := hmain x hx ((le_abs_self _).trans hx')
      exact ⟨hfar (Real.exp_pos _).le h₁, hfar (Real.exp_pos _).le h₂⟩
    · have hxM : x ∈ M := ⟨⟨hx.1.1, abs_le.1 hx'.le⟩, hge⟩
      rw [show -δ * |x.2| = -(δ * |x.2|) by ring,
        fderivWithin_of_mem_nhdsWithin (puncturedStrip_mem_nhdsWithin hx)
          (TR.uniqueDiffOn_strip x hx.1) ((hf.differentiableOn (by simp)) x hx)]
      exact ⟨hmid ((hB₀ x hxM).trans ((le_abs_self _).trans
          (by have : (0 : ℝ) ≤ ∑ c ∈ C, (|D₀ c| + |D₁ c|) := by positivity
              linarith [abs_nonneg B₁]))) hx'.le,
        hmid ((hB₁ x hxM).trans ((le_abs_self _).trans
          (by have : (0 : ℝ) ≤ ∑ c ∈ C, (|D₀ c| + |D₁ c|) := by positivity
              linarith [abs_nonneg B₀]))) hx'.le⟩
  · rcases le_or_gt y.2 (-|R₀|) with hy' | hy'
    · obtain ⟨h₁, h₂⟩ := hcorner c hc y hy (by linarith [le_abs_self R₀])
      exact ⟨hfar (Real.exp_pos _).le h₁, hfar (Real.exp_pos _).le h₂⟩
    · have hyY : y ∈ Y := by
        refine ⟨⟨hy.1, hy'.le, ?_⟩, hle⟩
        have h' : Real.exp (2 * π * y.2) < 1 := hle.trans_lt (by norm_num)
        nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos]
      have hyn : O ∈ 𝓝[strip] y :=
        mem_nhdsWithin.2 ⟨_, isOpen_deep, (hYO hyY).2, fun _ hw => ⟨hw.2, hw.1⟩⟩
      rw [show δ * y.2 = -(δ * -y.2) by ring, fderivWithin_of_mem_nhdsWithin hyn
        (TR.uniqueDiffOn_strip y hy) (((hg c hc).differentiableOn (by simp)) y (hYO hyY))]
      exact ⟨hmid ((hD₀ c hc y hyY).trans ((le_abs_self _).trans (hBc c hc).1)) (by linarith),
        hmid ((hD₁ c hc y hyY).trans ((le_abs_self _).trans (hBc c hc).2)) (by linarith)⟩

end Punctured

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T₀ T₁ : Set X} {e : X → E} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)}

/-- **Decay of a reading at an end.**  A graph over the end `σ t → +∞` that tends exponentially to
a point `v`, with its differential, is read with exponential decay by a map that is there a chart
along a curve vanishing at `v`. -/
theorem IsStripTarget.exists_reading_end_bound [FiniteDimensional ℝ E]
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W)
    {τ : ℝ → ℝ × ℝ} (hτ : ContDiff ℝ ∞ τ) {v : X}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, (τ s, v) ∈ W ∧ Ψ (τ s, v) = 0) {g : ℝ × ℝ → X}
    {f : ℝ × ℝ → Fin d → ℂ} {σ δ R₀ C₀ : ℝ} (hδ : 0 < δ)
    (hg : ∀ p ∈ strip, R₀ ≤ σ * p.2 → ContinuousWithinAt g strip p ∧
      DifferentiableWithinAt ℝ (e ∘ g) strip p ∧
      dist (e (g p)) (e v) ≤ C₀ * Real.exp (-δ * (σ * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ g) strip p‖ ≤ C₀ * Real.exp (-δ * (σ * p.2)))
    (hf : ∀ p ∈ strip, R₀ ≤ σ * p.2 → f =ᶠ[𝓝[strip] p] fun q => Ψ (τ q.1, g q)) :
    ∃ R₁ K : ℝ, 0 ≤ K ∧ ∀ p ∈ strip, R₁ ≤ σ * p.2 →
      ‖f p‖ ≤ K * Real.exp (-δ * (σ * p.2)) ∧
        ‖fderivWithin ℝ f strip p‖ ≤ K * Real.exp (-δ * (σ * p.2)) := by
  obtain ⟨r, hr, L, hL, hlip⟩ := T.exists_end_lipschitz hW hΨ hτ hv
  have hlim : Tendsto (fun t => C₀ * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C₀
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((eventually_ge_atTop R₀).and
    (hlim.eventually_le_const hr))
  refine ⟨R₁, L * |C₀|, by positivity, fun p hp hpR => ?_⟩
  obtain ⟨hR₀, hsmall⟩ := hR₁ _ hpR
  obtain ⟨hc, hd, h₀, h₁⟩ := hg p hp hR₀
  obtain ⟨k₀, k₁⟩ := hlip g strip p _ (TR.uniqueDiffOn_strip p hp) hp.1 hc hd hsmall h₀ h₁
  have hev := hf p hp hR₀
  have hle : L * (C₀ * Real.exp (-δ * (σ * p.2))) ≤
      L * |C₀| * Real.exp (-δ * (σ * p.2)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hL)
      (Real.exp_pos _).le
  rw [hev.eq_of_nhdsWithin hp, hev.fderivWithin_eq (hev.eq_of_nhdsWithin hp)]
  exact ⟨k₀.trans hle, k₁.trans hle⟩

end FloerAnalysis
