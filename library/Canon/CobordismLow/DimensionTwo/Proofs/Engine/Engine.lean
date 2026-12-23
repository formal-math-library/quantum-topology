import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Colours
import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Compensation

/-!
# The engine

A family on lines with null zero sets over a compact set of parameters has a change by the
derivative along the lines of a small function, supported in a compact part of a window, which
keeps a compact set of valid points valid and makes the family valid in a smaller window over
a compact set of parameters in the interior.  Added to the time, that function makes the
derivative of the time along the lines valid there.

## Main results

* `CobordismLow.DimensionTwo.exists_engine`: the engine.
-/

open Set Filter Function Canon.Bordism MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {d : ℕ}

/-- A smooth function of the time which is zero up to one time and one from another on has a
bounded derivative, zero before the first. -/
theorem exists_bound_deriv_step {Φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ Φ) {c₁ c₂ : ℝ}
    (h₀ : ∀ s ≤ c₁, Φ s = 0) (h₁ : ∀ s, c₂ ≤ s → Φ s = 1) :
    ∃ C, ∀ s, |deriv Φ s| ≤ C ∧ (s < c₁ → deriv Φ s = 0) := by
  have hout : ∀ s, s < c₁ ∨ c₂ < s → deriv Φ s = 0 := fun s hs' ↦ by
    rcases hs' with hs' | hs'
    · have e : Φ =ᶠ[𝓝 s] fun _ ↦ 0 := (gt_mem_nhds hs').mono fun u hu ↦ h₀ u hu.le
      rw [e.deriv_eq]
      exact deriv_const s 0
    · have e : Φ =ᶠ[𝓝 s] fun _ ↦ 1 := (lt_mem_nhds hs').mono fun u hu ↦ h₁ u hu.le
      rw [e.deriv_eq]
      exact deriv_const s 1
  obtain ⟨C, hC⟩ := (hs.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := c₁) (b := c₂)) fun s hs' ↦
      hout s ((not_and_or.1 hs').imp not_le.1 not_le.1))
  exact ⟨C, fun s ↦ ⟨(Real.norm_eq_abs _).symm.trans_le (hC s), fun hs' ↦ hout s (.inl hs')⟩⟩

/-- **The engine.** A small function `h`, zero outside a compact part of the window over the
interior of `O`, such that the family changed by its derivative along the lines, with a new label
equal to the old one there, is valid on `V` and in the inner window over `K`. -/
theorem exists_engine {f g : (ℝ × ℝ) × (Fin d → ℝ) → ℝ} (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {V : Set ((ℝ × ℝ) × (Fin d → ℝ))} (hV : IsCompact V)
    (hVv : ∀ q ∈ V, IsValidPoint f g q) {O K : Set (ℝ × (Fin d → ℝ))} (hO : IsCompact O)
    (hK : IsCompact K) (hKO : K ⊆ interior O) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (linePoint s z) = 0} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (h g' : (ℝ × ℝ) × (Fin d → ℝ) → ℝ) (Z : Set ((ℝ × ℝ) × (Fin d → ℝ))),
      IsSmoothAlongFibres h univ ∧ Continuous g' ∧ IsCompact Z ∧
      (∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ interior O) ∧
      (∀ q ∉ Z, h q = 0 ∧ g' q = g q) ∧ (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q, q ∈ V ∨ (q.1.1 ∈ Icc (-r) r ∧ lineParam q ∈ K) →
        IsValidPoint (fun q ↦ f q + fibreDeriv h q (1, 0)) g' q := by
  obtain ⟨c₁, c₂, hrc, hc, hcR⟩ : ∃ c₁ c₂, r < c₁ ∧ c₁ < c₂ ∧ c₂ < R :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith, by linarith⟩
  let Φ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - c₁) / (c₂ - c₁))
  have hΦ : ContDiff ℝ ∞ Φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hΦ₀ : ∀ s ≤ c₁, Φ s = 0 := fun s hs ↦ Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1 := fun s hs ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  obtain ⟨C, hC⟩ := exists_bound_deriv_step hΦ hΦ₀ hΦ₁
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  obtain ⟨η, hη, hmargin⟩ := exists_margin hf hg (contDiff_infty_iff_deriv.1 hΦ).2 hV hVv
  obtain ⟨ε₀, hε₀, hε₀η, hε₀2, hε₀C⟩ : ∃ e > 0, e ≤ η ∧ 2 * e ≤ ε ∧ (C + 3) * e ≤ ε :=
    ⟨min η (min (ε / 2) (ε / (C + 3))), by positivity, min_le_left _ _,
      by linarith [(min_le_right η (min (ε / 2) (ε / (C + 3)))).trans (min_le_left _ _)],
      (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨f', g', Z, hf', hg', hZ, hZO, hZV, heq, hval, hsmall, hint⟩ :=
    exists_valid_family hf hg hV hVv hO hK hKO hrR hnull hε₀
  let D : (ℝ × ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ f' q - f q
  have hD : IsSmoothAlongFibres D univ :=
    IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (f' q, f q))
      (g := fun v : ℝ × ℝ ↦ v.1 - v.2) (contDiff_fst.sub contDiff_snd)
      (hf'.prodMk hf) isOpen_univ
  have hDx : ∀ q, fibreDeriv D q (0, 1) = fibreDeriv f' q (0, 1) - fibreDeriv f q (0, 1) :=
    fun q ↦ (hasDerivAt_snd hD q.1.1 q.1.2 q.2).unique
      ((hasDerivAt_snd hf' q.1.1 q.1.2 q.2).sub (hasDerivAt_snd hf q.1.1 q.1.2 q.2))
  obtain ⟨h, Z', hh, hZ', hZZ', hZ'O, hzero, hbd, hder⟩ :=
    exists_compensation hD hΦ (R := R) (c₁ := c₁) (c₂ := c₂)
      ⟨by linarith, by linarith⟩ ⟨by linarith, hcR⟩ hΦ₀ hΦ₁
      (fun s ↦ abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩)
      (fun s ↦ (hC s).1) hZ hZO (fun q hq ↦ sub_eq_zero.2 (heq q hq).1) hε₀.le hsmall
      fun z v hv ↦ ⟨(hint z v hv).1, by simpa only [hDx] using (hint z v hv).2⟩
  refine ⟨h, g', Z', hh, hg', hZ', hZ'O,
    fun q hq ↦ ⟨hzero q hq, (heq q fun hc ↦ hq (hZZ' hc)).2⟩,
    fun q ↦ ⟨(hbd q).1.trans hε₀2, (hbd q).2.trans hε₀C⟩, fun q hq ↦ ?_⟩
  -- along the line the change is the change of the family less a multiple of the step
  let I : ℝ := linePrimitive (-R) D (linePoint R (lineParam q))
  have hI : |I| ≤ η :=
    ((hint (lineParam q) R ⟨by linarith, le_rfl⟩).1).trans hε₀η
  have hline : ∀ u, f (linePoint u (lineParam q)) +
      fibreDeriv h (linePoint u (lineParam q)) (1, 0) =
        f' (linePoint u (lineParam q)) - I * deriv Φ u := fun u ↦ by
    rw [hder]
    simp only [D, I, linePoint, lineParam]
    ring
  rcases hq with hq | ⟨hqs, hqK⟩
  · have hqZ : q ∉ Z := fun hc ↦ Set.disjoint_left.1 hZV hc hq
    refine IsValidAt.congr (hmargin I hI q hq) ?_ (heq q hqZ).2
    filter_upwards [((continuous_linePoint.comp (Continuous.prodMk_left (lineParam q))).tendsto'
      q.1.1 q rfl).eventually (hZ.isClosed.isOpen_compl.mem_nhds hqZ)] with u hu
    exact (hline u).trans (by rw [(heq (linePoint u (lineParam q)) hu).1]; rfl)
  · refine IsValidAt.congr (hval (lineParam q) hqK q.1.1 hqs) ?_ rfl
    refine (gt_mem_nhds (show q.1.1 < c₁ by linarith [hqs.2])).mono fun u hu ↦ ?_
    exact (hline u).trans (by rw [(hC u).2 hu, mul_zero, sub_zero]; rfl)

end CobordismLow.DimensionTwo
