/-
Static changes of frame on a wide strip and coherent signs.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalFrames
import Canon.Lemmas.FloerAnalysis.SquareStrip.TurnedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClocks
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages

/-!
# Turns on a wide strip

If whole turns in the middle of the strip keep coherent signs of the operators on `[0, 1] × ℝ`, then
turns near them keep the signs of the operators on a wide strip around it, which has walls and
another unit of time.

## Main results

* `FloerAnalysis.Orientation.eventually_norm_middleTurn_sub_le`: turns at nearby places.
* `FloerAnalysis.Orientation.eventually_turnsSigns_wide`: **turns on a wide strip** keep coherent
  signs.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ} {α β : ℝ} {l l₀ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Turns of the values keep signs on the wide strip** if they are near finitely many given
turns. -/
private theorem eventually_turnsSigns {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) {σ : ℝ}
    {hσ : σ * σ = 1} {𝓛 : Type*} [Finite 𝓛]
    {b₀ : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (h : IsGreenLine hσ (timeGreen (intervalInverse 0 1)) b₀ τ) {𝓙 : Type*} [Finite 𝓙]
    {g₀ c₀ : 𝓙 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hg₀ : ∀ j, IsTurn (timeGreen (intervalInverse 0 1)) (.const ℝ (g₀ j)) (.const ℝ (c₀ j))) :
    ∀ᶠ A in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {r L α β c : ℝ} {hc : 0 < c} {𝓜 : Type*} {f : 𝓜 → 𝓛}
      {b : 𝓜 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {Q₀ : 𝓜 → ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths (IntervalFunctions d α β))
        (SquarePaths (IntervalFunctions d α β))}, 0 < r →
      (∀ s, ‖Q₀ s‖ ≤ A ∧ pageStripTerm 0 1 (Q₀ s) = .const ℝ (b₀ (f s)) ∧
        IsWideTerm K κ r L α β (Q₀ s) (.const ℝ (b s))) →
      IsGreenLine hσ (dilatedOperator hc (timeGreen (intervalInverse α β))) b τ' →
      KeepsWideSigns σ (2 * K) κ r L A hc (fun s => b₀ (f s)) b (fun s t => τ (f s) (f t)) τ' →
      ∀ {j : 𝓙} {s t s' t' : 𝓜} {g₁ : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
        {g c' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β},
        IsTurn (dilatedOperator hc (timeGreen (intervalInverse α β))) (.const ℝ g) (.const ℝ c') →
        g ∘L changeInterval 0 1 α β = changeInterval 0 1 α β ∘L g₁ →
        changeInterval α β 0 1 ∘L g = g₁ ∘L changeInterval α β 0 1 → ‖g₁ - g₀ j‖ ≤ ε →
        g₀ j ∘L b₀ (f s) = c₀ j + b₀ (f s') ∘L g₀ j →
        g₀ j ∘L b₀ (f t) = c₀ j + b₀ (f t') ∘L g₀ j →
        g ∘L b s = c' + b s' ∘L g → g ∘L b t = c' + b t' ∘L g →
        TurnsSigns (timeGreen (intervalInverse 0 1)) (g₀ j) (c₀ j)
          (greenHull σ (timeGreen (intervalInverse 0 1)) (b₀ (f s)) (b₀ (f t))) (τ (f s) (f t))
            (τ (f s') (f t')) →
        TurnsSigns (dilatedOperator hc (timeGreen (intervalInverse α β))) g c'
          (greenHull σ (dilatedOperator hc (timeGreen (intervalInverse α β))) (b s) (b t))
            (τ' s t) (τ' s' t') := by
  have hR : Function.Injective (timeGreen (intervalInverse (d := d) 0 1)) :=
    injective_timeGreen (isSymmetric_intervalInverse zero_lt_one subset_rfl)
      (injective_intervalInverse zero_lt_one)
  have hσκ : |σ * κ| ≤ κ := by
    have h1 : |σ| = 1 := by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul, abs_of_pos hκ]
  filter_upwards [h.eventually_turnsSigns hR hg₀ hκ] with A hA
  filter_upwards [hA] with ε hε
  intro r L α β c hc 𝓜 f b Q₀ τ' hr hb hτ' hk j s t s' t' g₁ g c' hg hJ hP hg₁ hs ht hs' ht' hsig
  refine hε (κ' := κ / c) (J := (dilatedPath (H := IntervalFunctions d α β) hc :
      SquarePaths _ →L[ℝ] _) ∘L (changeInterval 0 1 α β).compLpL 2 volume)
    (P := (changeInterval α β 0 1).compLpL 2 volume ∘L
      ((dilatedPath (H := IntervalFunctions d α β) hc).symm : SquarePaths _ →L[ℝ] _))
    (by positivity) hτ' ?_ hg ?_ ?_ hg₁ hs ht hs' ht' hsig
  · intro s t m n θ N hθ hN S S' hS hS'
    obtain ⟨hs₁, hs₂, hs₃⟩ := hb s
    obtain ⟨ht₁, ht₂, ht₃⟩ := hb t
    have h1 := hk (B := passage (σ * κ) (b s) (b t)) (B' := passage (σ * (κ / c)) (b s) (b t))
      (Q := stripPassage (σ * κ) (Q₀ s) (Q₀ t)) (θ := θ) (N := N) (s := s) (t := t)
      ((norm_stripPassage_le _ _ _).trans (max_le hs₁ ht₁)) hθ hN
    rw [pageStripTerm_stripPassage hs₂ ht₂] at h1
    exact h1 (tendsto_passage_atBot hσ hκ) (tendsto_passage_atTop hσ hκ)
      (tendsto_passage_atBot hσ hκ) (tendsto_passage_atTop hσ hκ)
      (isWideTerm_passage hs₃ ht₃ hK hr hσκ) (fun t => by
        rw [passage_apply, passage_apply, ← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc])
      hS hS'
  · intro f
    refine (compLpL_dilatedPath hc g _).trans (congrArg (dilatedPath hc) ?_)
    change g.compLpL 2 volume ((changeInterval 0 1 α β).compLpL 2 volume f) =
      (changeInterval 0 1 α β).compLpL 2 volume (g₁.compLpL 2 volume f)
    rw [compLpL_compLpL, hJ, ← compLpL_compLpL]
  · intro f
    obtain ⟨f, rfl⟩ := (dilatedPath hc).surjective f
    change (changeInterval α β 0 1).compLpL 2 volume ((dilatedPath hc).symm (g.compLpL 2 volume
      (dilatedPath hc f))) = g₁.compLpL 2 volume ((changeInterval α β 0 1).compLpL 2 volume
        ((dilatedPath hc).symm (dilatedPath hc f)))
    rw [compLpL_dilatedPath, (dilatedPath hc).symm_apply_apply, (dilatedPath hc).symm_apply_apply,
      compLpL_compLpL, hP, ← compLpL_compLpL]

/-- Frames on a larger interval. -/
private theorem IsFrameMul.comp_changeInterval {a b : ℝ}
    {g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {g₁ : IntervalFunctions d a b →L[ℝ] IntervalFunctions d a b} (h : IsFrameMul l g)
    (h₁ : IsFrameMul l g₁) : g ∘L changeInterval a b α β = changeInterval a b α β ∘L g₁ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 (h₁ (eq_hermitian f))
  filter_upwards [h (eq_hermitian (changeInterval a b α β f)), coeFn_changeInterval (α := α)
    (β := β) f, coeFn_changeInterval (α := α) (β := β) (g₁ f), ae_restrict_of_ae h1]
    with s h2 h3 h4 h5
  refine h2.trans (Eq.trans ?_ h4.symm)
  rw [h3]
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs, indicator_of_mem hs, h5 hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, map_zero, map_zero, map_zero]

private theorem IsFrameMul.changeInterval_comp {a b : ℝ}
    {g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {g₁ : IntervalFunctions d a b →L[ℝ] IntervalFunctions d a b} (h : IsFrameMul l g)
    (h₁ : IsFrameMul l g₁) (hI : Icc a b ⊆ Icc α β) :
    changeInterval α β a b ∘L g = g₁ ∘L changeInterval α β a b := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_changeInterval (α := a) (β := b) (g f),
    coeFn_changeInterval (α := a) (β := b) f, h₁ (eq_hermitian (changeInterval α β a b f)),
    ae_restrict_of_ae_restrict_of_subset hI (h (eq_hermitian f)),
    ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 hs
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [indicator_of_mem (hI hs), h4, h2, indicator_of_mem (hI hs)]

/-- Frames on a smaller interval. -/
private theorem IsFrameMul.restrict {a b : ℝ}
    {g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (h : IsFrameMul l g)
    (hI : Icc a b ⊆ Icc α β) :
    IsFrameMul l (changeInterval α β a b ∘L g ∘L changeInterval a b α β) := fun f v hf => by
  filter_upwards [hf, coeFn_changeInterval (α := a) (β := b) (g (changeInterval a b α β f)),
    ae_restrict_of_ae_restrict_of_subset hI (h (eq_hermitian (changeInterval a b α β f))),
    ae_restrict_of_ae_restrict_of_subset hI (coeFn_changeInterval (α := α) (β := β) f),
    ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 hs
  refine h2.trans ?_
  rw [indicator_of_mem (hI hs), h3, h4, indicator_of_mem hs, h1, (hermitian d).symm_apply_apply]

/-- Frames which differ little are near each other. -/
private theorem IsFrameMul.norm_sub_le
    {g g₀ : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (h : IsFrameMul l g)
    (h₀ : IsFrameMul l₀ g₀) {ε : ℝ} (hε : 0 ≤ ε) (hl : ∀ s ∈ Icc α β, ‖l s - l₀ s‖ ≤ ε) :
    ‖g - g₀‖ ≤ ‖(hermitian d).toContinuousLinearMap‖ *
      (ε * ‖(hermitian d).symm.toContinuousLinearMap‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h (eq_hermitian f), h₀ (eq_hermitian f), Lp.coeFn_sub (g f) (g₀ f),
    ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 hs
  change ‖(g f - g₀ f : IntervalFunctions d α β) s‖ ≤ _
  rw [h3, Pi.sub_apply, h1, h2, ← map_sub, ← sub_apply, mul_assoc, mul_assoc]
  exact (hermitian d).toContinuousLinearMap.le_opNorm_of_le ((l s - l₀ s).le_of_opNorm_le_of_le
    (hl s hs) ((hermitian d).symm.toContinuousLinearMap.le_opNorm (f s)))

/-- Whole turns depend continuously on their place. -/
theorem eventually_norm_middleTurn_sub_le (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ m c : ℝ, |m| ≤ L → |c - 1| ≤ L → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(middleTurn k ((s - m) / c) - middleTurn k s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ ≤ ε := by
  have h0 : Continuous (middleTurn k : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    ((TR.contDiff_endRotation _).comp contDiff_middleStep).continuous
  have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 1), ∀ s ∈ Icc (0 : ℝ) 1, ‖(middleTurn k ((s - z.1) / z.2) -
      middleTurn k s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h2 : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => (w.2 - w.1.1) / w.1.2) ((0, 1), s) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) one_ne_zero
    have h3 : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => ‖(middleTurn k ((w.2 - w.1.1) / w.1.2) -
        middleTurn k w.2 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖) ((0, 1), s) :=
      ((h0.continuousAt.comp h2).sub (h0.comp continuous_snd).continuousAt).norm
    refine h3.eventually_le_const ?_
    simpa using hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hδ] with L hL m c hm hc s hs
  exact h2 (y := (m, c)) ((max_le (by simpa [Real.dist_eq] using hm)
    (by simpa [Real.dist_eq] using hc)).trans_lt hL.2) s hs

/-- **Frames on a wide strip** which are near whole turns in the middle keep coherent signs. -/
theorem eventually_turnsSigns_wide {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) {𝓛 : Type*} [Finite 𝓛]
    {b₀ : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (h : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) b₀ τ) (J : Finset ℤ) :
    ∀ᶠ A in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {r L α β c : ℝ} {hc : 0 < c} {𝓜 : Type*} {f : 𝓜 → 𝓛}
      {b : 𝓜 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {Q₀ : 𝓜 → ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths (IntervalFunctions d α β))
        (SquarePaths (IntervalFunctions d α β))}, 0 < r → α ≤ 0 → 1 ≤ β →
      (∀ s, ‖Q₀ s‖ ≤ A ∧ pageStripTerm 0 1 (Q₀ s) = .const ℝ (b₀ (f s)) ∧
        IsWideTerm K κ r L α β (Q₀ s) (.const ℝ (b s))) →
      IsGreenLine (one_mul (1 : ℝ)) (dilatedOperator hc (timeGreen (intervalInverse α β))) b τ' →
      KeepsWideSigns 1 (2 * K) κ r L A hc (fun s => b₀ (f s)) b (fun s t => τ (f s) (f t)) τ' →
      ∀ {k : ℤ} {s t s' t' : 𝓜} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {g c' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}, k ∈ J →
        IsInnerFrame α β l → (∀ x ∈ Icc (0 : ℝ) 1, ‖l x - middleTurn k x‖ ≤ ε) →
        IsFrameTurn l g c' → g ∘L b s = c' + b s' ∘L g → g ∘L b t = c' + b t' ∘L g →
        FramesTurnSigns (middleTurn k) b₀ τ (f s) (f t) (f s') (f t') →
        TurnsSigns (dilatedOperator hc (timeGreen (intervalInverse α β))) g c'
          (greenHull 1 (dilatedOperator hc (timeGreen (intervalInverse α β))) (b s) (b t))
            (τ' s t) (τ' s' t') := by
  choose g₀ c₀ hg₀ using fun k : ℤ =>
    (isInnerFrame_middleTurn (d := d) (α := 0) (β := 1) k (by norm_num)
      (by norm_num)).exists_isFrameTurn zero_lt_one
  have hturn (k : ℤ) :
      IsTurn (timeGreen (intervalInverse 0 1)) (.const ℝ (g₀ k)) (.const ℝ (c₀ k)) := by
    have h1 := hg₀ k
    rw [← funext (movedTurn_of_ge k (σ := 1) (by norm_num))] at h1
    exact h1.isTurn (isFramePath_movedTurn k) (right_mem_Icc.2 zero_le_one)
  filter_upwards [eventually_turnsSigns hK hκ h fun k : J => hturn k] with A hA
  obtain ⟨δ, hA, hδ⟩ := (hA.and self_mem_nhdsWithin).exists
  have h1 : Tendsto (fun ε => ‖(hermitian d).toContinuousLinearMap‖ *
      (ε * ‖(hermitian d).symm.toContinuousLinearMap‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ε => ‖(hermitian d).toContinuousLinearMap‖ *
      (ε * ‖(hermitian d).symm.toContinuousLinearMap‖) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_le_const hδ, self_mem_nhdsWithin] with ε hε hε0
  intro r L α β c hc 𝓜 f b Q₀ τ' hr hα hβ hb hτ' hk k s t s' t' l g c' hkJ hl hlk hg hs ht hsig
  have hI : Icc (0 : ℝ) 1 ⊆ Icc α β := Icc_subset_Icc hα hβ
  obtain ⟨h2, h3, h4⟩ := hsig (hg₀ k)
  have h5 := hg.isFrameMul.restrict hI
  exact hA hr hb hτ' hk (j := ⟨k, hkJ⟩) (hl.isTurn (by linarith) hg hc)
    (hg.isFrameMul.comp_changeInterval h5) (hg.isFrameMul.changeInterval_comp h5 hI)
    ((h5.norm_sub_le (hg₀ k).isFrameMul (le_of_lt hε0) hlk).trans hε) h2 h3 hs ht h4

end FloerAnalysis.Orientation
