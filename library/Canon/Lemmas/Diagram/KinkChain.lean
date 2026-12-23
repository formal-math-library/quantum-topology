/-
The chain of curves at a kink, in the coordinates of the model: from the finger with a kink,
through the kink and the finger of the model, to the capped finger.
-/
import Canon.Lemmas.Diagram.KinkFingerSegments
import Canon.Lemmas.Diagram.KinkPicture
import Canon.Lemmas.Diagram.KinkTipSegments

/-!
# The chain of curves at a kink

For the data of a kink (`Diagram.IsKinkData`) the explicit functions `Diagram.kinkFst`,
`Diagram.kinkSnd` and `Diagram.fingerSnd` of the model give the chain of curves of
`Diagram.IsKinkChain`.

## Main results

* `Diagram.IsKinkZone.isKinkChain`: the functions of the model, for a zone of the turn, form
  the chain of curves.
* `Diagram.exists_isKinkChain`: for the data of a kink there is a chain of curves.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-! ### Bounds for the functions of the model -/

/-- On `[-4, c]` with `12 ≤ c` the gap function is bounded by `c - 6`. -/
theorem abs_bigonGap_le_sub {x c : ℝ} (h4 : -4 ≤ x) (hx : x ≤ c) (hc : 12 ≤ c) :
    |bigonGap x| ≤ c - 6 := by
  rw [abs_le]
  rcases le_or_gt x (-2) with h2 | h2
  · rw [bigonGap_of_le h2]
    constructor <;> linarith
  · rcases le_or_gt x 2 with h2' | h2'
    · have h1 := bigonGap_le_of_abs_le (abs_le.2 ⟨h2.le, h2'⟩)
      have h3 : -6 ≤ bigonGap x := by
        have h0 := softAbs_nonneg x
        unfold bigonGap
        linarith
      constructor <;> linarith
    · rw [bigonGap_of_ge h2'.le]
      constructor <;> linarith

/-- A product of a sign, of a number between `-1` and `1` and of a bounded number is bounded. -/
theorem abs_neg_mul_mul_le {θ g G : ℝ} (hτ : |τ| = 1) (hθ : |θ| ≤ 1) (hg : |g| ≤ G) :
    |-τ * θ * g| ≤ G := by
  rw [abs_mul, abs_mul, abs_neg, hτ, one_mul]
  calc |θ| * |g| ≤ 1 * G := mul_le_mul hθ hg (abs_nonneg g) zero_le_one
    _ = G := one_mul G

/-- A mean of two bounded numbers is bounded. -/
theorem abs_mix_le {χ A B G : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hA : |A| ≤ G) (hB : |B| ≤ G) :
    |(1 - χ) * A + χ * B| ≤ G := by
  rw [abs_le] at hA hB ⊢
  have h1' : 0 ≤ 1 - χ := sub_nonneg.2 h1
  constructor
  · nlinarith [mul_nonneg h1' (by linarith [hA.1] : 0 ≤ A + G),
      mul_nonneg h0 (by linarith [hB.1] : 0 ≤ B + G)]
  · nlinarith [mul_nonneg h1' (by linarith [hA.2] : 0 ≤ G - A),
      mul_nonneg h0 (by linarith [hB.2] : 0 ≤ G - B)]

/-- From `29` on the second coordinate of the model kink is the given one. -/
theorem kinkSnd_of_ge {s : ℝ} (hX : 29 ≤ X s) : kinkSnd X Yc σ d τ s = Yc s := by
  unfold kinkSnd
  rw [kinkCutoff_of_ge hX]
  ring

/-- From `29` on the second coordinate of the model finger is the given one. -/
theorem fingerSnd_of_ge {s : ℝ} (hX : 29 ≤ X s) : fingerSnd X Yc σ d τ s = Yc s := by
  unfold fingerSnd
  rw [kinkCutoff_of_ge hX]
  ring

/-- Where the first coordinate of the data is at most `c`, with `12 ≤ c ≤ 29`, the second
coordinates of the model kink and of the model finger are at most `c - 6` in absolute value. -/
theorem IsKinkData.abs_snd_le (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s c : ℝ}
    (hs : s ∈ Set.Ioo α β) (hX : X s ≤ c) (hc : 12 ≤ c) (hc' : c ≤ 29) :
    |kinkSnd X Yc σ d τ s| ≤ c - 6 ∧ |fingerSnd X Yc σ d τ s| ≤ c - 6 := by
  have hg : |bigonGap (X s)| ≤ c - 6 := abs_bigonGap_le_sub (h.le_fst hs) hX hc
  have hr : |roundedAbs (bigonGap (X s))| ≤ c - 6 := by
    rw [abs_of_pos (roundedAbs_pos _)]
    exact roundedAbs_le_of_abs_le (by linarith) hg
  have hY : |Yc s| ≤ c - 6 := (h.flat s hs (hX.trans hc')).trans (by linarith)
  exact ⟨abs_mix_le (kinkCutoff_nonneg _) (kinkCutoff_le_one _)
      (abs_neg_mul_mul_le h.abs_sign (abs_kinkTurn_le σ d s) hg) hY,
    abs_mix_le (kinkCutoff_nonneg _) (kinkCutoff_le_one _)
      (abs_neg_mul_mul_le h.abs_sign (abs_kinkTurn_le σ d s) hr) hY⟩

/-- The first coordinate of the model kink is at least `-5`; near the tip, where `X ≤ -2`, it
is at most `-2`. -/
theorem IsKinkData.kinkFst_mem (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Set.Ioo α β) :
    -5 ≤ kinkFst X Yc σ d τ s ∧ (X s ≤ -2 → kinkFst X Yc σ d τ s ≤ -2) := by
  rcases le_or_gt (X s) (-2) with hX | hX
  · rw [kinkFst_of_le hX]
    have h1 := one_le_roundedAbs (kinkSnd X Yc σ d τ s)
    have h2 := roundedAbs_le_of_abs_le (by norm_num) (h.abs_kinkSnd_le (d := d) hs hX)
    exact ⟨by linarith, fun _ => by linarith⟩
  · rw [kinkFst_of_gt hX]
    exact ⟨by linarith, fun h2 => absurd h2 (not_le.2 hX)⟩

/-! ### The chain -/

/-- **The chain of curves of the model.**  For the data of a kink and a zone of the turn, the
functions `kinkFst`, `kinkSnd` and `fingerSnd` of the model form the chain of curves. -/
theorem IsKinkZone.isKinkChain (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    IsKinkChain X Yc Y₅ α β a b τ (kinkFst X Yc σ d τ) (kinkSnd X Yc σ d τ)
      (fingerSnd X Yc σ d τ) where
  contDiffOn := ⟨hz.contDiffOn_kinkFst h,
    contDiffOn_kinkSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ,
    contDiffOn_fingerSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ⟩
  outer s _ hX := ⟨kinkFst_of_gt (by linarith), kinkSnd_of_ge hX, fingerSnd_of_ge hX⟩
  inner s hs hX := by
    obtain ⟨h1, h2⟩ := h.kinkFst_mem (d := d) hs
    obtain ⟨h3, h4⟩ := h.abs_snd_le (d := d) hs hX (by norm_num) le_rfl
    refine ⟨h1, ?_, h3.trans (by norm_num), h4.trans (by norm_num)⟩
    rcases le_or_gt (X s) (-2) with hX' | hX'
    · linarith [h2 hX']
    · rw [kinkFst_of_gt hX']
      exact hX
  regular₀₁ := hz.isRegularArc_kinkSnd h
  regular₁₂ := hz.isRegularArc_kinkFst_kinkSnd h
    (by simpa using hz.isRegularArc_kinkSnd h 1 (by simp))
  regular₃₄ := hz.isRegularArc_kinkFst_fingerSnd h
    (by simpa using hz.isRegularArc_fingerSnd h 0 (by simp))
  regular₄₅ := hz.isRegularArc_fingerSnd h
  kink := hz.exists_kink_eq_iff h
  finger := hz.exists_finger_eq_iff h
  eq_of_lt s hs hX := by
    rcases le_or_gt (X s) (-2) with hX' | hX'
    · linarith [(h.kinkFst_mem (d := d) hs).2 hX']
    · rw [kinkFst_of_gt hX'] at hX
      have hg : bigonGap (X s) = X s - 6 := bigonGap_of_ge (by linarith)
      have hr : roundedAbs (bigonGap (X s)) = bigonGap (X s) := by
        rw [roundedAbs_eq_abs (by rw [hg]; nlinarith), abs_of_nonneg (by rw [hg]; linarith)]
      unfold fingerSnd kinkSnd
      rw [hr]
  mem_box s hs hX := by
    refine ⟨(h.kinkFst_mem (d := d) hs).1, ?_⟩
    rcases le_or_gt (X s) (-2) with hX' | hX'
    · have h1 := h.abs_kinkSnd_le (d := d) hs hX'
      have h2 : fingerSnd X Yc σ d τ s = -kinkSnd X Yc σ d τ s := by
        rw [fingerSnd_of_le_neg_two (h.le_fst hs) hX', kinkSnd_of_le_neg_two hX']
      rw [h2, abs_neg]
      exact ⟨h1.trans (by norm_num), h1.trans (by norm_num)⟩
    · rw [kinkFst_of_gt hX'] at hX
      obtain ⟨h3, h4⟩ := h.abs_snd_le (d := d) hs hX (by norm_num) (by norm_num)
      exact ⟨h3.trans (by norm_num), h4.trans (by norm_num)⟩
  crossing := by
    obtain ⟨ha, hb, -, -⟩ := h.crossing
    have h6 : bigonGap 6 = 0 := by
      rw [bigonGap_of_ge (by norm_num)]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kinkFst_of_gt (by rw [ha]; norm_num), ha]
    · rw [kinkSnd_of_le (by rw [ha]; norm_num), ha, h6, mul_zero]
    · rw [kinkFst_of_gt (by rw [hb]; norm_num), hb]
    · rw [kinkSnd_of_le (by rw [hb]; norm_num), hb, h6, mul_zero]
  line_fst := by
    have ha : a ∈ Set.Ioo α β := ⟨h.mem_fst.1, h.mem_fst.2.trans h.tip_mem.2⟩
    have hc : ContinuousAt X a :=
      h.contDiffOn_fst.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ha)
    have hX : ∀ᶠ s in 𝓝 a, -2 < X s :=
      hc.eventually (lt_mem_nhds (by rw [h.crossing.1]; norm_num))
    filter_upwards [hz.eventually_kinkSnd_fst h, hX] with s h1 h2
    rw [h1, kinkFst_of_gt h2]
  line_snd := by
    have hb : b ∈ Set.Ioo α β := ⟨h.tip_mem.1.trans h.mem_snd.1, h.mem_snd.2⟩
    have hc : ContinuousAt X b :=
      h.contDiffOn_fst.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hb)
    have hX : ∀ᶠ s in 𝓝 b, -2 < X s :=
      hc.eventually (lt_mem_nhds (by rw [h.crossing.2.1]; norm_num))
    filter_upwards [hz.eventually_kinkSnd_snd h, hX] with s h1 h2
    rw [h1, kinkFst_of_gt h2]

/-- **The chain of curves at a kink, in the coordinates of the model.**  For the data of a
kink there are functions `X₂`, `Y₁`, `Y₃` which give a chain of curves from the finger with the
kink, through the kink and the finger of the model, to the capped finger. -/
theorem exists_isKinkChain {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ : ℝ}
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∃ X₂ Y₁ Y₃ : ℝ → ℝ, IsKinkChain X Yc Y₅ α β a b τ X₂ Y₁ Y₃ := by
  obtain ⟨d, hz⟩ := h.exists_isKinkZone
  exact ⟨_, _, _, hz.isKinkChain h⟩

end Diagram
