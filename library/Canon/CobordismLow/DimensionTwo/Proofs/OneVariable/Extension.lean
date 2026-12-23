import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Sweep
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Windows

/-!
# Extension of valid families of functions of one variable

A compact family of labelled functions on an interval, positive near its left end and valid to
the right of a continuous position, becomes valid everywhere by the sweep.  The new family is an
explicit expression in the old one, in the position and in a number per parameter close to the
label at the position lowered a little, so it is as smooth in the parameters as these three.  It
is the old family to the right of the position and in front of the margin; in particular nothing
changes at parameters whose position is at the margin.

## Main definitions

* `CobordismLow.DimensionTwo.sweptFun`, `CobordismLow.DimensionTwo.sweptLabel`: the swept family.

## Main results

* `CobordismLow.DimensionTwo.exists_isValidAt_swept`: constants making the swept family valid.
-/

open Set Filter Function Canon.Bordism Real
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type*}

/-- The cut-off of the sweep: zero up to `p` and one from `p + r` on. -/
def sweepCutoff (p r s : ℝ) : ℝ :=
  smoothTransition ((s - p) / r)

/-- The cut-off vanishes up to its start. -/
theorem sweepCutoff_of_le {p r s : ℝ} (hr : 0 < r) (hs : s ≤ p) : sweepCutoff p r s = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)

/-- The cut-off is one from its end on. -/
theorem sweepCutoff_of_add_le {p r s : ℝ} (hr : 0 < r) (hs : p + r ≤ s) :
    sweepCutoff p r s = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith))

/-- The swept family: the sweep terms, the first one only for positions away from the margin,
cut off at the margin `[p, p + r]`. -/
def sweptFun (F : ℝ × P → ℝ) (p r δ M T : ℝ) (c w : P → ℝ) (z : ℝ × P) : ℝ :=
  F z + sweepCutoff p r z.1 *
    sweepTerm δ M T (sweepCutoff (p + r + δ) δ (c z.2) * w z.2) (c z.2 - z.1)

/-- The label of the swept family. -/
def sweptLabel (U : ℝ × P → ℝ) (p r δ L : ℝ) (c : P → ℝ) (z : ℝ × P) : ℝ :=
  U z + sweepCutoff p r z.1 *
    (sweepLabel δ L (U (max z.1 (c z.2), z.2)) (c z.2 - z.1) - U z)

variable {F U : ℝ × P → ℝ} {p r δ M T L : ℝ} {c w : P → ℝ} {z : ℝ × P}

/-- The sweep changes nothing in front of the margin and to the right of the position. -/
theorem swept_eq_self (hr : 0 < r) (hδ : 0 < δ) (hz : z.1 ≤ p ∨ c z.2 ≤ z.1) :
    sweptFun F p r δ M T c w z = F z ∧ sweptLabel U p r δ L c z = U z := by
  rcases hz with hz | hz
  · simp [sweptFun, sweptLabel, sweepCutoff_of_le hr hz]
  · simp [sweptFun, sweptLabel, sweepTerm, sweepLabel, max_eq_left hz,
      expNegInvGlue.zero_of_nonpos (show c z.2 - z.1 ≤ 0 by linarith),
      expNegInvGlue.zero_of_nonpos (show c z.2 - z.1 - 2 * δ / 3 ≤ 0 by linarith),
      max_eq_right (show c z.2 - z.1 - δ / 2 ≤ 0 by linarith)]

/-- The new label is continuous. -/
theorem continuous_sweptLabel [TopologicalSpace P] (hU : Continuous U) (hc : Continuous c) :
    Continuous (sweptLabel U p r δ L c) := by
  unfold sweptLabel sweepCutoff sweepLabel
  exact hU.add ((smoothTransition.continuous.comp (by fun_prop)).mul
    (((hU.comp ((continuous_fst.max (hc.comp continuous_snd)).prodMk continuous_snd)).add
      (by fun_prop)).sub hU))

/-- Constants of the sweep.  For a compact family positive on `[a, p + 2 * r]` and valid from the
position on, there are constants such that the swept family is valid on `[a, b]`, for every choice
of the numbers `w` in the margin `ε` around the label at the position lowered by `2 * ε`. -/
theorem exists_isValidAt_swept [TopologicalSpace P] [CompactSpace P]
    (hF : IsContDiffAlongFibres 2 F univ) (hU : Continuous U) {a b : ℝ} (hap : a ≤ p) (hr : 0 < r)
    (hc : Continuous c) (hcb : ∀ q, c q ∈ Icc p b)
    (hpos : ∀ q, ∀ s ∈ Icc a (p + 2 * r), 0 < F (s, q))
    (hvalid : ∀ q, ∀ s ∈ Icc (c q) b,
      IsValidAt (fun x => F (x, q)) (fun x => U (x, q)) s) :
    ∃ ε > 0, ∃ δ > 0, ∃ M T L : ℝ, ∀ w : P → ℝ, (∀ q, |w q - (U (c q, q) - 2 * ε)| ≤ ε) →
      ∀ q, ∀ s ∈ Icc a b, IsValidAt (fun x => sweptFun F p r δ M T c w (x, q))
        (fun x => sweptLabel U p r δ L c (x, q)) s := by
  obtain ⟨η', hη', δ₀, hδ₀, hwin⟩ := exists_window_margin hF hU
    (isCompact_range (hc.prodMk continuous_id)) (by
      rintro _ ⟨q, rfl⟩
      exact hvalid q (c q) ⟨le_rfl, (hcb q).2⟩)
  obtain ⟨B', hB'⟩ := exists_jet_bound hF hU a b
  obtain ⟨m, hm, hFm⟩ := (isCompact_Icc.prod isCompact_univ).exists_forall_le'
    (s := Icc a (p + 2 * r) ×ˢ (univ : Set P)) (continuousOn_univ.1 hF.continuousOn).continuousOn
    (a := 0) fun z hz => hpos z.2 z.1 hz.1
  obtain ⟨B, hB₀, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ (q : P), ∀ s ∈ Icc a b, |F (s, q)| ≤ B ∧
      |deriv (fun x ↦ F (x, q)) s| ≤ B ∧ |deriv (deriv fun x ↦ F (x, q)) s| ≤ B ∧
        |U (s, q)| ≤ B :=
    ⟨max B' 0, le_max_right .., fun q s hs =>
      ⟨(hB' q s hs).1.trans (le_max_left ..), (hB' q s hs).2.1.trans (le_max_left ..),
        (hB' q s hs).2.2.1.trans (le_max_left ..), (hB' q s hs).2.2.2.trans (le_max_left ..)⟩⟩
  obtain ⟨η, hη, hηm, hηη'⟩ : ∃ η > 0, η ≤ m ∧ η ≤ η' :=
    ⟨min m η', lt_min hm hη', min_le_left .., min_le_right ..⟩
  obtain ⟨ε, hε, hεη, hε4⟩ : ∃ ε > 0, 4 * ε ≤ η' ∧ 4 * ε ≤ 1 :=
    ⟨min η' 1 / 4, by positivity, by linarith [min_le_left η' 1], by linarith [min_le_right η' 1]⟩
  obtain ⟨δ, hδ, hδδ₀, hδ4, hδr, hδη⟩ :
      ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ 1 / 4 ∧ 2 * δ ≤ r ∧ (4 * B + 1) * δ ≤ η := by
    refine ⟨min (min δ₀ (1 / 4)) (min (r / 2) (η / (4 * B + 1))), by positivity,
      (min_le_left ..).trans (min_le_left ..), (min_le_left ..).trans (min_le_right ..), ?_, ?_⟩
    · linarith [(min_le_right (min δ₀ (1 / 4)) (min (r / 2) (η / (4 * B + 1)))).trans
        (min_le_left ..)]
    · rw [← le_div_iff₀' (by positivity)]
      exact (min_le_right ..).trans (min_le_right ..)
  have hηB : 4 * B * δ ^ 2 < η := by nlinarith
  have hr₂ : 0 < expNegInvGlue (δ / 2) := expNegInvGlue.pos_of_pos (by linarith)
  have hr₃ : 0 < expNegInvGlue (δ / 3) := expNegInvGlue.pos_of_pos (by linarith)
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, B < M * η * expNegInvGlue (δ / 2) := by
    refine ⟨(B + 1) / (η * expNegInvGlue (δ / 2)), by positivity, ?_⟩
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨T, hT₀, hT⟩ : ∃ T > 0, B + M * (B + 1) < T * expNegInvGlue (δ / 3) := by
    refine ⟨(B + M * (B + 1) + 1) / expNegInvGlue (δ / 3), by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hr₃.ne']
    linarith
  obtain ⟨L, hL⟩ : ∃ L, B < L * (δ / 6) :=
    ⟨(B + 1) / (δ / 6), by rw [div_mul_cancel₀ _ (by positivity)]; linarith⟩
  refine ⟨ε, hε, δ, hδ, M, T, L, fun w hw q s hs => ?_⟩
  have hζ₀ := smoothTransition.nonneg ((c q - (p + r + δ)) / δ)
  have hζ₁ := smoothTransition.le_one ((c q - (p + r + δ)) / δ)
  have hcab : c q ∈ Icc a b := ⟨hap.trans (hcb q).1, (hcb q).2⟩
  obtain ⟨hUc₁, hUc₂⟩ := abs_le.1 (hB q (c q) hcab).2.2.2
  obtain ⟨hw₁, hw₂⟩ := abs_le.1 (hw q)
  set ζ := sweepCutoff (p + r + δ) δ (c q) with hζ
  have hwB : |ζ * w q| ≤ B + 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ζ from hζ₀)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hζ₁).trans
      (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases le_or_gt s (p + r) with hsr | hsr
  · -- the margin
    refine isValidAt_of_ne_zero (ne_of_gt ?_)
    have hFs : 0 < F (s, q) := hpos q s ⟨hs.1, by linarith⟩
    refine add_pos_of_pos_of_nonneg hFs (mul_nonneg (smoothTransition.nonneg _) ?_)
    rcases le_or_gt (c q) (p + r + δ) with hcq | hcq
    · simp [sweepTerm, sweepCutoff_of_le hδ hcq, mul_nonneg, hT₀.le, expNegInvGlue.nonneg]
    · exact (hB₀.trans_lt (lt_sweepTerm hδ (by linarith) hM₀.le hT₀.le hwB hT)).le
  -- the cut-off is one
  have he : ∀ᶠ x in 𝓝 s, sweepCutoff p r x = 1 :=
    (lt_mem_nhds hsr).mono fun x hx => sweepCutoff_of_add_le hr hx.le
  refine IsValidAt.congr (isValidAt_sweep (f := fun x => F (x, q)) (g := fun x => U (x, q))
    (c := c q) (w := ζ * w q) (M := M) (T := T) (L := L) ?_ hδ hδ4 hη hηB (hB q s hs).1
    (hB q s hs).2.1 (hB q s hs).2.2.1 hUc₁ hwB ?_ hM hT hL ?_
    fun h => hvalid q s ⟨h, hs.2⟩) ?_ ?_
  · exact contDiff_iff_contDiffAt.2 fun x => hF.1 (x, q) (mem_univ _)
  · intro h
    have : 0 < w q := pos_of_mul_pos_right h hζ₀
    linarith
  · intro hsc hcs
    rcases le_or_gt (c q) (p + 2 * r) with hcq | hcq
    · exact .inl (hηm.trans ((hFm (s, q) ⟨⟨hs.1, by linarith⟩, mem_univ _⟩).trans (le_abs_self _)))
    have hζe : ζ = 1 := sweepCutoff_of_add_le hδ (by linarith)
    have hsI : s ∈ Icc (c q - δ) (c q) := ⟨hcs.le, hsc.le⟩
    rw [hζe, one_mul]
    rcases hwin (c q, q) ⟨q, rfl⟩ δ hδδ₀ with h | h | ⟨hu, h⟩ | ⟨hu, h⟩
    · exact .inl (hηη'.trans (h s hsI))
    · exact .inr (.inl (hηη'.trans (h s hsI)))
    · exact .inr (.inr (.inl ⟨by linarith,
        (h s hsI).imp (fun h => h.trans (by linarith)) (fun h => hηη'.trans h)⟩))
    · exact .inr (.inr (.inr ⟨by linarith, by linarith,
        (h s hsI).imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))⟩))
  · filter_upwards [he] with x hx
    simp [sweptFun, hx, hζ]
  · simp [sweptLabel, sweepCutoff_of_add_le hr hsr.le]

end CobordismLow.DimensionTwo
