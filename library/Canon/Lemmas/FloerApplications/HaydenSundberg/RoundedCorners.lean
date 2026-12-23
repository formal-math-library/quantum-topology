/-
Polygonal paths with the corners rounded off smoothly.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rounded corners

A polygonal path on the integers is rounded off by turning from one edge to the next smoothly
within `ρ` of each vertex.  It is then smooth, straight away from the vertices, near the polygon
and moves everywhere in a convex combination of the directions of neighbouring edges.

## Main definitions and results

* `FarFloer.HaydenSundberg.softRamp`, `FarFloer.HaydenSundberg.cornerRun`;
* `FarFloer.HaydenSundberg.contDiff_cornerRun`, `FarFloer.HaydenSundberg.cornerRun_eq_line`,
  `FarFloer.HaydenSundberg.norm_cornerRun_sub_le`,
  `FarFloer.HaydenSundberg.exists_mem_segment_near`,
  `FarFloer.HaydenSundberg.cornerRun_advances_between`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ}

/-- The share of the new edge at the time `x` of a turn from `-ρ` to `ρ`. -/
def turnShare (ρ x : ℝ) : ℝ :=
  Real.smoothTransition ((x + ρ) / (2 * ρ))

/-- The ramp that is zero up to `-ρ` and the identity from `ρ` on. -/
def softRamp (ρ s : ℝ) : ℝ :=
  ∫ x in -ρ..s, turnShare ρ x

/-- The share is smooth. -/
theorem contDiff_turnShare : ContDiff ℝ ∞ (turnShare ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The share is between zero and one. -/
theorem turnShare_mem (x : ℝ) : turnShare ρ x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Before the turn the share is zero. -/
theorem turnShare_of_le (hρ : 0 < ρ) {x : ℝ} (h : x ≤ -ρ) : turnShare ρ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- After the turn the share is one. -/
theorem turnShare_of_ge (hρ : 0 < ρ) {x : ℝ} (h : ρ ≤ x) : turnShare ρ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The turn is symmetric. -/
theorem turnShare_add_neg (hρ : 0 < ρ) (x : ℝ) : turnShare ρ x + turnShare ρ (-x) = 1 := by
  rw [turnShare, turnShare,
    show (-x + ρ) / (2 * ρ) = 1 - (x + ρ) / (2 * ρ) by field_simp; ring]
  generalize (x + ρ) / (2 * ρ) = s
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - s)), ← add_div, div_self (Real.smoothTransition.pos_denom s).ne']

/-- The ramp rises by the share. -/
theorem hasDerivAt_softRamp (s : ℝ) : HasDerivAt (softRamp ρ) (turnShare ρ s) s :=
  contDiff_turnShare.continuous.integral_hasStrictDerivAt (-ρ) s |>.hasDerivAt

/-- The ramp is smooth. -/
theorem contDiff_softRamp : ContDiff ℝ ∞ (softRamp ρ) := by
  rw [contDiff_infty_iff_deriv, show deriv (softRamp ρ) = turnShare ρ from
    funext fun s => (hasDerivAt_softRamp s).deriv]
  exact ⟨fun s => (hasDerivAt_softRamp s).differentiableAt, contDiff_turnShare⟩

/-- The ramp ascends. -/
theorem monotone_softRamp : Monotone (softRamp ρ) :=
  monotone_of_deriv_nonneg (contDiff_softRamp.differentiable (by simp)) fun s =>
    (hasDerivAt_softRamp s).deriv ▸ (turnShare_mem s).1

/-- Before the turn the ramp is zero. -/
theorem softRamp_of_le (hρ : 0 < ρ) {s : ℝ} (h : s ≤ -ρ) : softRamp ρ s = 0 := by
  rw [softRamp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
    fun x hx => turnShare_of_le hρ ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_ge h] at hx
  exact hx.2

/-- The ramp and its mirror image differ by the identity. -/
theorem softRamp_sub_neg (hρ : 0 < ρ) (s : ℝ) : softRamp ρ s - softRamp ρ (-s) = s := by
  have hd : ∀ t, HasDerivAt (fun t => softRamp ρ t - softRamp ρ (-t) - t) 0 t := fun t => by
    have h := ((hasDerivAt_softRamp (ρ := ρ) t).sub
      ((hasDerivAt_softRamp (ρ := ρ) (-t)).comp t (hasDerivAt_neg t))).sub (hasDerivAt_id t)
    rwa [show turnShare ρ t - turnShare ρ (-t) * -1 - 1 = 0 by
      linarith [turnShare_add_neg hρ t]] at h
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  simp at this
  linarith

/-- After the turn the ramp is the identity. -/
theorem softRamp_of_ge (hρ : 0 < ρ) {s : ℝ} (h : ρ ≤ s) : softRamp ρ s = s := by
  linarith [softRamp_sub_neg hρ s, softRamp_of_le hρ (show -s ≤ -ρ by linarith)]

/-- During a turn the ramp is small. -/
theorem softRamp_mem (hρ : 0 < ρ) {s : ℝ} (h : s ≤ ρ) : softRamp ρ s ∈ Icc (0 : ℝ) ρ := by
  refine ⟨?_, (monotone_softRamp h).trans_eq (softRamp_of_ge hρ le_rfl)⟩
  rcases le_total s (-ρ) with h' | h'
  · exact (softRamp_of_le hρ h').ge
  · exact (softRamp_of_le hρ le_rfl).ge.trans (monotone_softRamp h')

/-- The path at the vertex `k`: along the edge before it up to a turn, then along the next. -/
def cornerPiece (ρ : ℝ) (v : ℤ → E) (k : ℤ) (τ : ℝ) : E :=
  v k + softRamp ρ (τ - k) • (v (k + 1) - v k) - softRamp ρ (k - τ) • (v k - v (k - 1))

/-- The polygonal path with the vertices `v` at the integers, rounded within `ρ` of them. -/
def cornerRun (ρ : ℝ) (v : ℤ → E) (τ : ℝ) : E :=
  cornerPiece ρ v (round τ) τ

variable {v : ℤ → E}

/-- The piece at a vertex is straight after the turn. -/
theorem cornerPiece_of_ge (hρ : 0 < ρ) {k : ℤ} {τ : ℝ} (h : k + ρ ≤ τ) :
    cornerPiece ρ v k τ = v k + (τ - k) • (v (k + 1) - v k) := by
  rw [cornerPiece, softRamp_of_ge hρ (by linarith), softRamp_of_le hρ (s := k - τ) (by linarith),
    zero_smul, sub_zero]

/-- The piece at a vertex is straight before the turn. -/
theorem cornerPiece_of_le (hρ : 0 < ρ) {k : ℤ} {τ : ℝ} (h : τ ≤ k - ρ) :
    cornerPiece ρ v k τ = v (k - 1) + (τ - (k - 1)) • (v k - v (k - 1)) := by
  rw [cornerPiece, softRamp_of_le hρ (s := τ - k) (by linarith), softRamp_of_ge hρ (by linarith),
    zero_smul, add_zero]
  module

/-- **The path near a vertex.** -/
theorem cornerRun_eq_piece (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {k : ℤ} {τ : ℝ}
    (h : |τ - k| < 1 - ρ) : cornerRun ρ v τ = cornerPiece ρ v k τ := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hr := abs_le.1 (abs_sub_round τ)
  have hlo : (k : ℝ) - 2 < (round τ : ℤ) := by linarith
  have hhi : ((round τ : ℤ) : ℝ) < k + 2 := by linarith
  obtain hk | hk | hk : round τ = k ∨ round τ = k + 1 ∨ round τ = k - 1 := by
    have a : k - 2 < round τ := by exact_mod_cast hlo
    have b : round τ < k + 2 := by exact_mod_cast hhi
    omega
  · rw [cornerRun, hk]
  · rw [hk] at hr
    push_cast at hr
    rw [cornerRun, hk, cornerPiece_of_le hρ (by push_cast; linarith),
      cornerPiece_of_ge hρ (by linarith)]
    simp
  · rw [hk] at hr
    push_cast at hr
    rw [cornerRun, hk, cornerPiece_of_ge hρ (by push_cast; linarith),
      cornerPiece_of_le hρ (by linarith)]
    simp

/-- **Between two turns the path is straight.** -/
theorem cornerRun_eq_line (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {k : ℤ} {τ : ℝ}
    (h : τ ∈ Icc (k + ρ) (k + 1 - ρ)) :
    cornerRun ρ v τ = v k + (τ - k) • (v (k + 1) - v k) := by
  rcases h.2.lt_or_eq with h' | h'
  · rw [cornerRun_eq_piece hρ hρ4 (k := k) (by rw [abs_lt]; constructor <;> linarith [h.1]),
      cornerPiece_of_ge hρ h.1]
  · rw [cornerRun_eq_piece hρ hρ4 (k := k + 1) (by
        rw [abs_lt]; push_cast; constructor <;> linarith),
      cornerPiece_of_le hρ (by push_cast; linarith)]
    simp

/-- The path is smooth. -/
theorem contDiff_cornerRun (hρ : 0 < ρ) (hρ4 : ρ < 1/2) : ContDiff ℝ ∞ (cornerRun ρ v) := by
  refine contDiff_iff_contDiffAt.2 fun τ => ?_
  have hpiece : ContDiff ℝ ∞ (cornerPiece ρ v (round τ)) :=
    (contDiff_const.add ((contDiff_softRamp.comp (contDiff_id.sub contDiff_const)).smul
      contDiff_const)).sub ((contDiff_softRamp.comp (contDiff_const.sub contDiff_id)).smul
        contDiff_const)
  refine hpiece.contDiffAt.congr_of_eventuallyEq ?_
  have hlt : |τ - round τ| < 1 - ρ := (abs_sub_round τ).trans_lt (by linarith)
  filter_upwards [((continuous_id.sub continuous_const).abs.tendsto τ).eventually_lt_const hlt]
    with x hx using cornerRun_eq_piece hρ hρ4 hx

/-- A periodic list of vertices gives a periodic path. -/
theorem periodic_cornerRun {N : ℕ} (hv : ∀ k, v (k + N) = v k) :
    Function.Periodic (cornerRun ρ v) N := fun τ => by
  have h₁ : round (τ + (N : ℝ)) = round τ + N := by exact_mod_cast round_add_intCast τ (N : ℤ)
  rw [cornerRun, cornerRun, h₁, cornerPiece, cornerPiece, hv, add_right_comm (round τ), hv,
    add_sub_right_comm (round τ), hv]
  push_cast
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- **The rounded path is near the polygon.** -/
theorem norm_cornerRun_sub_le (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {M : ℝ}
    (hM : ∀ j, ‖v (j + 1) - v j‖ ≤ M) {k : ℤ} {τ : ℝ} (h : τ ∈ Icc (k : ℝ) (k + 1)) :
    ‖cornerRun ρ v τ - (v k + (τ - k) • (v (k + 1) - v k))‖ ≤ 2 * ρ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k)
  have bound : ∀ (a b : ℝ) (j j' : ℤ), |a| ≤ ρ → |b| ≤ ρ →
      ‖a • (v (j + 1) - v j) - b • (v (j' + 1) - v j')‖ ≤ 2 * ρ * M := fun a b j j' ha hb => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul ha (hM j) (norm_nonneg _) hρ.le,
      mul_le_mul hb (hM j') (norm_nonneg _) hρ.le]
  rcases le_or_gt τ (k + ρ) with h₁ | h₁
  · rw [cornerRun_eq_piece hρ hρ4 (k := k) (by
      rw [abs_of_nonneg (by linarith [h.1])]; linarith), cornerPiece]
    obtain ⟨a₀, a₁⟩ := softRamp_mem hρ (show τ - k ≤ ρ by linarith)
    obtain ⟨b₀, b₁⟩ := softRamp_mem hρ (show (k : ℝ) - τ ≤ ρ by linarith [h.1])
    have hb := bound (softRamp ρ (τ - k) - (τ - k)) (softRamp ρ (k - τ)) k (k - 1)
      (abs_le.2 ⟨by linarith, by linarith [h.1]⟩) (abs_le.2 ⟨by linarith, b₁⟩)
    rw [sub_add_cancel] at hb
    refine le_of_eq_of_le (congrArg _ ?_) hb
    module
  rcases le_or_gt τ (k + 1 - ρ) with h₂ | h₂
  · rw [cornerRun_eq_line hρ hρ4 ⟨h₁.le, h₂⟩, sub_self, norm_zero]
    positivity
  · rw [cornerRun_eq_piece hρ hρ4 (k := k + 1) (by
      push_cast; rw [abs_of_nonpos (by linarith [h.2])]; linarith), cornerPiece]
    push_cast
    obtain ⟨a₀, a₁⟩ := softRamp_mem hρ (show τ - (k + 1) ≤ ρ by linarith [h.2])
    obtain ⟨b₀, b₁⟩ := softRamp_mem hρ (show (k + 1 : ℝ) - τ ≤ ρ by linarith)
    have hb := bound (softRamp ρ (τ - (k + 1))) (softRamp ρ (k + 1 - τ) - (k + 1 - τ)) (k + 1) k
      (abs_le.2 ⟨by linarith, a₁⟩) (abs_le.2 ⟨by linarith, by linarith [h.2]⟩)
    refine le_of_eq_of_le (congrArg _ ?_) hb
    simp only [add_sub_cancel_right]
    module

/-- The velocity near a vertex. -/
theorem hasDerivAt_cornerRun (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {k : ℤ} {τ : ℝ}
    (h : |τ - k| < 1 - ρ) :
    HasDerivAt (cornerRun ρ v) (turnShare ρ (τ - k) • (v (k + 1) - v k) +
      turnShare ρ (k - τ) • (v k - v (k - 1))) τ := by
  have h₁ : HasDerivAt (fun x => softRamp ρ (x - k)) (turnShare ρ (τ - k)) τ :=
    (hasDerivAt_softRamp (τ - k)).comp_sub_const τ k
  have h₂ : HasDerivAt (fun x => softRamp ρ (k - x)) (-turnShare ρ (k - τ)) τ :=
    (hasDerivAt_softRamp ((k : ℝ) - τ)).comp_const_sub (k : ℝ) τ
  have hd : HasDerivAt (cornerPiece ρ v k) (turnShare ρ (τ - k) • (v (k + 1) - v k) -
      (-turnShare ρ (k - τ)) • (v k - v (k - 1))) τ :=
    ((h₁.smul_const _).const_add (v k)).sub (h₂.smul_const _)
  rw [neg_smul, sub_neg_eq_add] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [((continuous_id.sub continuous_const).abs.tendsto τ).eventually_lt_const h]
    with x hx using cornerRun_eq_piece hρ hρ4 hx

/-- **Where two edges advance along `f` the path does**, less the turns at their outer ends. -/
theorem cornerRun_advances (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {f : E →L[ℝ] ℝ} {k : ℤ}
    (h₁ : 0 < f (v (k + 1) - v k)) (h₂ : 0 < f (v (k + 2) - v (k + 1))) {τ : ℝ}
    (h : τ ∈ Icc (k + ρ) (k + 2 - ρ)) : 0 < f (deriv (cornerRun ρ v) τ) := by
  have hc := (convex_halfSpace_gt f.toLinearMap.isLinear (0 : ℝ))
  rcases lt_trichotomy τ (k + ρ) with h' | h' | h'
  · linarith [h.1]
  · subst h'
    rw [(hasDerivAt_cornerRun hρ hρ4 (k := k) (by
      rw [add_sub_cancel_left, abs_of_pos hρ]; linarith)).deriv, add_sub_cancel_left,
      turnShare_of_ge hρ le_rfl, turnShare_of_le hρ (by linarith), one_smul, zero_smul, add_zero]
    exact h₁
  rcases h.2.eq_or_lt with h'' | h''
  · rw [(hasDerivAt_cornerRun hρ hρ4 (k := k + 2) (by
      push_cast; rw [h'', sub_sub_cancel_left, abs_neg, abs_of_pos hρ]; linarith)).deriv,
      turnShare_of_le hρ (by push_cast; linarith), turnShare_of_ge hρ (by push_cast; linarith),
      one_smul, zero_smul, zero_add, show k + 2 - 1 = k + 1 by ring]
    exact h₂
  · rw [(hasDerivAt_cornerRun hρ hρ4 (k := k + 1) (by
      push_cast; rw [abs_lt]; constructor <;> linarith)).deriv, add_sub_cancel_right,
      show k + 1 + 1 = k + 2 by ring]
    have hs : turnShare ρ (τ - ((k + 1 : ℤ) : ℝ)) + turnShare ρ (((k + 1 : ℤ) : ℝ) - τ) = 1 := by
      rw [← neg_sub τ ((k + 1 : ℤ) : ℝ)]
      exact turnShare_add_neg hρ _
    exact hc h₂ h₁ (turnShare_mem _).1 (turnShare_mem _).1 hs

/-- A little beyond an edge the path is near the edge. -/
theorem exists_mem_segment_near (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {M : ℝ}
    (hM : ∀ j, ‖v (j + 1) - v j‖ ≤ M) {k : ℤ} {τ : ℝ} (h : τ ∈ Icc (k - ρ) (k + 1 + ρ)) :
    ∃ x ∈ segment ℝ (v k) (v (k + 1)), ‖cornerRun ρ v τ - x‖ ≤ 3 * ρ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k)
  have near : ∀ (j : ℤ) (w : E), w ∈ segment ℝ (v k) (v (k + 1)) → τ ∈ Icc (j : ℝ) (j + 1) →
      ‖v j + (τ - j) • (v (j + 1) - v j) - w‖ ≤ ρ * M →
      ∃ x ∈ segment ℝ (v k) (v (k + 1)), ‖cornerRun ρ v τ - x‖ ≤ 3 * ρ * M := fun j w hw hj hd => by
    refine ⟨w, hw, ?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (cornerRun ρ v τ)
      (v j + (τ - j) • (v (j + 1) - v j)) w, norm_cornerRun_sub_le hρ hρ4 hM hj]
  have scale : ∀ (j : ℤ) (a : ℝ), |a| ≤ ρ → ‖a • (v (j + 1) - v j)‖ ≤ ρ * M := fun j a ha => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha (hM j) (norm_nonneg _) hρ.le
  rcases le_or_gt (k : ℝ) τ with h₁ | h₁
  · rcases le_or_gt τ (k + 1) with h₂ | h₂
    · refine near k _ ?_ ⟨h₁, h₂⟩ (by rw [sub_self, norm_zero]; positivity)
      rw [segment_eq_image']
      exact ⟨τ - k, ⟨by linarith, by linarith⟩, rfl⟩
    · refine near (k + 1) _ (right_mem_segment ℝ _ _) ⟨by push_cast; linarith,
        by push_cast; linarith [h.2]⟩ ?_
      rw [add_sub_cancel_left]
      refine scale (k + 1) _ (abs_le.2 ?_)
      push_cast
      constructor <;> linarith [h.2]
  · refine near (k - 1) _ (left_mem_segment ℝ _ _) ⟨by push_cast; linarith [h.1],
      by push_cast; linarith⟩ ?_
    have := scale (k - 1) (τ - k) (abs_le.2 ⟨by linarith [h.1], by linarith⟩)
    rw [sub_add_cancel] at this ⊢
    refine le_of_eq_of_le (congrArg _ ?_) this
    push_cast
    module

/-- **Between two breaks in turns the path advances along `f`**, if it does so on both edges and at
the two breaks. -/
theorem cornerRun_advances_between (hρ : 0 < ρ) (hρ4 : ρ < 1/2) {f : E →L[ℝ] ℝ} {k : ℤ}
    (h₁ : 0 < f (v (k + 1) - v k)) (h₂ : 0 < f (v (k + 2) - v (k + 1))) {a b : ℝ}
    (ha : |a| ≤ ρ) (hb : |b| ≤ ρ)
    (h₀ : 0 < turnShare ρ a * f (v (k + 1) - v k) + (1 - turnShare ρ a) * f (v k - v (k - 1)))
    (h₃ : 0 < turnShare ρ b * f (v (k + 3) - v (k + 2)) +
      (1 - turnShare ρ b) * f (v (k + 2) - v (k + 1))) {τ : ℝ}
    (h : τ ∈ Icc (k + a) (k + 2 + b)) : 0 < f (deriv (cornerRun ρ v) τ) := by
  obtain ⟨a₀, a₁⟩ := abs_le.1 ha
  obtain ⟨b₀, b₁⟩ := abs_le.1 hb
  have hmono : ∀ {x y : ℝ}, x ≤ y → turnShare ρ x ≤ turnShare ρ y := fun hxy =>
    Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have mix : ∀ {p q s l : ℝ}, 0 < p → 0 < l * p + (1 - l) * q → l ≤ s → s ≤ 1 →
      0 < s * p + (1 - s) * q := fun {p q s l} hp hl hls hs => by
    rcases le_total p q with hpq | hpq
    · nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hpq)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hls) (sub_nonneg.2 hpq)]
  have hsym : ∀ x, turnShare ρ (-x) = 1 - turnShare ρ x := fun x => by
    linarith [turnShare_add_neg hρ x]
  rcases lt_or_ge τ (k + ρ) with hlo | hlo
  · rw [(hasDerivAt_cornerRun hρ hρ4 (k := k) (τ := τ) (by
      rw [abs_lt]; constructor <;> linarith [h.1])).deriv, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, show (k : ℝ) - τ = -(τ - k) by ring, hsym]
    exact mix h₁ h₀ (hmono (by linarith [h.1])) (turnShare_mem _).2
  rcases le_or_gt τ (k + 2 - ρ) with hhi | hhi
  · exact cornerRun_advances hρ hρ4 h₁ h₂ ⟨hlo, hhi⟩
  · rw [(hasDerivAt_cornerRun hρ hρ4 (k := k + 2) (τ := τ) (by
      push_cast; rw [abs_lt]; constructor <;> linarith [h.2])).deriv, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, show ((k + 2 : ℤ) : ℝ) - τ = -(τ - ((k + 2 : ℤ) : ℝ)) by ring, hsym,
      show k + 2 + 1 = k + 3 by ring, show k + 2 - 1 = k + 1 by ring, add_comm]
    have := mix (s := 1 - turnShare ρ (τ - ((k + 2 : ℤ) : ℝ))) (l := 1 - turnShare ρ b) h₂
      (by rw [sub_sub_cancel, add_comm]; exact h₃)
      (sub_le_sub_left (hmono (by push_cast; linarith [h.2])) _)
      (by linarith [(turnShare_mem (ρ := ρ) (τ - ((k + 2 : ℤ) : ℝ))).1])
    rwa [sub_sub_cancel] at this

end FarFloer.HaydenSundberg

end
