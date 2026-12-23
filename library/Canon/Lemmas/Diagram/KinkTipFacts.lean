/-
The model kink near its tip: the facts behind the rounding of the tip.
-/
import Canon.Lemmas.Diagram.KinkModel

/-!
# The model kink near its tip

For the data of a kink (`Diagram.IsKinkData`) and a zone of the turn (`Diagram.IsKinkZone`), this
file collects the facts about the second coordinates `kinkSnd` and `fingerSnd` of the model kink
and of the model finger on the part `X ≤ -3` of the window, near the tip, and on the part
`-3 < X < 0`: near the tip the second coordinate is strictly monotone and the curves lie in the
box `x < 0`, `|y| ≤ 3`; on the rest of the left half-plane they lie outside this box.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-- On the left of the origin and on the right of `-3` the gap function of the model is more
than `3` in absolute value. -/
theorem lt_abs_bigonGap {x : ℝ} (hx : -3 < x) (hx' : x < 0) : 3 < |bigonGap x| := by
  by_cases h2 : x ≤ -2
  · rw [bigonGap_of_le h2, abs_of_nonpos (by linarith)]
    linarith
  · have h3 := bigonGap_le_of_abs_le (abs_le.2 ⟨by linarith [not_le.1 h2], by linarith⟩)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Off the zone the turn has absolute value `1`. -/
theorem IsKinkZone.abs_kinkTurn_eq_one (hz : IsKinkZone X α β σ d) {s : ℝ}
    (hX : -39 / 10 ≤ X s) : |kinkTurn σ d s| = 1 := by
  rcases lt_or_ge s (σ - d) with h1 | h1
  · rw [kinkTurn_of_le hz.pos h1.le]
    norm_num
  · have h2 : σ + d < s := by
      by_contra hc
      linarith [hz.lt s ⟨h1, not_lt.1 hc⟩]
    rw [kinkTurn_of_ge hz.pos h2.le]
    norm_num

/-! ### Near the tip -/

/-- Near the tip the second coordinate of the model kink moves in the direction `τ`. -/
theorem IsKinkZone.deriv_kinkSnd_pos (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hs : s ∈ Ioo α β) (hX : X s ≤ -3) :
    0 < τ * deriv (kinkSnd X Yc σ d τ) s := by
  have hτ : τ * τ = 1 := by
    rcases h.sign with h1 | h1 <;> rw [h1] <;> norm_num
  rw [h.deriv_kinkSnd hs (by linarith), ← mul_assoc, hτ, one_mul]
  have h4 := h.le_fst hs
  have h1 : 0 ≤ deriv (kinkTurn σ d) s * (X s + 6) :=
    mul_nonneg (deriv_kinkTurn_nonneg σ hz.pos s) (by linarith)
  rcases lt_trichotomy s σ with h2 | h2 | h2
  · have h3 := mul_pos_of_neg_of_neg (kinkTurn_neg hz.pos h2) (h.deriv_neg s ⟨hs.1, h2⟩)
    linarith
  · rw [h2, kinkTurn_self, zero_mul, add_zero, h.tip]
    have h3 := deriv_kinkTurn_self_pos σ hz.pos
    linarith
  · have h3 := mul_pos (kinkTurn_pos hz.pos h2) (h.deriv_pos s ⟨h2, hs.2⟩)
    linarith

/-- Near the tip the second coordinate of the model finger moves in the direction `-τ`. -/
theorem IsKinkZone.deriv_fingerSnd_neg (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hs : s ∈ Ioo α β) (hX : X s ≤ -3) :
    τ * deriv (fingerSnd X Yc σ d τ) s < 0 := by
  have h1 := hz.deriv_kinkSnd_pos h hs hX
  rw [h.deriv_kinkSnd hs (by linarith)] at h1
  rw [h.deriv_fingerSnd hs (by linarith), mul_neg]
  linarith

/-- Near the tip the second coordinate of the model kink takes every value at most
once. -/
theorem IsKinkZone.injOn_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    InjOn (kinkSnd X Yc σ d τ) {s | s ∈ Ioo α β ∧ X s ≤ -3} := by
  have hcd := contDiffOn_kinkSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ
  have hmono : StrictMonoOn (fun s => τ * kinkSnd X Yc σ d τ s)
      {s | s ∈ Ioo α β ∧ X s ≤ -3} := by
    refine strictMonoOn_of_deriv_pos (h.ordConnected_setOf_le (-3)).convex ?_ ?_
    · exact continuousOn_const.mul (hcd.continuousOn.mono fun s hs => hs.1)
    · intro s hs
      have hs' := interior_subset hs
      have hdiff : DifferentiableAt ℝ (kinkSnd X Yc σ d τ) s :=
        (hcd.differentiableOn (by simp) s hs'.1).differentiableAt (isOpen_Ioo.mem_nhds hs'.1)
      rw [deriv_const_mul _ hdiff]
      exact hz.deriv_kinkSnd_pos h hs'.1 hs'.2
  intro s hs s' hs' hss'
  exact hmono.injOn hs hs' (by simp only [hss'])

/-- Near the tip the second coordinate of the model finger takes every value at most
once. -/
theorem IsKinkZone.injOn_fingerSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    InjOn (fingerSnd X Yc σ d τ) {s | s ∈ Ioo α β ∧ X s ≤ -3} := by
  intro s hs s' hs' hss'
  refine hz.injOn_kinkSnd h hs hs' ?_
  rw [fingerSnd_of_le_neg_two (h.le_fst hs.1) (by linarith [hs.2]),
    fingerSnd_of_le_neg_two (h.le_fst hs'.1) (by linarith [hs'.2])] at hss'
  rw [kinkSnd_of_le_neg_two (by linarith [hs.2]), kinkSnd_of_le_neg_two (by linarith [hs'.2])]
  exact neg_injective hss'

/-- Near the tip the second coordinate of the model kink is at most `3` in absolute
value. -/
theorem IsKinkData.abs_kinkSnd_le_three (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Ioo α β) (hX : X s ≤ -3) : |kinkSnd X Yc σ d τ s| ≤ 3 := by
  have hτ : |τ| = 1 := by
    rcases h.sign with h1 | h1 <;> rw [h1] <;> norm_num
  have h4 := h.le_fst hs
  rw [kinkSnd_of_le_neg_two (by linarith), abs_mul, abs_mul, hτ, one_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ X s + 6)]
  nlinarith [abs_kinkTurn_le σ d s, abs_nonneg (kinkTurn σ d s)]

/-- Near the tip the second coordinate of the model finger is at most `3` in absolute
value. -/
theorem IsKinkData.abs_fingerSnd_le_three (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Ioo α β) (hX : X s ≤ -3) : |fingerSnd X Yc σ d τ s| ≤ 3 := by
  rw [fingerSnd_of_le_neg_two (h.le_fst hs) (by linarith),
    ← kinkSnd_of_le_neg_two (Yc := Yc) (by linarith), abs_neg]
  exact h.abs_kinkSnd_le_three hs hX

/-- Near the tip the first coordinate of the model kink with the rounded tip is
negative. -/
theorem IsKinkData.kinkFst_neg (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Ioo α β) (hX : X s ≤ -3) : kinkFst X Yc σ d τ s < 0 := by
  have h1 := h.abs_kinkSnd_le_three (d := d) hs hX
  have h2 := roundedAbs_sq_le (kinkSnd X Yc σ d τ s)
  have h3 : kinkSnd X Yc σ d τ s * kinkSnd X Yc σ d τ s ≤ 9 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (kinkSnd X Yc σ d τ s)]
  rw [kinkFst_of_le (by linarith)]
  nlinarith [roundedAbs_pos (kinkSnd X Yc σ d τ s)]

/-! ### On the left of the origin, away from the tip -/

/-- On the left of the origin and away from the tip the second coordinate of the model kink
is more than `3` in absolute value. -/
theorem IsKinkZone.lt_abs_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hX : -3 < X s) (hX' : X s < 0) :
    3 < |kinkSnd X Yc σ d τ s| := by
  have hτ : |τ| = 1 := by
    rcases h.sign with h1 | h1 <;> rw [h1] <;> norm_num
  rw [kinkSnd_of_le (by linarith), abs_mul, abs_mul, abs_neg, hτ,
    hz.abs_kinkTurn_eq_one (by linarith), one_mul, one_mul]
  exact lt_abs_bigonGap hX hX'

/-- On the left of the origin and away from the tip the second coordinate of the model
finger is more than `3` in absolute value. -/
theorem IsKinkZone.lt_abs_fingerSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hX : -3 < X s) (hX' : X s < 0) :
    3 < |fingerSnd X Yc σ d τ s| := by
  have hτ : |τ| = 1 := by
    rcases h.sign with h1 | h1 <;> rw [h1] <;> norm_num
  rw [fingerSnd_of_le (by linarith), abs_mul, abs_mul, abs_neg, hτ,
    hz.abs_kinkTurn_eq_one (by linarith), one_mul, one_mul, abs_of_pos (roundedAbs_pos _)]
  exact (lt_abs_bigonGap hX hX').trans_le (abs_le_roundedAbs _)

end Diagram
