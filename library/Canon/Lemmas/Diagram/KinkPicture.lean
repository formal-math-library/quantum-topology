/-
The model kink and the model finger are the pictures of the model.
-/
import Canon.Lemmas.Diagram.KinkModel

/-!
# The pictures of the model kink

For the data of a kink (`Diagram.IsKinkData`) and a zone of the turn (`Diagram.IsKinkZone`), the
curve `(kinkFst, kinkSnd)` is, in the window of the model, the kink of the model, and the curve
`(kinkFst, fingerSnd)` is its finger.

## Main results

* `Diagram.IsKinkZone.exists_kink_eq_iff`: in the window `bigonKinkWindow` the points of the
  curve `(kinkFst, kinkSnd)` are the points of the kink of the model.
* `Diagram.IsKinkZone.exists_finger_eq_iff`: in the window `bigonKinkWindow` the points of the
  curve `(kinkFst, fingerSnd)` are the points of the finger of the model.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

/-! ### The rounded absolute value -/

/-- The rounded absolute value of a number of absolute value at most `c`, where `2 ≤ c`, is at
most `c`. -/
theorem roundedAbs_le_of_abs_le {u c : ℝ} (hc : 2 ≤ c) (hu : |u| ≤ c) : roundedAbs u ≤ c := by
  by_cases h : 2 ≤ u * u
  · rw [roundedAbs_eq_abs h]
    exact hu
  · have h1 := roundedAbs_sq_le u
    nlinarith [roundedAbs_pos u]

/-- The rounded absolute value is the absolute value where it is at least `2`. -/
theorem roundedAbs_eq_abs_of_le {u : ℝ} (h : 2 ≤ roundedAbs u) : roundedAbs u = |u| := by
  refine roundedAbs_eq_abs ?_
  have h1 := roundedAbs_sq_le u
  nlinarith

/-- The rounded absolute value is the absolute value of the numbers of absolute value at least
`2`. -/
theorem roundedAbs_eq_abs_of_le_abs {u : ℝ} (h : 2 ≤ |u|) : roundedAbs u = |u| :=
  roundedAbs_eq_abs_of_le (h.trans (abs_le_roundedAbs u))

/-- A point of the plane is determined by its two coordinates. -/
theorem plane_eq_iff_apply {p q : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    !₂[p, q] = z ↔ p = z 0 ∧ q = z 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-- The sign of a kink has absolute value `1`. -/
theorem IsKinkData.abs_sign (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) : |τ| = 1 := by
  rcases h.sign with h1 | h1 <;> rw [h1] <;> norm_num

/-- Where the first coordinate of the kink exceeds `-2` the turn is `-1` or `1`. -/
theorem IsKinkZone.kinkTurn_eq_or (hz : IsKinkZone X α β σ d) {s : ℝ} (hX : -2 < X s) :
    kinkTurn σ d s = -1 ∨ kinkTurn σ d s = 1 := by
  rcases lt_or_ge s (σ - d) with h1 | h1
  · exact Or.inl (kinkTurn_of_le hz.pos h1.le)
  · rcases lt_or_ge (σ + d) s with h2 | h2
    · exact Or.inr (kinkTurn_of_ge hz.pos h2.le)
    · linarith [hz.lt s ⟨h1, h2⟩]

/-- Where the first coordinate of the kink is at most `-2` the second coordinate of the model
kink has absolute value at most `4`. -/
theorem IsKinkData.abs_kinkSnd_le (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ}
    (hs : s ∈ Ioo α β) (hX : X s ≤ -2) : |kinkSnd X Yc σ d τ s| ≤ 4 := by
  have h4 := h.le_fst hs
  rw [kinkSnd_of_le_neg_two hX, abs_mul, abs_mul, h.abs_sign, one_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ X s + 6)]
  nlinarith [abs_kinkTurn_le σ d s, abs_nonneg (kinkTurn σ d s)]

/-! ### The curves lie on the pictures of the model -/

/-- The curve `(kinkFst, kinkSnd)` lies on the kink of the model, where its first coordinate
is below `23`. -/
theorem IsKinkZone.kink_of_mem (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hs : s ∈ Ioo α β)
    (h23 : kinkFst X Yc σ d τ s < 23) :
    (kinkFst X Yc σ d τ s < 0 ∧
        |bigonGap (kinkFst X Yc σ d τ s)| = roundedAbs (kinkSnd X Yc σ d τ s)) ∨
      (0 ≤ kinkFst X Yc σ d τ s ∧
        |kinkSnd X Yc σ d τ s| = |bigonGap (kinkFst X Yc σ d τ s)|) := by
  by_cases hX : X s ≤ -2
  · left
    have hfst : kinkFst X Yc σ d τ s = -6 + roundedAbs (kinkSnd X Yc σ d τ s) :=
      kinkFst_of_le hX
    have hr := roundedAbs_le_of_abs_le (by norm_num) (h.abs_kinkSnd_le (d := d) hs hX)
    have hle : kinkFst X Yc σ d τ s ≤ -2 := by
      rw [hfst]
      linarith
    refine ⟨by linarith, ?_⟩
    rw [bigonGap_of_le hle, hfst,
      show -(-6 + roundedAbs (kinkSnd X Yc σ d τ s)) - 6 = -roundedAbs (kinkSnd X Yc σ d τ s)
        by ring, abs_neg, abs_of_pos (roundedAbs_pos _)]
  · have hX' : -2 < X s := not_le.1 hX
    have hfst : kinkFst X Yc σ d τ s = X s := kinkFst_of_gt hX'
    rw [hfst] at h23 ⊢
    have hsnd : |kinkSnd X Yc σ d τ s| = |bigonGap (X s)| := by
      rw [kinkSnd_of_le (by linarith), abs_mul, abs_mul, abs_neg, h.abs_sign, one_mul]
      rcases hz.kinkTurn_eq_or hX' with h1 | h1 <;> rw [h1] <;> simp
    by_cases h0 : 0 ≤ X s
    · exact Or.inr ⟨h0, hsnd⟩
    · left
      have hg : bigonGap (X s) ≤ -4 :=
        bigonGap_le_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
      refine ⟨not_le.1 h0, ?_⟩
      rw [roundedAbs_eq_abs_of_le_abs (by rw [hsnd, abs_of_nonpos (by linarith)]; linarith),
        hsnd]

/-- The curve `(kinkFst, fingerSnd)` lies on the finger of the model, where its first
coordinate is below `23`. -/
theorem IsKinkZone.finger_of_mem (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s : ℝ} (hs : s ∈ Ioo α β)
    (h23 : kinkFst X Yc σ d τ s < 23) :
    (kinkFst X Yc σ d τ s < 0 ∧
        |bigonGap (kinkFst X Yc σ d τ s)| = roundedAbs (fingerSnd X Yc σ d τ s)) ∨
      (0 ≤ kinkFst X Yc σ d τ s ∧
        |fingerSnd X Yc σ d τ s| = roundedAbs (bigonGap (kinkFst X Yc σ d τ s))) := by
  by_cases hX : X s ≤ -2
  · have h1 := hz.kink_of_mem h hs h23
    rw [fingerSnd_of_le_neg_two (h.le_fst hs) hX, ← kinkSnd_of_le_neg_two (Yc := Yc) hX,
      roundedAbs_neg, abs_neg]
    have hfst : kinkFst X Yc σ d τ s = -6 + roundedAbs (kinkSnd X Yc σ d τ s) :=
      kinkFst_of_le hX
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exfalso
      have hr := roundedAbs_le_of_abs_le (by norm_num) (h.abs_kinkSnd_le (d := d) hs hX)
      linarith [h1.1]
  · have hX' : -2 < X s := not_le.1 hX
    have hfst : kinkFst X Yc σ d τ s = X s := kinkFst_of_gt hX'
    rw [hfst] at h23 ⊢
    have hsnd : |fingerSnd X Yc σ d τ s| = roundedAbs (bigonGap (X s)) := by
      rw [fingerSnd_of_le (by linarith), abs_mul, abs_mul, abs_neg, h.abs_sign, one_mul,
        abs_of_pos (roundedAbs_pos _)]
      rcases hz.kinkTurn_eq_or hX' with h1 | h1 <;> rw [h1] <;> simp
    by_cases h0 : 0 ≤ X s
    · exact Or.inr ⟨h0, hsnd⟩
    · left
      have hg : bigonGap (X s) ≤ -4 :=
        bigonGap_le_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
      have hg' : roundedAbs (bigonGap (X s)) = |bigonGap (X s)| :=
        roundedAbs_eq_abs_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)
      refine ⟨not_le.1 h0, ?_⟩
      rw [roundedAbs_eq_abs_of_le_abs
        (by rw [hsnd, hg', abs_of_nonpos (by linarith)]; linarith), hsnd, hg']

/-! ### Every point of the pictures is reached -/

/-- Every height `y` with `|y| ≤ 4` is taken by the second coordinate of the model kink on the
part of the window where the first coordinate of the kink is at most `-2`. -/
theorem IsKinkZone.exists_kinkSnd_eq (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {y : ℝ} (hy : |y| ≤ 4) :
    ∃ s ∈ Ioo α β, X s ≤ -2 ∧ kinkSnd X Yc σ d τ s = y := by
  obtain ⟨s₁, hs₁, hXs₁⟩ := h.exists_left (x := -2) (by norm_num) (by norm_num)
  obtain ⟨s₂, hs₂, hXs₂⟩ := h.exists_right (x := -2) (by norm_num) (by norm_num)
  have hσ := h.tip_mem
  have h1 : s₁ < σ - d := by
    by_contra hc
    linarith [hz.lt s₁ ⟨not_lt.1 hc, by linarith [hs₁.2, hz.pos]⟩]
  have h2 : σ + d < s₂ := by
    by_contra hc
    linarith [hz.lt s₂ ⟨by linarith [hs₂.1, hz.pos], not_lt.1 hc⟩]
  have h12 : s₁ ≤ s₂ := by linarith [hz.pos]
  have hle : ∀ s ∈ Icc s₁ s₂, X s ≤ -2 := by
    intro s hs
    rcases le_total s σ with h3 | h3
    · rw [← hXs₁]
      exact h.strictAntiOn.antitoneOn ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₁.1.trans_le hs.1, h3⟩ hs.1
    · rw [← hXs₂]
      exact h.strictMonoOn.monotoneOn ⟨h3, hs.2.trans_lt hs₂.2⟩ ⟨hs₂.1.le, hs₂.2⟩ hs.2
  have hsub : Icc s₁ s₂ ⊆ Ioo α β := fun s hs => ⟨hs₁.1.trans_le hs.1, hs.2.trans_lt hs₂.2⟩
  have hg : ContinuousOn (fun s => τ * kinkTurn σ d s * (X s + 6)) (Icc s₁ s₂) :=
    (continuous_const.mul (contDiff_kinkTurn σ d).continuous).continuousOn.mul
      ((h.contDiffOn_fst.continuousOn.mono hsub).add continuousOn_const)
  have hv₁ : τ * kinkTurn σ d s₁ * (X s₁ + 6) = -4 * τ := by
    rw [kinkTurn_of_le hz.pos h1.le, hXs₁]
    ring
  have hv₂ : τ * kinkTurn σ d s₂ * (X s₂ + 6) = 4 * τ := by
    rw [kinkTurn_of_ge hz.pos h2.le, hXs₂]
    ring
  have hy' : y ∈ uIcc (τ * kinkTurn σ d s₁ * (X s₁ + 6))
      (τ * kinkTurn σ d s₂ * (X s₂ + 6)) := by
    rw [hv₁, hv₂, mem_uIcc]
    have h3 := abs_le.1 hy
    rcases h.sign with h4 | h4 <;> rw [h4]
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le h12]) hy'
  rw [uIcc_of_le h12] at hs
  exact ⟨s, hsub hs, hle s hs, by rw [kinkSnd_of_le_neg_two (hle s hs)]; exact hsy⟩

/-- For `-2 < x ≤ 24` and two numbers `y`, `g` of the same absolute value, one of the two
parameters with `X = x`, before or after the tip, has `-τ` times the turn times `g` equal to
`y`. -/
theorem IsKinkZone.exists_fst_eq (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {x g y : ℝ} (hx : -2 < x) (hx' : x ≤ 24)
    (hy : |y| = |g|) : ∃ s ∈ Ioo α β, X s = x ∧ -τ * kinkTurn σ d s * g = y := by
  obtain ⟨s₁, hs₁, hXs₁⟩ := h.exists_left (x := x) (by linarith) (by linarith)
  obtain ⟨s₂, hs₂, hXs₂⟩ := h.exists_right (x := x) (by linarith) (by linarith)
  have hσ := h.tip_mem
  have h1 : kinkTurn σ d s₁ = -1 := hz.kinkTurn_of_lt hs₁.2 (by linarith)
  have h2 : kinkTurn σ d s₂ = 1 := hz.kinkTurn_of_gt hs₂.1 (by linarith)
  have hm₁ : s₁ ∈ Ioo α β := ⟨hs₁.1, hs₁.2.trans hσ.2⟩
  have hm₂ : s₂ ∈ Ioo α β := ⟨hσ.1.trans hs₂.1, hs₂.2⟩
  rcases abs_eq_abs.1 hy with h3 | h3 <;> rcases h.sign with h4 | h4
  · exact ⟨s₁, hm₁, hXs₁, by rw [h1, h3, h4]; ring⟩
  · exact ⟨s₂, hm₂, hXs₂, by rw [h2, h3, h4]; ring⟩
  · exact ⟨s₂, hm₂, hXs₂, by rw [h2, h3, h4]; ring⟩
  · exact ⟨s₁, hm₁, hXs₁, by rw [h1, h3, h4]; ring⟩

/-- In the window `-7 < x < 23` the curve `(kinkFst, kinkSnd)` is the kink of the model, in
coordinates. -/
theorem IsKinkZone.exists_kinkFst_kinkSnd_eq_iff (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {x y : ℝ} (hx : -7 < x) (hx' : x < 23) :
    (∃ s ∈ Ioo α β, kinkFst X Yc σ d τ s = x ∧ kinkSnd X Yc σ d τ s = y) ↔
      (x < 0 ∧ |bigonGap x| = roundedAbs y) ∨ (0 ≤ x ∧ |y| = |bigonGap x|) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact hz.kink_of_mem h hs hx'
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · by_cases h2 : x ≤ -2
      · rw [bigonGap_of_le h2] at h1
        have h3 : x + 6 = roundedAbs y := by
          have h4 := one_le_roundedAbs y
          rcases abs_eq (by linarith : (0 : ℝ) ≤ roundedAbs y) |>.1 h1 with h5 | h5 <;> linarith
        have h5 : |y| ≤ 4 := (abs_le_roundedAbs y).trans (by linarith)
        obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_kinkSnd_eq h h5
        exact ⟨s, hs, by rw [kinkFst_of_le hXs, hsy]; linarith, hsy⟩
      · have h2' : -2 < x := not_le.1 h2
        have hg : bigonGap x ≤ -4 :=
          bigonGap_le_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
        have h3 : roundedAbs y = |y| :=
          roundedAbs_eq_abs_of_le (by rw [← h1, abs_of_nonpos (by linarith)]; linarith)
        obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_fst_eq h h2' (by linarith)
          (show |y| = |bigonGap x| by rw [h1, h3])
        exact ⟨s, hs, by rw [kinkFst_of_gt (by rw [hXs]; exact h2'), hXs],
          by rw [kinkSnd_of_le (by rw [hXs]; linarith), hXs, hsy]⟩
    · obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_fst_eq h (x := x) (by linarith) (by linarith) h1
      exact ⟨s, hs, by rw [kinkFst_of_gt (by rw [hXs]; linarith), hXs],
        by rw [kinkSnd_of_le (by rw [hXs]; linarith), hXs, hsy]⟩

/-- In the window `-7 < x < 23` the curve `(kinkFst, fingerSnd)` is the finger of the model, in
coordinates. -/
theorem IsKinkZone.exists_kinkFst_fingerSnd_eq_iff (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {x y : ℝ} (hx : -7 < x) (hx' : x < 23) :
    (∃ s ∈ Ioo α β, kinkFst X Yc σ d τ s = x ∧ fingerSnd X Yc σ d τ s = y) ↔
      (x < 0 ∧ |bigonGap x| = roundedAbs y) ∨ (0 ≤ x ∧ |y| = roundedAbs (bigonGap x)) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact hz.finger_of_mem h hs hx'
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · by_cases h2 : x ≤ -2
      · rw [bigonGap_of_le h2] at h1
        have h3 : x + 6 = roundedAbs y := by
          have h4 := one_le_roundedAbs y
          rcases abs_eq (by linarith : (0 : ℝ) ≤ roundedAbs y) |>.1 h1 with h5 | h5 <;> linarith
        have h5 : |-y| ≤ 4 := by
          rw [abs_neg]
          exact (abs_le_roundedAbs y).trans (by linarith)
        obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_kinkSnd_eq h h5
        exact ⟨s, hs, by rw [kinkFst_of_le hXs, hsy, roundedAbs_neg]; linarith,
          by rw [fingerSnd_of_le_neg_two (h.le_fst hs) hXs, ← kinkSnd_of_le_neg_two (Yc := Yc) hXs,
            hsy, neg_neg]⟩
      · have h2' : -2 < x := not_le.1 h2
        have hg : bigonGap x ≤ -4 :=
          bigonGap_le_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
        have h3 : roundedAbs y = |y| :=
          roundedAbs_eq_abs_of_le (by rw [← h1, abs_of_nonpos (by linarith)]; linarith)
        have hg' : roundedAbs (bigonGap x) = |bigonGap x| :=
          roundedAbs_eq_abs_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)
        obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_fst_eq h h2' (by linarith)
          (show |y| = |roundedAbs (bigonGap x)| by
            rw [abs_of_pos (roundedAbs_pos _), hg', h1, h3])
        exact ⟨s, hs, by rw [kinkFst_of_gt (by rw [hXs]; exact h2'), hXs],
          by rw [fingerSnd_of_le (by rw [hXs]; linarith), hXs, hsy]⟩
    · obtain ⟨s, hs, hXs, hsy⟩ := hz.exists_fst_eq h (x := x) (by linarith) (by linarith)
        (show |y| = |roundedAbs (bigonGap x)| by rw [abs_of_pos (roundedAbs_pos _), h1])
      exact ⟨s, hs, by rw [kinkFst_of_gt (by rw [hXs]; linarith), hXs],
        by rw [fingerSnd_of_le (by rw [hXs]; linarith), hXs, hsy]⟩

/-! ### The pictures -/

/-- In the window of the model the curve `(kinkFst, kinkSnd)` is the kink of the
model. -/
theorem IsKinkZone.exists_kink_eq_iff (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ z ∈ bigonKinkWindow,
      (∃ s ∈ Set.Ioo α β, !₂[kinkFst X Yc σ d τ s, kinkSnd X Yc σ d τ s] = z) ↔
        (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
          (0 ≤ z 0 ∧ |z 1| = |bigonGap (z 0)|) := by
  intro z hzw
  rw [← hz.exists_kinkFst_kinkSnd_eq_iff h hzw.1 hzw.2.1]
  exact exists_congr fun s => and_congr_right fun _ => plane_eq_iff_apply

/-- In the window of the model the curve `(kinkFst, fingerSnd)` is the finger of
the model. -/
theorem IsKinkZone.exists_finger_eq_iff (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ z ∈ bigonKinkWindow,
      (∃ s ∈ Set.Ioo α β, !₂[kinkFst X Yc σ d τ s, fingerSnd X Yc σ d τ s] = z) ↔
        (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
          (0 ≤ z 0 ∧ |z 1| = roundedAbs (bigonGap (z 0))) := by
  intro z hzw
  rw [← hz.exists_kinkFst_fingerSnd_eq_iff h hzw.1 hzw.2.1]
  exact exists_congr fun s => and_congr_right fun _ => plane_eq_iff_apply

end Diagram
