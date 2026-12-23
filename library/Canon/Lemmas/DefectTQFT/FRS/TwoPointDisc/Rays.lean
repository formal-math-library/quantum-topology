/-
The coloured directed points of curves of the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Diagram

/-!
# Rays of curves

A curve of the plane with a colour gives the set of its points, each with the positive multiples
of its velocity and the colour: all that a figure keeps of a planar drawing.  The two legs of the
two-point drawing leave the column `|y| ≤ 11/40` along the vertical diameter.

## Main definitions

* `DefectTQFT.TwoPointDisc.tagged γ X`: the set of a curve.
* `DefectTQFT.TwoPointDisc.vseg a b`: the segment of the vertical diameter from `a` to `b`.

## Main results

* `DefectTQFT.TwoPointDisc.tagged_split`, `DefectTQFT.TwoPointDisc.tagged_vertical`.
* `DefectTQFT.TwoPointDisc.tagged_stroke`: the strokes that reach the circle.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace DefectTQFT.TwoPointDisc

variable {C : Type u}

/-- The points of the curve, with their directions and the colour. -/
def tagged (γ : ℝ → ℝ × ℝ) (X : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), z = (γ s, a • deriv γ s, X)}

/-- The segment of the vertical diameter from height `a` to height `b`. -/
def vseg (a b s : ℝ) : ℝ × ℝ := (0, a + (b - a) * s)

theorem contDiff_vseg (a b : ℝ) : ContDiff ℝ ∞ (vseg a b) := by
  unfold vseg
  fun_prop

theorem deriv_vseg (a b s : ℝ) : deriv (vseg a b) s = ((0 : ℝ), b - a) :=
  ((hasDerivAt_const s (0 : ℝ)).prodMk
    (((hasDerivAt_id s).const_mul (b - a)).const_add a |>.congr_deriv (by ring))).deriv

theorem mem_tagged_vseg {a b : ℝ} (hab : a ≠ b) {X : C} {z : (ℝ × ℝ) × (ℝ × ℝ) × C} :
    z ∈ tagged (vseg a b) X ↔
      ∃ y ∈ uIcc a b, ∃ c : ℝ, 0 < c * (b - a) ∧ z = ((0, y), (0, c), X) := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨a + (b - a) * s, ?_, t * (b - a), ?_, ?_⟩
    · rcases hab.lt_or_gt with h | h
      · rw [uIcc_of_le h.le]
        constructor <;> nlinarith [hs.1, hs.2]
      · rw [uIcc_of_ge h.le]
        constructor <;> nlinarith [hs.1, hs.2]
    · rw [mul_assoc]
      exact mul_pos ht (mul_self_pos.2 hne)
    · simp [deriv_vseg, vseg]
  · rintro ⟨y, hy, c, hc, rfl⟩
    have hy' : (y - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
      rcases hab.lt_or_gt with h | h
      · rw [uIcc_of_le h.le] at hy
        exact ⟨div_nonneg (by linarith [hy.1]) (by linarith), (div_le_one (by linarith)).2
          (by linarith [hy.2])⟩
      · rw [uIcc_of_ge h.le] at hy
        exact ⟨div_nonneg_of_nonpos (by linarith [hy.2]) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith [hy.1])⟩
    refine ⟨(y - a) / (b - a), hy', c / (b - a), ?_, ?_⟩
    · have := div_pos hc (mul_self_pos.2 hne)
      rwa [mul_div_mul_right _ _ hne] at this
    · simp only [deriv_vseg, vseg, Prod.smul_mk, smul_eq_mul, mul_zero, div_mul_cancel₀ _ hne,
        mul_div_cancel₀ _ hne, add_sub_cancel]

theorem tagged_vseg_union {a b c : ℝ} (h : (a < b ∧ b < c) ∨ (c < b ∧ b < a)) (X : C) :
    tagged (vseg a c) X = tagged (vseg a b) X ∪ tagged (vseg b c) X := by
  have hac : a ≠ c := by rcases h with h | h <;> intro e <;> linarith
  have hab : a ≠ b := by rcases h with h | h <;> intro e <;> linarith
  have hbc : b ≠ c := by rcases h with h | h <;> intro e <;> linarith
  ext z
  simp only [mem_union, mem_tagged_vseg hac, mem_tagged_vseg hab, mem_tagged_vseg hbc]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [uIcc_of_le (h1.trans h2).le, uIcc_of_le h1.le, uIcc_of_le h2.le]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩
      have ht' : 0 < t := pos_of_mul_pos_left ht (by linarith)
      rcases le_total y b with hy | hy
      · exact Or.inl ⟨y, ⟨hy1, hy⟩, t, mul_pos ht' (by linarith), rfl⟩
      · exact Or.inr ⟨y, ⟨hy, hy2⟩, t, mul_pos ht' (by linarith), rfl⟩
    · rintro (⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩)
      all_goals
        have ht' : 0 < t := pos_of_mul_pos_left ht (by linarith)
        exact ⟨y, ⟨by linarith, by linarith⟩, t, mul_pos ht' (by linarith), rfl⟩
  · rw [uIcc_of_ge (h1.trans h2).le, uIcc_of_ge h2.le, uIcc_of_ge h1.le]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩
      have ht' : t < 0 := by nlinarith
      rcases le_total y b with hy | hy
      · exact Or.inr ⟨y, ⟨hy1, hy⟩, t, mul_pos_of_neg_of_neg ht' (by linarith), rfl⟩
      · exact Or.inl ⟨y, ⟨hy, hy2⟩, t, mul_pos_of_neg_of_neg ht' (by linarith), rfl⟩
    · rintro (⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, t, ht, rfl⟩)
      all_goals
        have ht' : t < 0 := by nlinarith
        exact ⟨y, ⟨by linarith, by linarith⟩, t, mul_pos_of_neg_of_neg ht' (by linarith), rfl⟩

/-- A curve splits at an interior parameter. -/
theorem tagged_split {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (X : C) :
    tagged γ X =
      tagged (fun s => γ (m * s)) X ∪ tagged (fun s => γ (m + (1 - m) * s)) X := by
  have hd : ∀ (p q s : ℝ), deriv (fun t => γ (p + q * t)) s = q • deriv γ (p + q * s) :=
    fun p q s => ((hγ.differentiable (by simp) _).hasDerivAt.scomp s
      ((((hasDerivAt_id s).const_mul q).const_add p).congr_deriv (mul_one q))).deriv
  have hm1 : 0 < 1 - m := sub_pos.2 hm.2
  have hd0 : ∀ s, deriv (fun t => γ (m * t)) s = m • deriv γ (m * s) := fun s => by
    simpa only [zero_add] using hd 0 m s
  ext z
  simp only [mem_union, tagged, mem_ofPred_eq, hd, hd0, smul_smul]
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    rcases le_total s m with h | h
    · refine Or.inl ⟨s / m, ⟨div_nonneg hs.1 hm.1.le, (div_le_one hm.1).2 h⟩, a / m,
        div_pos ha hm.1, ?_⟩
      rw [mul_div_cancel₀ _ hm.1.ne', div_mul_cancel₀ _ hm.1.ne']
    · refine Or.inr ⟨(s - m) / (1 - m), ⟨div_nonneg (by linarith) hm1.le,
        (div_le_one hm1).2 (by linarith [hs.2])⟩, a / (1 - m), div_pos ha hm1, ?_⟩
      rw [mul_div_cancel₀ _ hm1.ne', div_mul_cancel₀ _ hm1.ne', add_sub_cancel]
  · rintro (⟨s, hs, a, ha, rfl⟩ | ⟨s, hs, a, ha, rfl⟩)
    · exact ⟨m * s, ⟨mul_nonneg hm.1.le hs.1, by nlinarith [hs.2, hm.1, hm.2]⟩, a * m,
        mul_pos ha hm.1, rfl⟩
    · exact ⟨m + (1 - m) * s, ⟨by nlinarith [hs.1, hm.1], by nlinarith [hs.2]⟩, a * (1 - m),
        mul_pos ha hm1, rfl⟩

/-- A curve that moves monotonically on the vertical diameter is its segment. -/
theorem tagged_vertical {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {τ : ℝ}
    (hτ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < τ * deriv φ s)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s = (0, φ s) ∧ deriv γ s = (0, deriv φ s)) (X : C) :
    tagged γ X = tagged (vseg (φ 0) (φ 1)) X := by
  obtain ⟨c₀, hc₀, hmvt⟩ := exists_deriv_eq_slope φ zero_lt_one hφ.continuous.continuousOn
    hφ.differentiableOn
  rw [sub_zero, div_one] at hmvt
  have hdir : 0 < τ * (φ 1 - φ 0) := hmvt ▸ hτ c₀ ⟨hc₀.1.le, hc₀.2.le⟩
  have hne : φ 0 ≠ φ 1 := fun h => by simp [h] at hdir
  have hsgn : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv φ s * (φ 1 - φ 0) := fun s hs => by
    have h := mul_pos (hτ s hs) hdir
    rcases lt_trichotomy τ 0 with hτ0 | rfl | hτ0
    · nlinarith [mul_self_pos.2 hτ0.ne]
    · simp at hdir
    · nlinarith [mul_self_pos.2 hτ0.ne']
  ext z
  rw [mem_tagged_vseg hne]
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    refine ⟨φ s, ?_, a * deriv φ s, by rw [mul_assoc]; exact mul_pos ha (hsgn s hs), ?_⟩
    · rcases hne.lt_or_gt with h | h
      · have hm : MonotoneOn φ (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          hφ.continuous.continuousOn hφ.differentiableOn fun x hx => by
            have := hsgn x (interior_subset hx)
            exact (pos_of_mul_pos_left this (by linarith)).le
        rw [uIcc_of_le h.le]
        exact ⟨hm ⟨le_rfl, zero_le_one⟩ hs hs.1, hm hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
      · have hm : AntitoneOn φ (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          hφ.continuous.continuousOn hφ.differentiableOn fun x hx => by
            have := hsgn x (interior_subset hx)
            nlinarith
        rw [uIcc_of_ge h.le]
        exact ⟨hm hs ⟨zero_le_one, le_rfl⟩ hs.2, hm ⟨le_rfl, zero_le_one⟩ hs hs.1⟩
    · simp [(hγ s hs).1, (hγ s hs).2]
  · rintro ⟨y, hy, c, hc, rfl⟩
    obtain ⟨s, hs, rfl⟩ : y ∈ φ '' uIcc 0 1 :=
      intermediate_value_uIcc hφ.continuous.continuousOn hy
    rw [uIcc_of_le zero_le_one] at hs
    have hd : deriv φ s ≠ 0 := fun h => by simpa [h] using hsgn s hs
    refine ⟨s, hs, c / deriv φ s, ?_, ?_⟩
    · have h := mul_pos hc (hsgn s hs)
      have h2 : 0 < c * deriv φ s := by
        nlinarith [mul_self_pos.2 (sub_ne_zero.2 hne.symm)]
      have h3 := div_pos h2 (mul_self_pos.2 hd)
      rwa [mul_div_mul_right _ _ hd] at h3
    · simp [(hγ s hs).1, (hγ s hs).2, hd]

/-- The height at which a leg that reaches the parameter `δ` lies, above the middle. -/
def radiusAt (δ : ℝ) : ℝ := √(radiusSq δ 1)

theorem polarPt_pole (b : Bool) (δ : ℝ) :
    polarPt δ (if b then π / 2 else -(π / 2)) = (0, (if b then 1 else -1) * radiusAt δ) := by
  cases b <;> simp [polarPt, radial, radiusAt]

/-- The leg that starts on the circle is the segment to the column, then the leg of the column. -/
theorem tagged_stroke (b : Bool) (X : C) :
    tagged (legPt 1 b) X =
      tagged (vseg (if b then 1 else -1) (if b then 11 / 40 else -(11 / 40))) X ∪
        tagged (legPt capParam b) X := by
  set δ₀ := attachParam (legSlope b) with hδ₀
  obtain ⟨h0, h0'⟩ := attachParam_mem b
  have hc := capParam_mem
  have hl : log δ₀ < 0 := log_neg h0 (by linarith)
  set m := log capParam / log δ₀ with hmdef
  have hlc : log capParam < 0 := log_neg (by linarith [hc.1]) (by linarith [hc.2])
  have hlt : log δ₀ < log capParam := log_lt_log h0 (by linarith [hc.1])
  have hm : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos_of_neg_of_neg hlc hl, (div_lt_one_of_neg hl).2 hlt⟩
  have hexp : exp (m * log δ₀) = capParam := by
    rw [hmdef, div_mul_cancel₀ _ hl.ne, exp_log (by linarith [hc.1])]
  have hone : ∀ s, legParam 1 δ₀ s = exp (s * log δ₀) := fun s => by simp [legParam]
  have e2 : (fun s => legPt 1 b (m + (1 - m) * s)) = legPt capParam b := funext fun s => by
    have hp : legParam 1 δ₀ (m + (1 - m) * s) = legParam capParam δ₀ s := by
      rw [hone, legParam, log_div h0.ne' (by linarith [hc.1]), ← hexp, log_exp, ← exp_add]
      congr 1
      ring
    show polarPt (legParam 1 δ₀ _) (legAngle b (legParam 1 δ₀ _)) = _
    rw [hp]
    rfl
  have hge : ∀ s : ℝ, s ≤ 1 → capParam ≤ legParam 1 δ₀ (m * s) := fun s hs => by
    rw [hone, ← hexp, exp_le_exp]
    nlinarith [mul_le_mul_of_nonpos_right (mul_le_of_le_one_right hm.1.le hs) hl.le]
  set σ : ℝ := if b then 1 else -1 with hσ
  let φ : ℝ → ℝ := fun s => σ * radiusAt (legParam 1 δ₀ (m * s))
  have hpos : ∀ s, 0 < legParam 1 δ₀ (m * s) := fun s => legParam_pos one_pos _
  have hrad : ∀ δ : ℝ, 0 < δ → 0 < radiusSq δ 1 := fun δ h =>
    radiusSq_pos_of_nonneg h.le ⟨zero_le_one, le_rfl⟩
  have hD : ∀ s, HasDerivAt φ (σ * ((1 - loopSq 1) * (legParam 1 δ₀ (m * s) *
      (log δ₀ * m)) / (2 * √(radiusSq (legParam 1 δ₀ (m * s)) 1)))) s := fun s => by
    have h1 : HasDerivAt (fun t => legParam 1 δ₀ (m * t))
        (legParam 1 δ₀ (m * s) * (log δ₀ * m)) s := by
      have h : HasDerivAt (fun t => exp (m * log δ₀ * t))
          (exp (m * log δ₀ * s) * (m * log δ₀ * 1)) s :=
        (((hasDerivAt_id s).const_mul (m * log δ₀))).exp
      have e : (fun t => legParam 1 δ₀ (m * t)) = fun t => exp (m * log δ₀ * t) :=
        funext fun t => by rw [hone]; congr 1; ring
      rw [e, hone]
      convert h using 1
      rw [mul_one, mul_right_comm, mul_comm (log δ₀) m]
    have h2 : HasDerivAt (fun t => radiusSq (legParam 1 δ₀ (m * t)) 1)
        ((1 - loopSq 1) * (legParam 1 δ₀ (m * s) * (log δ₀ * m))) s := by
      have e : (fun t => radiusSq (legParam 1 δ₀ (m * t)) 1) =
          fun t => loopSq 1 + (1 - loopSq 1) * legParam 1 δ₀ (m * t) :=
        funext fun t => by rw [radiusSq]; ring
      rw [e]
      exact (h1.const_mul _).const_add _
    exact (h2.sqrt (hrad _ (hpos s)).ne').const_mul σ
  have hγ : ∀ s : ℝ, ∀ᶠ t in 𝓝 s, s ≤ 1 → legPt 1 b (m * t) = (0, φ t) := fun s => by
    by_cases hs : s ≤ 1
    · have hev : ∀ᶠ t in 𝓝 s, 1 / 25 < legParam 1 δ₀ (m * t) :=
        ((contDiff_legParam 1 δ₀).continuous.comp (continuous_const.mul continuous_id))
          |>.continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le hc.1 (hge s hs)))
      filter_upwards [hev] with t ht _
      have e : legAngle b (legParam 1 δ₀ (m * t)) = if b then π / 2 else -(π / 2) :=
        legAngle_of_ge b ht.le
      show polarPt (legParam 1 δ₀ (m * t)) (legAngle b (legParam 1 δ₀ (m * t))) = _
      rw [e, polarPt_pole]
    · exact Eventually.of_forall fun t h => absurd h hs
  have hφ0 : φ 0 = if b then 1 else -1 := by
    simp only [φ, mul_zero, legParam_zero, radiusAt, hσ]
    simp [radiusSq]
  have hφ1 : φ 1 = if b then 11 / 40 else -(11 / 40) := by
    simp only [φ, mul_one, hone, hexp, radiusAt, radiusSq_capParam, hσ]
    cases b <;> simp <;> exact sqrt_sq (by norm_num)
  rw [tagged_split (contDiff_legPt one_pos b) hm, e2, ← hφ1, hσ, ← hφ0]
  congr 1
  refine tagged_vertical (τ := -σ) (fun s => (hD s).differentiableAt) (fun s _ => ?_)
    (fun s hs => ⟨(hγ s).self_of_nhds hs.2, ?_⟩) X
  · rw [(hD s).deriv]
    have hl1 : loopSq 1 < 1 := by
      have := loopSq_le (u := 1) le_rfl
      linarith
    have hσ2 : σ * σ = 1 := by cases b <;> simp [hσ]
    have hneg : (1 - loopSq 1) * (legParam 1 δ₀ (m * s) * (log δ₀ * m)) /
        (2 * √(radiusSq (legParam 1 δ₀ (m * s)) 1)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith)
        (mul_neg_of_pos_of_neg (hpos s) (mul_neg_of_neg_of_pos hl hm.1)))
        (mul_pos two_pos (sqrt_pos.2 (hrad _ (hpos s))))
    rw [neg_mul, ← mul_assoc, hσ2, one_mul]
    linarith
  · rw [Filter.EventuallyEq.deriv_eq ((hγ s).mono fun t ht => ht hs.2)]
    exact ((hasDerivAt_const s (0 : ℝ)).prodMk (hD s)).deriv.trans (by rw [(hD s).deriv])

end DefectTQFT.TwoPointDisc

end
