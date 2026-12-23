/-
The positions through which a fold is made, passed and undone.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Frame

/-!
# Positions of folds

The bent difference has one simple zero while it is a combination of the difference at rest, the
cubic and a line with that zero, and while the cubic and its bump are below zero at the fold.  It
has one in each of three intervals while they are above.  The right fold is the left one turned
about.  A zero that is the only one in an interval depends continuously on the position.

## Main results

* `FloerLinks.Sweep.continuousOn_of_root_unique`: unique zeros are continuous.
* `FloerLinks.Sweep.IsBendFrame.gap_combination`: **combinations with one zero.**
* `FloerLinks.Sweep.IsBendFrame.gap_one`, `FloerLinks.Sweep.IsBendFrame.gap_three`:
  **the left fold.**
* `FloerLinks.Sweep.bentGap_mirror`: the right fold is the left one turned about.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace FloerLinks.Sweep

/-- **A zero that is the only one in an interval** depends continuously on the parameter. -/
theorem continuousOn_of_root_unique {X : Type*} [TopologicalSpace X] {S : Set X} {a b : ℝ}
    {f : X → ℝ → ℝ} (hf : Continuous fun q : X × ℝ => f q.1 q.2) {τ : X → ℝ}
    (hτ : ∀ p ∈ S, ∀ t ∈ Icc a b, f p t = 0 ↔ t = τ p) (hmem : ∀ p ∈ S, τ p ∈ Icc a b) :
    ContinuousOn τ S := by
  intro p hp
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  have hK : IsCompact (Icc a b ∩ (Metric.ball (τ p) ε)ᶜ) :=
    isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  have hne : ∀ t ∈ Icc a b ∩ (Metric.ball (τ p) ε)ᶜ, ∀ᶠ q : X × ℝ in 𝓝 (p, t),
      f q.1 q.2 ≠ 0 := fun t ht =>
    hf.continuousAt.eventually_ne fun h0 =>
      ht.2 (((hτ p hp t ht.1).1 h0) ▸ Metric.mem_ball_self hε)
  filter_upwards [nhdsWithin_le_nhds (hK.eventually_forall_of_forall_eventually
    (P := fun q t => f q t ≠ 0) hne), self_mem_nhdsWithin] with q hq hqS
  by_contra hfar
  exact hq (τ q) ⟨hmem q hqS, fun h => hfar (Metric.mem_ball.1 h)⟩
    ((hτ q hqS _ (hmem q hqS)).2 rfl)

/-- The bent difference is smooth in the position and the place. -/
theorem contDiff_bentGap {d φ : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => bentGap d φ q.1 q.2 := by
  have hg : ∀ i, ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => saturate (q.1 i) := fun i =>
    contDiff_saturate.comp ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  have hd' : ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => d q.2 := hd.comp contDiff_snd
  have hχ : ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => foldBlend q.2 :=
    foldBlend.contDiff.comp contDiff_snd
  have hφ₁ : ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => φ q.2 := hφ.comp contDiff_snd
  have hφ₂ : ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => φ (-q.2) := hφ.comp contDiff_snd.neg
  have hx : ContDiff ℝ ∞ fun q : (Fin 5 → ℝ) × ℝ => q.2 := contDiff_snd
  have hcub := (hx.pow 3).sub ((contDiff_const (c := (3 : ℝ))).mul hx)
  have hraw := (((((((contDiff_const (c := (1 : ℝ))).sub (hg 0)).sub (hg 1)).mul hd').add
    ((hg 0).mul hcub)).add ((hg 1).mul hx)).add (hg 2)).add ((hg 3).mul hφ₁) |>.add
      ((hg 4).mul hφ₂)
  exact hd'.add (hχ.mul (hraw.sub hd'))

/-- Where the blend is a number the bent difference is that combination, and near the folds it has
the slope of the combination. -/
theorem deriv_bentGap_of_abs_lt (d φ : ℝ → ℝ) {g : Fin 5 → ℝ} (hg : ∀ i, |g i| ≤ 11) {x : ℝ}
    (hx : |x| < 6) : deriv (bentGap d φ g) x = deriv (rawGap d φ g) x :=
  Filter.EventuallyEq.deriv_eq <| (eventually_of_mem
    ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
    fun _ hz => bentGap_of_abs_le d φ hg (le_of_lt hz))

/-- A difference of one sign at rest keeps it where the combination has it too. -/
theorem bentGap_sign {d φ : ℝ → ℝ} {g : Fin 5 → ℝ} (hg : ∀ i, |g i| ≤ 11) {x : ℝ} :
    (0 < d x → 0 < rawGap d φ g x → 0 < bentGap d φ g x) ∧
      (d x < 0 → rawGap d φ g x < 0 → bentGap d φ g x < 0) := by
  have hs : saturate ∘ g = g := funext fun i => saturate_of_abs_le (hg i)
  have e : bentGap d φ g x = (1 - foldBlend x) * d x + foldBlend x * rawGap d φ g x := by
    rw [bentGap, hs]
    ring
  have h₀ := foldBlend.nonneg (x := x)
  have h₁ := foldBlend.le_one (x := x)
  rw [e]
  rcases h₀.lt_or_eq with hp | hp
  · exact ⟨fun a b => by nlinarith [mul_pos hp b, mul_nonneg (sub_nonneg.2 h₁) a.le],
      fun a b => by nlinarith [mul_neg_of_pos_of_neg hp b,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) a.le]⟩
  · rw [← hp]
    exact ⟨fun a _ => by simpa using a, fun a _ => by simpa using a⟩

/-- **The right fold is the left one turned about.** -/
theorem bentGap_mirror (d φ : ℝ → ℝ) {c b x : ℝ} (hc : |c| ≤ 11) (hb : |b| ≤ 11) (hx : |x| ≤ 6) :
    bentGap d φ ![1, 0, c, 0, b] x = -bentGap d φ ![1, 0, -c, -b, 0] (-x) := by
  have h₁ : ∀ i, |(![1, 0, c, 0, b] : Fin 5 → ℝ) i| ≤ 11 := fun i => by
    fin_cases i <;> simp [hc, hb]
  have h₂ : ∀ i, |(![1, 0, -c, -b, 0] : Fin 5 → ℝ) i| ≤ 11 := fun i => by
    fin_cases i <;> simp [hc, hb]
  rw [bentGap_of_abs_le d φ h₁ hx, bentGap_of_abs_le d φ h₂ (by rwa [abs_neg])]
  simp [rawGap]
  ring

namespace IsBendFrame

variable {n : ℕ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ φ : ℝ → ℝ} {Y s w δ : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include h

/-- The difference at rest vanishes at the crossing alone. -/
theorem gap_eq : d (5 / 2) = 0 := by
  have hc := h.smooth_gap.continuous
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto (hc.continuousWithinAt (s := Iio (5 / 2)) (x := 5 / 2)).tendsto
      (eventually_of_mem self_mem_nhdsWithin fun x hx => (h.gap_neg x hx).le)
  · exact ge_of_tendsto (hc.continuousWithinAt (s := Ioi (5 / 2)) (x := 5 / 2)).tendsto
      (eventually_of_mem self_mem_nhdsWithin fun x hx => (h.gap_pos x hx).le)

/-- **Combinations with one zero**: of the difference at rest, the cubic with the zero
`r = ± 5 / 2` and the line with the zero `r`. -/
theorem gap_combination {a l r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hal : a + l ≤ 1) (hr : |r| ≤ 5 / 2) (hd : a + l < 1 → r = 5 / 2)
    (hcub : 0 < a → r = 5 / 2 ∨ r = -(5 / 2)) :
    let G := bentGap d φ ![a, l, -a * (r ^ 3 - 3 * r) - l * r, 0, 0]
    G r = 0 ∧ 0 < deriv G r ∧ (∀ x < r, G x < 0) ∧ ∀ x, r < x → 0 < G x := by
  intro G
  set g : Fin 5 → ℝ := ![a, l, -a * (r ^ 3 - 3 * r) - l * r, 0, 0]
  obtain ⟨hr₀, hr₁⟩ := abs_le.1 hr
  have hg : ∀ i, |g i| ≤ 11 := fun i => by
    fin_cases i
    · simp [g, abs_of_nonneg ha]; linarith
    · simp [g, abs_of_nonneg hl]; linarith
    · have e : |r ^ 3 - 3 * r| ≤ 10 := abs_le.2
        ⟨by nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1)],
          by nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1)]⟩
      obtain ⟨e₀, e₁⟩ := abs_le.1 e
      show |-a * (r ^ 3 - 3 * r) - l * r| ≤ 11
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    all_goals simp [g]
  have hraw : ∀ x, rawGap d φ g x = (1 - a - l) * d x +
      (a * foldCubic (-(r ^ 3 - 3 * r)) x + l * (x - r)) := fun x => by
    simp [rawGap, g, foldCubic]
    ring
  have hfac : ∀ x, 0 < a → ∃ q > 0, foldCubic (-(r ^ 3 - 3 * r)) x = (x - r) * q := by
    intro x hp
    refine ⟨x ^ 2 + r * x + r ^ 2 - 3, ?_, by simp only [foldCubic]; ring⟩
    rcases hcub hp with rfl | rfl
    · nlinarith [sq_nonneg (x + 5 / 4)]
    · nlinarith [sq_nonneg (x - 5 / 4)]
  have hsign : ∀ x, x ≠ r → 0 < (x - r) * rawGap d φ g x := by
    intro x hx
    have hsq : 0 < (x - r) ^ 2 := by have := sub_ne_zero.2 hx; positivity
    have t₁ : 0 ≤ (x - r) * ((1 - a - l) * d x) ∧
        (a + l < 1 → 0 < (x - r) * ((1 - a - l) * d x)) := by
      rcases hal.lt_or_eq with hlt | he
      · have := hd hlt
        subst this
        have hp : 0 < (x - 5 / 2) * d x := by
          rcases lt_or_gt_of_ne hx with h' | h'
          · exact mul_pos_of_neg_of_neg (by linarith) (h.gap_neg x h')
          · exact mul_pos (by linarith) (h.gap_pos x h')
        have e := mul_pos (show 0 < 1 - a - l by linarith) hp
        exact ⟨by linarith, fun _ => by linarith⟩
      · rw [show 1 - a - l = 0 by linarith]
        simp [he]
    have t₂ : 0 ≤ (x - r) * (a * foldCubic (-(r ^ 3 - 3 * r)) x) ∧
        (0 < a → 0 < (x - r) * (a * foldCubic (-(r ^ 3 - 3 * r)) x)) := by
      rcases ha.lt_or_eq with hp | he
      · obtain ⟨q, hq, e⟩ := hfac x hp
        have e' := mul_pos (mul_pos hp hq) hsq
        rw [e]
        exact ⟨by linarith, fun _ => by linarith⟩
      · simp [← he]
    have t₃ : 0 ≤ (x - r) * (l * (x - r)) := by nlinarith
    rw [hraw, mul_add, mul_add]
    rcases ha.lt_or_eq with hp | he
    · linarith [t₁.1, t₂.2 hp]
    rcases hal.lt_or_eq with hlt | he'
    · linarith [t₁.2 hlt, t₂.1]
    · rw [← he] at he' ⊢
      obtain rfl : l = 1 := by linarith
      linarith [t₁.1]
  have hG₀ : G r = 0 := by
    show bentGap d φ g r = 0
    rw [bentGap_of_abs_le d φ hg (by linarith), hraw]
    rcases hal.lt_or_eq with hlt | he
    · have := hd hlt
      subst this
      rw [h.gap_eq, sub_self, mul_zero, mul_zero, zero_add, add_zero]
      simp [foldCubic]
    · rw [show 1 - a - l = 0 by linarith]
      simp [foldCubic]
  have hraw' : HasDerivAt (rawGap d φ g)
      ((1 - a - l) * deriv d r + (a * (3 * r ^ 2 - 3) + l * 1)) r := by
    rw [show rawGap d φ g = _ from funext hraw]
    exact ((h.smooth_gap.differentiable (by simp) r).hasDerivAt.const_mul _).add
      (((hasDerivAt_foldCubic _ r).const_mul a).add (((hasDerivAt_id r).sub_const r).const_mul l))
  refine ⟨hG₀, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show 0 < deriv (bentGap d φ g) r
    rw [deriv_bentGap_of_abs_lt d φ hg (by linarith), hraw'.deriv]
    have t₁ : 0 ≤ (1 - a - l) * deriv d r ∧ (a + l < 1 → 0 < (1 - a - l) * deriv d r) := by
      rcases hal.lt_or_eq with hlt | he
      · have e := mul_pos (show 0 < 1 - a - l by linarith) (hd hlt ▸ h.gap_rise)
        exact ⟨e.le, fun _ => e⟩
      · rw [show 1 - a - l = 0 by linarith]
        simp [he]
    rcases ha.lt_or_eq with hp | he
    · rcases hcub hp with rfl | rfl <;> nlinarith [t₁.1]
    rcases hal.lt_or_eq with hlt | he'
    · have := t₁.2 hlt
      rw [← he] at this ⊢
      linarith
    · rw [← he] at he' ⊢
      obtain rfl : l = 1 := by linarith
      norm_num
  · by_cases h6 : x < -6
    · refine (bentGap_sign hg).2 (h.gap_neg x (by linarith)) ?_
      nlinarith [hsign x hx.ne]
    by_cases h6' : |x| ≤ 6
    · show bentGap d φ g x < 0
      rw [bentGap_of_abs_le d φ hg h6']
      nlinarith [hsign x hx.ne]
    · exfalso
      exact h6' (abs_le.2 ⟨not_lt.1 h6, by linarith⟩)
  · by_cases h6 : 6 < x
    · refine (bentGap_sign hg).1 (h.gap_pos x (by linarith)) ?_
      nlinarith [hsign x hx.ne']
    · show 0 < bentGap d φ g x
      rw [bentGap_of_abs_le d φ hg (abs_le.2 ⟨by linarith, not_lt.1 h6⟩)]
      nlinarith [hsign x hx.ne']

variable (hφ : IsFoldBump φ w δ) {c b : ℝ} (hc : |c| ≤ 17 / 2) (hb : |b| ≤ δ)

/-- **The left fold**: the bent cubic near the folds, of the sign of the cubic beyond. -/
theorem gap_fold (hφ : IsFoldBump φ w δ) (hc : |c| ≤ 17 / 2) (hb : |b| ≤ δ) :
    let G := bentGap d φ ![1, 0, c, b, 0]
    (∀ x ∈ Icc (-6 : ℝ) 6, G x = bentCubic φ c b x) ∧ G (-6) < 0 ∧ 0 < G 6 ∧
      (∀ x ≤ -6, G x < 0) ∧ (∀ x, 6 ≤ x → 0 < G x) ∧
      ∀ x, |x| < 6 → deriv G x = deriv (bentCubic φ c b) x := by
  intro G
  set g : Fin 5 → ℝ := ![1, 0, c, b, 0]
  have hg : ∀ i, |g i| ≤ 11 := fun i => by
    fin_cases i <;> simp [g] <;> linarith [hφ.height_le, abs_nonneg b]
  have hraw : rawGap d φ g = bentCubic φ c b := funext fun x => by
    simp [rawGap, g, bentCubic, foldCubic]
  have hin : ∀ x ∈ Icc (-6 : ℝ) 6, G x = bentCubic φ c b x := fun x hx => by
    rw [← hraw]
    exact bentGap_of_abs_le d φ hg (abs_le.2 hx)
  obtain ⟨hc₀, hc₁⟩ := abs_le.1 hc
  have hout : ∀ x, 6 ≤ |x| → bentCubic φ c b x = foldCubic c x := fun x hx => by
    have hw := hφ.width_le
    simp [bentCubic, hφ.zero x (by
      have := abs_sub_abs_le_abs_sub x (-1)
      rw [abs_neg, abs_one, sub_neg_eq_add] at this
      linarith)]
  have hlow : ∀ x ≤ -6, G x < 0 := fun x hx => (bentGap_sign hg).2 (h.gap_neg x (by linarith)) <| by
    rw [hraw, hout x (by rw [abs_of_nonpos (by linarith)]; linarith)]
    simp only [foldCubic]
    nlinarith [mul_le_mul_of_nonpos_left (show x * x ≥ 36 by nlinarith) (show x ≤ 0 by linarith)]
  have hhigh : ∀ x, 6 ≤ x → 0 < G x := fun x hx =>
      (bentGap_sign hg).1 (h.gap_pos x (by linarith)) <| by
    rw [hraw, hout x (le_trans hx (le_abs_self x))]
    simp only [foldCubic]
    nlinarith [mul_le_mul_of_nonneg_left (show (36 : ℝ) ≤ x * x by nlinarith)
      (show (0 : ℝ) ≤ x by linarith)]
  exact ⟨hin, hlow _ le_rfl, hhigh _ le_rfl, hlow, hhigh, fun x hx => hraw ▸
    deriv_bentGap_of_abs_lt d φ hg hx⟩

include hφ hc hb

/-- The zeros of the left fold are simple unless it touches. -/
theorem gap_simple (hne : c + 2 + b ≠ 0) (hright : c < 2) :
    ∀ x, bentGap d φ ![1, 0, c, b, 0] x = 0 → deriv (bentGap d φ ![1, 0, c, b, 0]) x ≠ 0 := by
  obtain ⟨hin, -, -, hlow, hhigh, hder⟩ := h.gap_fold hφ hc hb
  intro x hx
  have hlt : |x| < 6 := abs_lt.2 ⟨not_le.1 fun e => (hlow x e).ne hx,
    not_le.1 fun e => (hhigh x e).ne' hx⟩
  rw [hin x ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩] at hx
  rw [hder x hlt]
  have hb' : b ∈ Icc (-(2 * δ)) (2 * δ) :=
    ⟨by linarith [(abs_le.1 hb).1, hφ.height_pos], by linarith [(abs_le.1 hb).2, hφ.height_pos]⟩
  refine hφ.deriv_ne_zero hb' (fun e => ?_) fun e => ?_
  · rw [e, hφ.apply_left] at hx
    exact hne hx
  · rw [e, hφ.apply_of_nonneg zero_le_one] at hx
    norm_num [foldCubic] at hx
    linarith

/-- **Below zero at the left fold** the difference has one zero, right of the right fold. -/
theorem gap_one (hne : c + 2 + b < 0) :
    ∃! x, bentGap d φ ![1, 0, c, b, 0] x = 0 ∧ x ∈ Icc (1 : ℝ) 6 ∧
      ∀ z, bentGap d φ ![1, 0, c, b, 0] z = 0 → z = x := by
  obtain ⟨hin, -, h6, hlow, hhigh, -⟩ := h.gap_fold hφ hc hb
  have hb' : b ∈ Icc (-(2 * δ)) (2 * δ) :=
    ⟨by linarith [(abs_le.1 hb).1, hφ.height_pos], by linarith [(abs_le.1 hb).2, hφ.height_pos]⟩
  have hneg : ∀ x ≤ 1, bentGap d φ ![1, 0, c, b, 0] x < 0 := fun x hx => by
    by_cases e : x ≤ -6
    · exact hlow x e
    rw [hin x ⟨(not_le.1 e).le, by linarith⟩]
    exact lt_of_le_of_lt (hφ.le_apply_left hb' hx) hne
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 6)
    (f := bentGap d φ ![1, 0, c, b, 0])
    ((contDiff_bentGap h.smooth_gap hφ.smooth).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hneg 1 le_rfl, h6⟩)
  have huniq : ∀ z, bentGap d φ ![1, 0, c, b, 0] z = 0 → z = x := fun z hz => by
    have hz1 : z ∈ Icc (1 : ℝ) 6 :=
      ⟨(not_le.1 fun e => (hneg z e).ne hz).le, (not_le.1 fun e => (hhigh z e).ne' hz).le⟩
    rw [hin z ⟨by linarith [hz1.1], hz1.2⟩] at hz
    rw [hin x ⟨by linarith [hx.1], hx.2.le⟩] at hx0
    exact (hφ.strictMonoOn_right hb').injOn hz1.1 hx.1.le (hz.trans hx0.symm)
  exact ⟨x, ⟨hx0, Ioo_subset_Icc_self hx, huniq⟩, fun y hy => huniq y hy.1⟩

/-- **Above zero at the left fold** it has one in each of three intervals. -/
theorem gap_three (hne : 0 < c + 2 + b) (hright : c < 2) :
    ∀ u v : ℝ, (u = -6 ∧ v = -1) ∨ (u = -1 ∧ v = 1) ∨ (u = 1 ∧ v = 6) →
      ∃ x ∈ Ioo u v, ∀ z ∈ Icc u v, bentGap d φ ![1, 0, c, b, 0] z = 0 ↔ z = x := by
  obtain ⟨hin, hm6, h6, -, -, -⟩ := h.gap_fold hφ hc hb
  have hb' : b ∈ Icc (-(2 * δ)) (2 * δ) :=
    ⟨by linarith [(abs_le.1 hb).1, hφ.height_pos], by linarith [(abs_le.1 hb).2, hφ.height_pos]⟩
  set G := bentGap d φ ![1, 0, c, b, 0]
  have hc' : Continuous G := (contDiff_bentGap h.smooth_gap hφ.smooth).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hl : 0 < G (-1) := by rw [hin _ (by norm_num), hφ.apply_left]; exact hne
  have hr : G 1 < 0 := by
    rw [hin _ (by norm_num), hφ.apply_of_nonneg zero_le_one]
    norm_num [foldCubic]
    linarith
  intro u v huv
  obtain ⟨hsub, hinj, x, hx, hx0⟩ : Icc u v ⊆ Icc (-6 : ℝ) 6 ∧
      InjOn (bentCubic φ c b) (Icc u v) ∧ ∃ x ∈ Ioo u v, G x = 0 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Icc_subset_Icc le_rfl (by norm_num),
        (hφ.strictMonoOn_left hb').injOn.mono Icc_subset_Iic_self,
        intermediate_value_Ioo (by norm_num) hc'.continuousOn ⟨hm6, hl⟩⟩
    · exact ⟨Icc_subset_Icc (by norm_num) (by norm_num), (hφ.strictAntiOn_middle hb').injOn,
        intermediate_value_Ioo' (by norm_num) hc'.continuousOn ⟨hr, hl⟩⟩
    · exact ⟨Icc_subset_Icc (by norm_num) le_rfl,
        (hφ.strictMonoOn_right hb').injOn.mono Icc_subset_Ici_self,
        intermediate_value_Ioo (by norm_num) hc'.continuousOn ⟨hr, h6⟩⟩
  refine ⟨x, hx, fun z hz => ⟨fun hz0 => ?_, fun e => e ▸ hx0⟩⟩
  have hxm := Ioo_subset_Icc_self hx
  rw [hin z (hsub hz)] at hz0
  rw [hin x (hsub hxm)] at hx0
  exact hinj hz hxm (hz0.trans hx0.symm)

end IsBendFrame

end FloerLinks.Sweep

end
