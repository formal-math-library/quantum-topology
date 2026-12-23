/-
Smooth reparametrisations of the line which commute with the translation by `1` and are
prescribed on an interval.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic reparametrisations with a prescribed piece

A closed curve, or a closed band, is parametrised by the line modulo `1`.  Its changes of
parameter are the smooth functions `ρ` with positive derivative and `ρ (x + 1) = ρ x + 1`.  This
file constructs such a change of parameter which is a given increasing function on a given
interval shorter than a period and the identity on the rest of the period.

## Main results

* `SmoothReparam.exists_contDiff_eq_on_Icc`: an increasing germ along `[a, b]` is extended to a
  smooth function with positive derivative which is the identity outside a given interval
  `(c, d)` containing `[a, b]` and its image.
* `SmoothReparam.exists_periodic_of_eq_id`: a function with positive derivative which is the
  identity outside an interval shorter than `1` is made to commute with the translation by `1`.
* `SmoothReparam.exists_periodic_eq_on_Icc`: the periodic change of parameter with a prescribed
  piece.
* `SmoothReparam.apply_add_intCast`, `SmoothReparam.surjective_of_add_one`: a continuous map
  which commutes with the translation by `1` commutes with all integer translations and is onto.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SmoothReparam

/-- A map of the line which commutes with the translation by `1` commutes with the translation
by every integer. -/
theorem apply_add_intCast {ρ : ℝ → ℝ} (hper : ∀ x, ρ (x + 1) = ρ x + 1) (x : ℝ) (k : ℤ) :
    ρ (x + k) = ρ x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hper, ih]
    ring
  | pred i ih =>
    have h := hper (x + (-(i : ℝ) - 1))
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -(i : ℝ) by ring] at h
    push_cast at ih ⊢
    linarith

/-- A continuous map of the line which commutes with the translation by `1` is onto. -/
theorem surjective_of_add_one {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hper : ∀ x, ρ (x + 1) = ρ x + 1) :
    Function.Surjective ρ := by
  intro y
  set k : ℤ := ⌊y - ρ 0⌋ with hk
  have h1 : ρ (k : ℝ) = ρ 0 + k := by
    have := apply_add_intCast hper 0 k
    rwa [zero_add] at this
  have h2 : ρ ((k : ℝ) + 1) = ρ 0 + k + 1 := by rw [hper, h1]
  have h3 : (k : ℝ) ≤ y - ρ 0 := Int.floor_le _
  have h4 : y - ρ 0 < k + 1 := Int.lt_floor_add_one _
  have hmem : y ∈ Icc (ρ (k : ℝ)) (ρ ((k : ℝ) + 1)) := ⟨by linarith, by linarith⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : (k : ℝ) ≤ k + 1) hρ.continuousOn hmem
  exact ⟨x, hx⟩

/-- The derivative of `x ↦ -f (-x)` at `x` is the derivative of `f` at `-x`. -/
theorem deriv_neg_comp_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun x => -f (-x)) x = deriv f (-x) := by
  have h1 : HasDerivAt (fun x => f (-x)) (deriv f (-x) * -1) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun x => -f (-x)) (-(deriv f (-x) * -1)) x := h1.neg
  rw [h2.deriv]
  ring

/-- **Extension to the right.**  Let `φ` be smooth with positive derivative at `b`, and let
`d > b` with `φ b < d`.  Then some smooth function agrees with `φ` on `(-∞, b]`, has positive
derivative on `[b, ∞)` and is the identity from some point `d' < d` on. -/
theorem exists_contDiff_eq_id_right {φ : ℝ → ℝ} {b d : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : 0 < deriv φ b) (hbd : b < d) (hφd : φ b < d) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, x ≤ b → σ x = φ x) ∧ (∀ x, b ≤ x → 0 < deriv σ x) ∧
      ∃ d', b < d' ∧ d' < d ∧ ∀ x, d' ≤ x → σ x = x := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  -- a right neighbourhood `[b, e]` of `b` on which `φ' > 0` and `φ < d`, with `e < d`
  have hev : ∀ᶠ x in 𝓝 b, 0 < deriv φ x ∧ φ x < d ∧ x < d :=
    (hcd.continuousAt.eventually (lt_mem_nhds hb)).and
      ((hφ.continuous.continuousAt.eventually (gt_mem_nhds hφd)).and (gt_mem_nhds hbd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = b + ε / 2 := ⟨_, rfl⟩
  have hbe : b < e := by linarith
  have hnear : ∀ x ∈ Icc b e, 0 < deriv φ x ∧ φ x < d ∧ x < d := fun x hx => by
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hed : e < d := (hnear e ⟨hbe.le, le_rfl⟩).2.2
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = φ e := ⟨_, rfl⟩
  have hCd : C < d := hC ▸ (hnear e ⟨hbe.le, le_rfl⟩).2.1
  have hmono : MonotoneOn φ (Icc b e) :=
    (strictMonoOn_of_deriv_pos (convex_Icc b e) hφ.continuous.continuousOn fun x hx =>
      (hnear x (interior_subset hx)).1).monotoneOn
  have hle : ∀ x ∈ Icc b e, φ x ≤ C := fun x hx =>
    hC ▸ hmono hx (right_mem_Icc.2 hbe.le) hx.2
  -- the two points between which the small slope is changed into the slope `1`
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, x₂ = (max C e + d) / 2 := ⟨_, rfl⟩
  have hmd : max C e < d := max_lt hCd hed
  have hCx₂ : C < x₂ := by linarith [le_max_left C e]
  have hex₂ : e < x₂ := by linarith [le_max_right C e]
  have hx₂d : x₂ < d := by linarith
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = (e + x₂) / 2 := ⟨_, rfl⟩
  have hex₁ : e < x₁ := by linarith
  have hx₁₂ : x₁ < x₂ := by linarith
  -- the small slope
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (x₂ - C) / (2 * (x₁ - b)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]
    exact div_pos (by linarith) (by linarith)
  have hηx : η * (x₁ - b) = (x₂ - C) / 2 := by
    have hne : x₁ - b ≠ 0 := by linarith
    rw [hη]
    field_simp
  obtain ⟨R, hR, hRpos, hRl, hRr⟩ := exists_contDiff_deriv_pos_eq_affine (a := x₁) (b := x₂)
    (α₀ := η) (β₀ := C - η * b) (α₁ := 1) (β₁ := 0) hx₁₂ hηpos one_pos (by linarith)
  -- the first transition, from `φ` to the affine function of slope `η`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun x => φ x + step b e x * (η * x + (C - η * b) - φ x) :=
    ⟨_, rfl⟩
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    have e1 : ContDiff ℝ ∞ (step b e) := contDiff_step _ _
    rw [hψ]
    fun_prop
  have hψl : ∀ x, x ≤ b → ψ x = φ x := fun x hx => by
    rw [hψ]
    simp only [step_of_le hbe hx, zero_mul, add_zero]
  have hψr : ∀ x, e ≤ x → ψ x = η * x + (C - η * b) := fun x hx => by
    rw [hψ]
    simp only [step_of_ge hbe hx, one_mul]
    ring
  have hψd : ∀ x, b ≤ x → 0 < deriv ψ x := fun x hx => by
    have hd : HasDerivAt ψ (deriv φ x + (deriv (step b e) x * (η * x + (C - η * b) - φ x) +
        step b e x * (η - deriv φ x))) x := by
      have d1 : HasDerivAt (step b e) (deriv (step b e) x) x := hasDerivAt_step _ _ _
      have d2 : HasDerivAt φ (deriv φ x) x := (hdiff x).hasDerivAt
      have d3 : HasDerivAt (fun x : ℝ => η * x + (C - η * b)) η x := by
        simpa using ((hasDerivAt_id x).const_mul η).add_const (C - η * b)
      rw [hψ]
      exact d2.add (d1.mul (d3.sub d2))
    rw [hd.deriv]
    rcases le_or_gt e x with hxe | hxe
    · rw [deriv_step_of_ge hbe hxe, step_of_ge hbe hxe]
      linarith
    · have h1 : 0 < deriv φ x := (hnear x ⟨hx, hxe.le⟩).1
      have h2 : 0 ≤ η * x + (C - η * b) - φ x := by
        have := hle x ⟨hx, hxe.le⟩
        have : 0 ≤ η * (x - b) := mul_nonneg hηpos.le (by linarith)
        linarith
      have h3 : 0 ≤ deriv (step b e) x * (η * x + (C - η * b) - φ x) :=
        mul_nonneg (deriv_step_nonneg hbe x) h2
      have h4 : 0 ≤ step b e x := step_nonneg _ _ _
      have h5 : step b e x ≤ 1 := step_le_one _ _ _
      have h6 : 0 < (1 - step b e x) * deriv φ x + step b e x * η := by
        rcases le_or_gt (step b e x) (1 / 2) with h | h
        · have : 0 < (1 - step b e x) * deriv φ x := mul_pos (by linarith) h1
          have : 0 ≤ step b e x * η := mul_nonneg h4 hηpos.le
          linarith
        · have : 0 ≤ (1 - step b e x) * deriv φ x := mul_nonneg (by linarith) h1.le
          have : 0 < step b e x * η := mul_pos (by linarith) hηpos
          linarith
      nlinarith
  -- the second transition: `ψ` and `R` agree on `[e, x₁]`
  have hψR : ∀ x, e ≤ x → x ≤ x₁ → ψ x = R x := fun x h1 h2 => by
    rw [hψr x h1, hRl x h2]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun x => ψ x + step e x₁ x * (R x - ψ x) := ⟨_, rfl⟩
  have hσψ : ∀ x, x ≤ x₁ → σ x = ψ x := fun x hx => by
    rw [hσ]
    rcases le_or_gt x e with h | h
    · simp only [step_of_le hex₁ h, zero_mul, add_zero]
    · simp only [hψR x h.le hx, sub_self, mul_zero, add_zero]
  have hσR : ∀ x, e ≤ x → σ x = R x := fun x hx => by
    rw [hσ]
    rcases le_or_gt x₁ x with h | h
    · simp only [step_of_ge hex₁ h, one_mul]
      ring
    · simp only [hψR x hx h.le, sub_self, mul_zero, add_zero]
  refine ⟨σ, ?_, fun x hx => ?_, fun x hx => ?_, x₂, by linarith, hx₂d, fun x hx => ?_⟩
  · have e1 : ContDiff ℝ ∞ (step e x₁) := contDiff_step _ _
    rw [hσ]
    fun_prop
  · rw [hσψ x (by linarith), hψl x hx]
  · rcases lt_or_ge x x₁ with h | h
    · have hev : σ =ᶠ[𝓝 x] ψ := by
        filter_upwards [Iio_mem_nhds h] with y hy using hσψ y (le_of_lt hy)
      rw [hev.deriv_eq]
      exact hψd x hx
    · have hev : σ =ᶠ[𝓝 x] R := by
        filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le hex₁ h)] with y hy using hσR y (le_of_lt hy)
      rw [hev.deriv_eq]
      exact hRpos x
  · rw [hσR x (by linarith), hRr x hx]
    ring

/-- **Extension to the left.**  Let `φ` be smooth with positive derivative at `a`, and let
`c < a` with `c < φ a`.  Then some smooth function agrees with `φ` on `[a, ∞)`, has positive
derivative on `(-∞, a]` and is the identity up to some point `c' > c`. -/
theorem exists_contDiff_eq_id_left {φ : ℝ → ℝ} {a c : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ha : 0 < deriv φ a) (hca : c < a) (hcφ : c < φ a) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, a ≤ x → σ x = φ x) ∧ (∀ x, x ≤ a → 0 < deriv σ x) ∧
      ∃ c', c < c' ∧ c' < a ∧ ∀ x, x ≤ c' → σ x = x := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ' : ContDiff ℝ ∞ fun x => -φ (-x) := (hφ.comp contDiff_neg).neg
  obtain ⟨τ, hτ, hτ1, hτ2, d', hd'1, hd'2, hτ3⟩ := exists_contDiff_eq_id_right (b := -a) (d := -c)
    hφ' (by rw [deriv_neg_comp_neg hdiff, neg_neg]; exact ha) (by linarith)
    (by rw [neg_neg]; linarith)
  refine ⟨fun x => -τ (-x), (hτ.comp contDiff_neg).neg, fun x hx => ?_, fun x hx => ?_, -d',
    by linarith, by linarith, fun x hx => ?_⟩
  · beta_reduce
    rw [hτ1 (-x) (by linarith), neg_neg, neg_neg]
  · rw [deriv_neg_comp_neg (hτ.differentiable (by simp))]
    exact hτ2 (-x) (by linarith)
  · beta_reduce
    rw [hτ3 (-x) (by linarith), neg_neg]

/-- **An increasing piece extended by the identity.**  Let `φ` be smooth with positive derivative
on `[a, b]`, and let the interval `(c, d)` contain `[a, b]` and its image `[φ a, φ b]`.  Then some
smooth function with everywhere positive derivative agrees with `φ` on `[a, b]` and is the
identity on `(-∞, c']` and on `[d', ∞)` for some `c < c'` and `d' < d`. -/
theorem exists_contDiff_eq_on_Icc {φ : ℝ → ℝ} {a b c d : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hder : ∀ x ∈ Icc a b, 0 < deriv φ x) (hca : c < a) (hab : a ≤ b) (hbd : b < d)
    (hcφ : c < φ a) (hφd : φ b < d) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, 0 < deriv σ x) ∧ (∀ x ∈ Icc a b, σ x = φ x) ∧
      ∃ c' d', c < c' ∧ d' < d ∧ (∀ x, x ≤ c' → σ x = x) ∧ ∀ x, d' ≤ x → σ x = x := by
  obtain ⟨σ₁, h1, h1φ, h1pos, d', hbd', hd', h1id⟩ :=
    exists_contDiff_eq_id_right hφ (hder b ⟨hab, le_rfl⟩) hbd hφd
  have ha1 : 0 < deriv σ₁ a := by
    rcases hab.eq_or_lt with h | h
    · rw [h]
      exact h1pos b le_rfl
    · have hev : σ₁ =ᶠ[𝓝 a] φ := by
        filter_upwards [Iio_mem_nhds h] with x hx using h1φ x (le_of_lt hx)
      rw [hev.deriv_eq]
      exact hder a ⟨le_rfl, hab⟩
  obtain ⟨σ₂, h2, h2σ, h2pos, c', hc', hc'a, h2id⟩ :=
    exists_contDiff_eq_id_left h1 ha1 hca (by rw [h1φ a hab]; exact hcφ)
  refine ⟨σ₂, h2, fun x => ?_, fun x hx => by rw [h2σ x hx.1, h1φ x hx.2], c', d', hc', hd', h2id,
    fun x hx => by rw [h2σ x (by linarith), h1id x hx]⟩
  rcases le_or_gt x a with hxa | hxa
  · exact h2pos x hxa
  · have e1 : σ₂ =ᶠ[𝓝 x] σ₁ := by
      filter_upwards [Ioi_mem_nhds hxa] with y hy using h2σ y (le_of_lt hy)
    rw [e1.deriv_eq]
    rcases lt_or_ge x b with hxb | hxb
    · have e2 : σ₁ =ᶠ[𝓝 x] φ := by
        filter_upwards [Iio_mem_nhds hxb] with y hy using h1φ y (le_of_lt hy)
      rw [e2.deriv_eq]
      exact hder x ⟨hxa.le, hxb.le⟩
    · exact h1pos x hxb

/-- **Making a reparametrisation periodic.**  Let `σ` be smooth with positive derivative, and the
identity on `(-∞, c']` and on `[d', ∞)`, where `c < c'` and `d' < c + 1`.  Then some smooth `ρ`
with positive derivative commutes with the translation by `1` and agrees with `σ` on the period
`[c, c + 1]`. -/
theorem exists_periodic_of_eq_id {σ : ℝ → ℝ} {c c' d' : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ x, 0 < deriv σ x) (hc : c < c') (hd : d' < c + 1) (hl : ∀ x, x ≤ c' → σ x = x)
    (hr : ∀ x, d' ≤ x → σ x = x) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      ∀ x ∈ Icc c (c + 1), ρ x = σ x := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun x => σ (x - ⌊x - c⌋) + ⌊x - c⌋ := ⟨_, rfl⟩
  -- near every point `ρ` is a translate of `σ`
  have hloc : ∀ x₀ : ℝ, ρ =ᶠ[𝓝 x₀] fun x => σ (x - ⌊x₀ - c⌋) + ⌊x₀ - c⌋ := by
    intro x₀
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (c' - c) (c + 1 - d') := ⟨_, rfl⟩
    have hδpos : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ c' - c := hδ ▸ min_le_left _ _
    have hδ2 : δ ≤ c + 1 - d' := hδ ▸ min_le_right _ _
    have h0 : (⌊x₀ - c⌋ : ℝ) ≤ x₀ - c := Int.floor_le _
    have h0' : x₀ - c < ⌊x₀ - c⌋ + 1 := Int.lt_floor_add_one _
    filter_upwards [Metric.ball_mem_nhds x₀ hδpos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have h1 : (⌊x - c⌋ : ℝ) ≤ x - c := Int.floor_le _
    have h1' : x - c < ⌊x - c⌋ + 1 := Int.lt_floor_add_one _
    rw [hρ]
    beta_reduce
    rcases lt_trichotomy ⌊x - c⌋ ⌊x₀ - c⌋ with hj | hj | hj
    · have hj' : (⌊x - c⌋ : ℝ) + 1 ≤ ⌊x₀ - c⌋ := by exact_mod_cast Int.add_one_le_iff.2 hj
      rw [hr (x - ⌊x - c⌋) (by linarith), hl (x - ⌊x₀ - c⌋) (by linarith)]
      ring
    · rw [hj]
    · have hj' : (⌊x₀ - c⌋ : ℝ) + 1 ≤ ⌊x - c⌋ := by exact_mod_cast Int.add_one_le_iff.2 hj
      rw [hl (x - ⌊x - c⌋) (by linarith), hr (x - ⌊x₀ - c⌋) (by linarith)]
      ring
  refine ⟨ρ, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x₀
    have h : ContDiff ℝ ∞ fun x => σ (x - ⌊x₀ - c⌋) + ⌊x₀ - c⌋ := by fun_prop
    exact h.contDiffAt.congr_of_eventuallyEq (hloc x₀)
  · rw [(hloc x).deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact hpos _
  · rw [hρ]
    beta_reduce
    rw [show x + 1 - c = x - c + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show x + 1 - (⌊x - c⌋ + 1 : ℝ) = x - ⌊x - c⌋ by ring]
    ring
  · rw [hρ]
    beta_reduce
    rcases hx.2.eq_or_lt with h | h
    · have hf : ⌊x - c⌋ = 1 := by
        rw [h, add_sub_cancel_left]
        exact Int.floor_one
      rw [hf, h, hr (c + 1) (by linarith), Int.cast_one, add_sub_cancel_right, hl c hc.le]
    · have hf : ⌊x - c⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith⟩
      rw [hf, Int.cast_zero, sub_zero, add_zero]

/-- **A periodic change of parameter with a prescribed piece.**  Let `φ` be smooth with positive
derivative on `[a, b]`, and let the interval `(c, d)`, of length at most `1`, contain `[a, b]`
and its image `[φ a, φ b]`.  Then there is a smooth `ρ` with everywhere positive derivative and
`ρ (x + 1) = ρ x + 1` which agrees with `φ` on `[a, b]` and is the identity on the rest
`[d, c + 1]` of the period. -/
theorem exists_periodic_eq_on_Icc {φ : ℝ → ℝ} {a b c d : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hder : ∀ x ∈ Icc a b, 0 < deriv φ x) (hca : c < a) (hab : a ≤ b) (hbd : b < d)
    (hdc : d ≤ c + 1) (hcφ : c < φ a) (hφd : φ b < d) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      (∀ x ∈ Icc a b, ρ x = φ x) ∧ ∀ x ∈ Icc d (c + 1), ρ x = x := by
  obtain ⟨σ, hσ, hσpos, hσφ, c', d', hc', hd', hσl, hσr⟩ :=
    exists_contDiff_eq_on_Icc hφ hder hca hab hbd hcφ hφd
  obtain ⟨ρ, hρ, hρpos, hρper, hρσ⟩ :=
    exists_periodic_of_eq_id hσ hσpos hc' (by linarith) hσl hσr
  refine ⟨ρ, hρ, hρpos, hρper, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hρσ x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hσφ x hx]
  · rw [hρσ x ⟨by linarith [hx.1], hx.2⟩, hσr x (by linarith [hx.1])]

end SmoothReparam
