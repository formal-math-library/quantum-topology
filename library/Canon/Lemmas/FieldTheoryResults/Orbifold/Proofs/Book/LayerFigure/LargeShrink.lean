/-
Curves shrunk exponentially along a profile, for a large rate.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shrinking at a large rate

A function `Y` multiplied by `exp (L * p)` has the slope `exp (L * p) * (Y' + L * (p' * Y))`.  For
a large rate `L` the sign of this slope is that of `Y` where the profile moves, a simple zero of
`Y` gives one nondegenerate turn, and of two points with one height on curves shrunk in this way
the order across is that of the directions of the curves at one value of the profile.

## Main results

* `FieldTheoryResults.Orbifold.eventually_pos_add`: signs for a large rate.
* `FieldTheoryResults.Orbifold.eventually_turn`: the one turn.
* `FieldTheoryResults.Orbifold.eventually_beyond`: the order across.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A sum is positive for a large rate where the second term is, and elsewhere the first. -/
theorem eventually_pos_add {α : Type*} [TopologicalSpace α] {K : Set α} {A B : α → ℝ}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hB : ContinuousOn B K) (hB0 : ∀ x ∈ K, 0 ≤ B x)
    (hA0 : ∀ x ∈ K, B x = 0 → 0 < A x) : ∀ᶠ L in atTop, ∀ x ∈ K, 0 < A x + L * B x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun L x hx => hx.elim
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne
    (show ContinuousOn (fun x => max (-A x) 0) K from
      continuous_max.comp_continuousOn (hA.neg.prodMk continuousOn_const))
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne
    (show ContinuousOn (fun x => max (A x) 0 + B x) K from
      (continuous_max.comp_continuousOn (hA.prodMk continuousOn_const)).add hB)
  have hm : 0 < max (A z) 0 + B z := by
    rcases (hB0 z hz).eq_or_lt with h | h
    · linarith [le_max_left (A z) 0, hA0 z hz h.symm]
    · linarith [le_max_right (A z) 0]
  filter_upwards [eventually_gt_atTop (max (-A x₀) 0 / (max (A z) 0 + B z)),
    eventually_ge_atTop (0 : ℝ)] with L hL hL0 x hx
  rcases le_or_gt (A x) 0 with h | h
  · have h₁ : max (A z) 0 + B z ≤ B x := by
      have := hmin hx
      simp only [Set.mem_ofPred_eq, max_eq_right h] at this
      linarith
    have h₂ : -A x ≤ max (-A x₀) 0 := le_trans (le_max_left _ _) (hmax hx)
    rw [div_lt_iff₀ hm] at hL
    nlinarith [mul_le_mul_of_nonneg_left h₁ hL0]
  · exact lt_add_of_pos_of_le h (mul_nonneg hL0 (hB0 x hx))

/-- **One turn for a large rate**: past any point before the simple zero of `Y`. -/
theorem eventually_turn {p Y : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hY : ContDiff ℝ ∞ Y)
    (hmono : Monotone p) {a b c₀ c₁ : ℝ} (hac : a < c₀) (hcb : c₀ ≤ b) (hc₁ : c₁ < c₀)
    (hp₀ : 0 < deriv p c₀) (hY₀ : Y c₀ = 0) (hY₁ : deriv Y c₀ < 0)
    (hleft : ∀ x ∈ Ico a c₀, 0 < Y x ∧ (deriv p x = 0 → 0 < deriv Y x))
    (hright : ∀ x ∈ Ioc c₀ b, Y x < 0 ∧ (deriv p x = 0 → deriv Y x < 0)) :
    ∀ᶠ L : ℝ in atTop, ∃ T ∈ Ioo (max a c₁) c₀,
      (∀ x ∈ Ico a T, 0 < deriv Y x + L * (deriv p x * Y x)) ∧
      (∀ x ∈ Ioc T b, deriv Y x + L * (deriv p x * Y x) < 0) ∧
      deriv Y T + L * (deriv p T * Y T) = 0 ∧
      deriv (fun x => deriv Y x + L * (deriv p x * Y x)) T < 0 := by
  have hdY : ContDiff ℝ ∞ (deriv Y) := (contDiff_infty_iff_deriv.1 hY).2
  have hdp : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.1 hp).2
  have hB : ContDiff ℝ ∞ fun x => deriv p x * Y x := hdp.mul hY
  have hd0 : deriv (fun x => deriv p x * Y x) c₀ < 0 := by
    rw [deriv_fun_mul (hdp.differentiable (by simp) _) (hY.differentiable (by simp) _), hY₀,
      mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hp₀ hY₁
  -- an interval before the zero on which the second term decreases
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_infty_iff_deriv.1 hB).2.continuous.continuousAt).eventually_lt_const hd0)
  set d := max (max a c₁) (c₀ - ε / 2) with hd
  have hdc : d < c₀ := max_lt (max_lt hac hc₁) (by linarith)
  have had : a ≤ d := (le_max_left a c₁).trans (le_max_left _ _)
  have hneg : ∀ x ∈ Icc d c₀, deriv (fun x => deriv p x * Y x) x < 0 := fun x hx => hball (by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx.2)]
    linarith [hx.1, le_max_right (max a c₁) (c₀ - ε / 2)])
  have e₁ := eventually_pos_add (isCompact_Icc (a := a) (b := d)) hdY.continuous.continuousOn
    hB.continuous.continuousOn
    (fun x hx => mul_nonneg hmono.deriv_nonneg (hleft x ⟨hx.1, hx.2.trans_lt hdc⟩).1.le)
    fun x hx h0 => (hleft x ⟨hx.1, hx.2.trans_lt hdc⟩).2
      ((mul_eq_zero.1 h0).resolve_right (hleft x ⟨hx.1, hx.2.trans_lt hdc⟩).1.ne')
  have e₂ := eventually_pos_add (isCompact_Icc (a := c₀) (b := b))
    hdY.continuous.neg.continuousOn hB.continuous.neg.continuousOn
    (fun x hx => by
      rcases hx.1.eq_or_lt with rfl | h
      · simp [hY₀]
      · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hmono.deriv_nonneg
          (hright x ⟨h, hx.2⟩).1.le))
    fun x hx h0 => by
      rcases hx.1.eq_or_lt with rfl | h
      · exact neg_pos.2 hY₁
      · exact neg_pos.2 ((hright x ⟨h, hx.2⟩).2
          ((mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_right (hright x ⟨h, hx.2⟩).1.ne))
  have hB' : ∀ x ∈ Icc d c₀, (0 : ℝ) < -deriv (fun x => deriv p x * Y x) x :=
    fun x hx => neg_pos.2 (hneg x hx)
  have e₃ := eventually_pos_add (isCompact_Icc (a := d) (b := c₀))
    (contDiff_infty_iff_deriv.1 hdY).2.continuous.neg.continuousOn
    (contDiff_infty_iff_deriv.1 hB).2.continuous.neg.continuousOn (fun x hx => (hB' x hx).le)
    fun x hx h0 => absurd h0 (hB' x hx).ne'
  filter_upwards [e₁, e₂, e₃] with L h₁ h₂ h₃
  set G := fun x => deriv Y x + L * (deriv p x * Y x) with hG
  have hGd : ∀ x, HasDerivAt G (deriv (deriv Y) x + L * deriv (fun x => deriv p x * Y x) x) x :=
    fun x => ((hdY.differentiable (by simp) x).hasDerivAt).add
      (((hB.differentiable (by simp) x).hasDerivAt).const_mul L)
  have hlt : ∀ x ∈ Icc d c₀, deriv G x < 0 := fun x hx => by
    rw [(hGd x).deriv]
    have := h₃ x hx
    simp only [Pi.neg_apply] at this
    linarith
  have hanti : StrictAntiOn G (Icc d c₀) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (hGd x).continuousAt.continuousWithinAt) fun x hx => hlt x (interior_subset hx)
  have hG₀ : G c₀ < 0 := by
    have := h₂ c₀ (left_mem_Icc.2 hcb)
    simp only [Pi.neg_apply] at this
    simp only [hG]
    linarith
  obtain ⟨T, hT, hT0⟩ := intermediate_value_Ioo' hdc.le
    (fun x _ => (hGd x).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo (G c₀) (G d) from ⟨hG₀, h₁ d (right_mem_Icc.2 had)⟩)
  refine ⟨T, ⟨(le_max_left _ _).trans_lt hT.1, hT.2⟩, fun x hx => ?_, fun x hx => ?_, hT0,
    hlt T (Ioo_subset_Icc_self hT)⟩
  · rcases le_total x d with h | h
    · exact h₁ x ⟨hx.1, h⟩
    · exact hT0 ▸ hanti ⟨h, hx.2.le.trans hT.2.le⟩ (Ioo_subset_Icc_self hT) hx.2
  · rcases le_total c₀ x with h | h
    · have := h₂ x ⟨h, hx.2⟩
      simp only [Pi.neg_apply] at this
      linarith
    · exact hT0 ▸ hanti (Ioo_subset_Icc_self hT) ⟨hT.1.le.trans hx.1.le, h⟩ hx.1

/-- **The order across for a large rate**: of two points at one height on the curves
`exp (L * p) • u` and `exp (L * p') • u'` the first is the farther one, if this holds for the
directions at one value of the profiles and a level direction of either curve points its way. -/
theorem eventually_beyond {I I' : Set ℝ} (hI : IsCompact I) (hI' : IsCompact I')
    {p p' : ℝ → ℝ} {u u' : ℝ → ℝ × ℝ} (hp : Continuous p) (hp' : Continuous p')
    (hu : Continuous u) (hu' : Continuous u')
    (same : ∀ ζ ∈ I, ∀ ζ' ∈ I', p ζ = p' ζ' → ∀ a ∈ Ioo (0 : ℝ) 1,
      a * (u ζ).2 = (1 - a) * (u' ζ').2 → (1 - a) * (u' ζ').1 < a * (u ζ).1)
    (zero : ∀ ζ ∈ I, (u ζ).2 = 0 → 0 < (u ζ).1)
    (zero' : ∀ ζ' ∈ I', (u' ζ').2 = 0 → (u' ζ').1 < 0) :
    ∀ᶠ L in atTop, ∀ ζ ∈ I, ∀ ζ' ∈ I',
      Real.exp (L * p ζ) * (u ζ).2 = Real.exp (L * p' ζ') * (u' ζ').2 →
        Real.exp (L * p' ζ') * (u' ζ').1 < Real.exp (L * p ζ) * (u ζ).1 := by
  set Ω : Set (ℝ × ℝ × ℝ) := I ×ˢ (I' ×ˢ Icc (0 : ℝ) 1) ∩
    {q | q.2.2 * (u q.1).2 = (1 - q.2.2) * (u' q.2.1).2 ∧
      q.2.2 * (u q.1).1 ≤ (1 - q.2.2) * (u' q.2.1).1} with hΩdef
  have hΩ : IsCompact Ω := (hI.prod (hI'.prod isCompact_Icc)).inter_right
    (IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_le (by fun_prop) (by fun_prop)))
  -- on this set the profiles differ and neither weight vanishes
  have hpos : ∀ q ∈ Ω, 0 < |p q.1 - p' q.2.1| * (q.2.2 * (1 - q.2.2)) := by
    rintro ⟨ζ, ζ', a⟩ ⟨⟨hζ, hζ', ha₀, ha₁⟩, e, hle⟩
    simp only at e hle ⊢
    rcases ha₀.eq_or_lt with rfl | ha₀
    · simp only [zero_mul, sub_zero, one_mul] at e hle
      linarith [zero' ζ' hζ' e.symm]
    rcases ha₁.eq_or_lt with rfl | ha₁
    · simp only [one_mul, sub_self, zero_mul] at e hle
      linarith [zero ζ hζ e]
    refine mul_pos (abs_pos.2 (sub_ne_zero.2 fun h => ?_)) (mul_pos ha₀ (sub_pos.2 ha₁))
    linarith [same ζ hζ ζ' hζ' h a ⟨ha₀, ha₁⟩ e]
  obtain ⟨m, hm, hmin⟩ : ∃ m, 0 < m ∧ ∀ q ∈ Ω,
      m ≤ |p q.1 - p' q.2.1| * (q.2.2 * (1 - q.2.2)) := by
    rcases Ω.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => absurd hq (h ▸ notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hΩ.exists_isMinOn h
        (show ContinuousOn (fun q : ℝ × ℝ × ℝ => |p q.1 - p' q.2.1| * (q.2.2 * (1 - q.2.2))) Ω
          by fun_prop)
      exact ⟨_, hpos q₀ hq₀, fun q hq => hmin hq⟩
  filter_upwards [eventually_gt_atTop (1 / m), eventually_gt_atTop (0 : ℝ)]
    with L hL hL0 ζ hζ ζ' hζ' e
  by_contra hle
  rw [not_lt] at hle
  set E := Real.exp (L * p ζ)
  set E' := Real.exp (L * p' ζ')
  have hE : 0 < E := Real.exp_pos _
  have hE' : 0 < E' := Real.exp_pos _
  have hs : 0 < E + E' := add_pos hE hE'
  have ha : 1 - E / (E + E') = E' / (E + E') := by field_simp; ring
  have hq : (ζ, ζ', E / (E + E')) ∈ Ω := by
    refine ⟨⟨hζ, hζ', div_nonneg hE.le hs.le, (div_le_one hs).2 (by linarith)⟩, ?_, ?_⟩ <;>
      simp only [ha, div_mul_eq_mul_div]
    · rw [e]
    · exact div_le_div_of_nonneg_right hle hs.le
  have h := hmin _ hq
  simp only [ha] at h
  -- the weights are at most `exp (-L * |p - p'|)`
  have hw : E / (E + E') * (E' / (E + E')) ≤ Real.exp (-(L * |p ζ - p' ζ'|)) := by
    rcases le_total (p ζ) (p' ζ') with hp | hp
    · refine le_trans (mul_le_of_le_one_right (div_nonneg hE.le hs.le)
        ((div_le_one hs).2 (by linarith))) ?_
      rw [abs_of_nonpos (sub_nonpos.2 hp), show -(L * -(p ζ - p' ζ')) = L * p ζ - L * p' ζ' by ring,
        Real.exp_sub]
      exact div_le_div_of_nonneg_left hE.le hE' (le_add_of_nonneg_left hE.le)
    · refine le_trans (mul_le_of_le_one_left (div_nonneg hE'.le hs.le)
        ((div_le_one hs).2 (by linarith))) ?_
      rw [abs_of_nonneg (sub_nonneg.2 hp), show -(L * (p ζ - p' ζ')) = L * p' ζ' - L * p ζ by ring,
        Real.exp_sub]
      exact div_le_div_of_nonneg_left hE'.le hE (le_add_of_nonneg_right hE'.le)
  have hx := Real.add_one_le_exp (L * |p ζ - p' ζ'|)
  have h₁ : |p ζ - p' ζ'| * Real.exp (-(L * |p ζ - p' ζ'|)) ≤ 1 / L := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hL0]
    linarith
  rw [div_lt_iff₀ hm] at hL
  have := (h.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _))).trans h₁
  rw [le_div_iff₀ hL0] at this
  linarith

/-- A vector stays nonzero under a small perturbation. -/
theorem eventually_add_smul_ne_zero {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set α} {A B : α → E} (hK : IsCompact K) (hA : ContinuousOn A K)
    (hB : ContinuousOn B K) (hA0 : ∀ x ∈ K, A x ≠ 0) :
    ∀ᶠ L in atTop, ∀ x ∈ K, ∀ ε ∈ Icc (0 : ℝ) (1 / L), A x + ε • B x ≠ 0 := by
  filter_upwards [eventually_pos_add hK hB.norm.neg hA.norm (fun x _ => norm_nonneg _)
    fun x hx h0 => absurd (norm_eq_zero.1 h0) (hA0 x hx), eventually_gt_atTop (0 : ℝ)]
    with L h hL x hx ε hε h0
  have e : ‖A x‖ = ε * ‖B x‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_of_nonneg hε.1]
  have := h x hx
  simp only [Pi.neg_apply, e] at this
  have h₂ := (le_div_iff₀ hL).1 hε.2
  nlinarith [norm_nonneg (B x)]

end FieldTheoryResults.Orbifold

end
