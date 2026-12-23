/-
A direction across a line which winds, unwound into kinks.
-/
import Canon.Bridge.Proofs.Skein.Marked.KinkCurve
import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Skein.CircleLift

/-!
# Winding directions

A nowhere vanishing plane field along an interval whose first coordinate is positive near the two
ends turns some number of times.  It is rotated, keeping that coordinate positive near the ends,
to a field of exactly that many turns, which are traded for kinks.

## Main results

* `Skein.MarkedBridge.exists_angle`: the angle, normalised at both ends.
* `Skein.MarkedBridge.exists_unwinding`: the whole family.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Real

namespace Skein.MarkedBridge

/-- A smooth function which is `0` up to `l` and from `1 - l`, and `1` between `h` and `1 - h`. -/
def plateau (l h t : ℝ) : ℝ :=
  Real.smoothTransition ((t - l) / (h - l)) * Real.smoothTransition ((1 - t - l) / (h - l))

theorem contDiff_plateau (l h : ℝ) : ContDiff ℝ ∞ (plateau l h) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))

theorem plateau_mem (l h t : ℝ) : plateau l h t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem plateau_eq_zero_iff {l h t : ℝ} (hlh : l < h) :
    plateau l h t = 0 ↔ t ≤ l ∨ 1 - l ≤ t := by
  have e : ∀ x, Real.smoothTransition x = 0 ↔ x ≤ 0 := fun x =>
    ⟨fun hx => not_lt.1 fun h => (Real.smoothTransition.pos_of_pos h).ne' hx,
      Real.smoothTransition.zero_of_nonpos⟩
  rw [plateau, mul_eq_zero, e, e, div_le_iff₀ (sub_pos.2 hlh), div_le_iff₀ (sub_pos.2 hlh)]
  constructor <;> rintro (h1 | h1) <;> [left; right; left; right] <;> linarith

theorem plateau_eq_one {l h t : ℝ} (hlh : l < h) (ht : h ≤ t) (ht' : t ≤ 1 - h) :
    plateau l h t = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  all_goals rw [le_div_iff₀ (sub_pos.2 hlh)]; linarith

/-- A continuous angle on an interval with positive cosine stays in one half turn. -/
theorem exists_int_forall_abs_lt {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b)) (h : ∀ t ∈ Icc a b, 0 < Real.cos (θ t)) :
    ∃ m : ℤ, ∀ t ∈ Icc a b, |θ t - m * (2 * π)| < π / 2 := by
  set m := round (θ a / (2 * π))
  have hc : ∀ t ∈ Icc a b, 0 < Real.cos (θ t - m * (2 * π)) := fun t ht => by
    rw [Real.cos_sub_int_mul_two_pi]
    exact h t ht
  have hne : ∀ t ∈ Icc a b, |θ t - m * (2 * π)| ≠ π / 2 := fun t ht e => by
    have := hc t ht
    rw [← Real.cos_abs, e, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this
  have ha : |θ a - m * (2 * π)| < π / 2 := by
    have hπ : |θ a - m * (2 * π)| ≤ π := by
      rw [show θ a - (m : ℝ) * (2 * π) = (θ a / (2 * π) - m) * (2 * π) by field_simp, abs_mul,
        abs_of_pos Real.two_pi_pos]
      have := mul_le_mul_of_nonneg_right (abs_sub_round (θ a / (2 * π))) Real.two_pi_pos.le
      linarith
    refine lt_of_not_ge fun hge => ?_
    have := hc a (left_mem_Icc.2 hab)
    rw [← Real.cos_abs] at this
    exact this.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos]))
  refine ⟨m, fun t ht => lt_of_not_ge fun hge => ?_⟩
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc ht.1
    ((hθ.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).abs ⟨ha.le, hge⟩
  exact hne x ⟨hx.1, hx.2.trans ht.2⟩ hxe

/-- **The angle of a nowhere vanishing plane field**, normalised where its first coordinate is
positive. -/
theorem exists_angle {N : ℝ → ℂ} (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ l ∨ 1 - l ≤ t → 0 < (N t).re) :
    ∃ (L : ℝ → ℂ) (k : ℤ), ContDiffOn ℝ ∞ L (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = N t) ∧
      (∀ t ∈ Icc (0 : ℝ) l, |(L t).im| < π / 2) ∧
      ∀ t ∈ Icc (1 - l) 1, |(L t).im - k * (2 * π)| < π / 2 := by
  set e : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have he : ∀ t, e t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hee : ∀ t ∈ Icc (0 : ℝ) 1, e t = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hNe : Continuous fun t => N (e t) :=
    hN.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc) he
  have hn : ∀ t, (‖N (e t)‖ : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _ (he t)))
  set u : ℝ → Circle := fun t => ⟨N (e t) / ‖N (e t)‖, by
    simpa [Submonoid.unitSphere] using div_self (norm_ne_zero_iff.2 (h0 _ (he t)))⟩
  have hu : Continuous u := Continuous.subtype_mk
    (hNe.div (Complex.continuous_ofReal.comp hNe.norm) hn) _
  obtain ⟨θ, hθ, hθu⟩ := Canon.exists_continuous_circleExp_lift hu
  have hcos : ∀ t ∈ Icc (0 : ℝ) 1, Real.cos (θ t) = (N t).re / ‖N t‖ := fun t ht => by
    have := congrArg (fun z : Circle => (z : ℂ).re) (hθu t)
    simp only [u, Circle.coe_exp, hee t ht, Complex.div_ofReal_re] at this
    rw [← this, Complex.exp_ofReal_mul_I_re]
  have hcpos : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ l ∨ 1 - l ≤ t → 0 < Real.cos (θ t) := fun t ht h => by
    rw [hcos t ht]
    exact div_pos (hpos t ht h) (norm_pos_iff.2 (h0 t ht))
  obtain ⟨m, hm⟩ := exists_int_forall_abs_lt hl hθ.continuousOn
    fun t ht => hcpos t ⟨ht.1, ht.2.trans hl'⟩ (.inl ht.2)
  obtain ⟨m', hm'⟩ := exists_int_forall_abs_lt (by linarith : 1 - l ≤ 1) hθ.continuousOn
    fun t ht => hcpos t ⟨by linarith [ht.1], ht.2⟩ (.inr ht.1)
  set L : ℝ → ℂ := fun t =>
    (Real.log ‖N (e t)‖ : ℂ) + ((θ t - m * (2 * π) : ℝ) : ℂ) * Complex.I
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = N t := fun t ht => by
    have h1 : Circle.exp (θ t - m * (2 * π)) = u t := by
      rw [Circle.exp_sub, hθu, Circle.exp_int_mul_two_pi, div_one]
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [u, Circle.coe_exp, hee t ht] at h2
    simp only [L, hee t ht, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h0 t ht)), h2]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t ht)))
  have him : ∀ t, (L t).im = θ t - m * (2 * π) := fun t => by simp [L]
  refine ⟨L, m' - m, Canon.contDiffOn_of_exp_eq ?_ hN hL, hL, fun t ht => ?_, fun t ht => ?_⟩
  · exact ((Complex.continuous_ofReal.comp (hNe.norm.log fun t =>
      norm_ne_zero_iff.2 (h0 _ (he t)))).add
        ((Complex.continuous_ofReal.comp (hθ.sub continuous_const)).mul
          continuous_const)).continuousOn
  · rw [him]
    exact hm t ht
  · rw [him]
    push_cast
    convert hm' t ht using 2
    ring

/-- **Unwinding.**  A nowhere vanishing field `N` across the line, with positive first coordinate
near the ends, is deformed, with curves `η`-near the line and fields independent of their
velocities, to curves and fields with independent shadows. -/
theorem exists_unwinding {N : ℝ → ℂ} (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 20) (hη : 0 < η)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 8 * δ ∨ 1 - 8 * δ ≤ t → 0 < (N t).re) :
    ∃ C M : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ C ∧ ContDiffOn ℝ ∞ M (univ ×ˢ Icc 0 1) ∧
      (∀ v t, v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ) → C (v, t) = (t, 0, 0)) ∧
      (∀ v, ∀ t ∈ Icc (0 : ℝ) 1, v ≤ 1 / 4 ∨ t ∉ Ioo (5 * δ) (1 - 5 * δ) →
        M (v, t) = (0, (N t).re, (N t).im)) ∧
      (∀ v t, t ∈ Ioo (8 * δ) (1 - 8 * δ) → (C (v, t)).1 ∈ Ioo (8 * δ) (1 - 8 * δ)) ∧
      (∀ v t, |(C (v, t)).2.1| < η ∧ |(C (v, t)).2.2| < η) ∧
      (∀ v, Injective fun t => C (v, t)) ∧
      (∀ v, ∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![deriv (fun u => C (v, u)) t, M (v, t)]) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (deriv (fun u => C (1, u)) t).1 * (M (1, t)).2.1 -
        (deriv (fun u => C (1, u)) t).2.1 * (M (1, t)).1 ≠ 0 := by
  obtain ⟨L, k, hL, hLN, hl, hr⟩ :=
    exists_angle hN h0 (l := 8 * δ) (by linarith) (by linarith) hpos
  obtain ⟨C₀, M₀, T, hC, hM, hT, hTl, hTr, hzero, hout, hin, hnear, hinj, hind, hflat⟩ :=
    exists_kinks (show 8 * δ < 1 - 8 * δ by linarith) hη k
  set w : ℝ → ℝ → ℝ := fun v t =>
    Real.smoothTransition (4 * v - 1) * plateau (5 * δ) (6 * δ) t
  set s : ℝ → ℝ := fun v => Real.smoothTransition (4 * v - 2)
  set Z : ℝ × ℝ → ℂ := fun p =>
    Complex.exp ((1 - w p.1 p.2) • L p.2 + w p.1 p.2 • ((T p.2 : ℂ) * Complex.I))
  set M : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (0, (Z p).re, (Z p).im) + (M₀ (s p.1, p.2) - M₀ (0, p.2))
  set C : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => C₀ (s p.1, p.2)
  have hws : ∀ v, v ≤ 1 / 4 → ∀ t, w v t = 0 := fun v hv t => by
    simp [w, Real.smoothTransition.zero_of_nonpos (show 4 * v - 1 ≤ 0 by linarith)]
  have hwp : ∀ v t, t ∉ Ioo (5 * δ) (1 - 5 * δ) → w v t = 0 := fun v t ht => by
    simp only [w, mul_eq_zero, plateau_eq_zero_iff (show 5 * δ < 6 * δ by linarith)]
    refine .inr ?_
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    exact ht
  have hw1 : ∀ v t, 1 / 2 ≤ v → t ∈ Icc (6 * δ) (1 - 6 * δ) → w v t = 1 := fun v t hv ht => by
    simp only [w, plateau_eq_one (show 5 * δ < 6 * δ by linarith) ht.1 ht.2,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * v - 1 by linarith), mul_one]
  have hs0 : ∀ v, v ≤ 1 / 2 → s v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hline : ∀ v t, v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ) → C (v, t) = (t, 0, 0) := by
    rintro v t (h | h)
    · simp only [C, hs0 v h]
      exact (hzero t).1
    · exact (hout _ t h).1
  -- near the ends the first coordinate stays positive
  have hre : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 8 * δ ∨ 1 - 8 * δ ≤ t → 0 < (Z (v, t)).re := by
    intro v t ht h
    obtain ⟨j, hTj, hLj⟩ : ∃ j : ℤ, T t = j * (2 * π) ∧ |(L t).im - j * (2 * π)| < π / 2 := by
      rcases h with h | h
      · exact ⟨0, by simp [hTl t h], by simpa using hl t ⟨ht.1, h⟩⟩
      · exact ⟨k, hTr t h, hr t ⟨h, ht.2⟩⟩
    simp only [Z, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) ?_
    have e : ((1 - w v t) • L t + w v t • ((T t : ℂ) * Complex.I)).im =
        (1 - w v t) * ((L t).im - j * (2 * π)) + j * (2 * π) := by
      simp [hTj]
      ring
    rw [e, Real.cos_add_int_mul_two_pi]
    refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
    have hwI : w v t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (plateau_mem _ _ _).1,
        mul_le_one₀ (Real.smoothTransition.le_one _) (plateau_mem _ _ _).1 (plateau_mem _ _ _).2⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hwI.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hwI.1])).trans_lt hLj
  -- where the kinks are not yet or not there
  have hMZ : ∀ v t, v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ) →
      M (v, t) = (0, (Z (v, t)).re, (Z (v, t)).im) := by
    rintro v t (h | h)
    · simp [M, hs0 v h]
    · simp [M, (hout _ t h).2]
  have hkink : ∀ v t, 1 / 2 ≤ v → t ∈ Icc (6 * δ) (1 - 6 * δ) → M (v, t) = M₀ (s v, t) := by
    intro v t hv ht
    simp only [M, Z, hw1 v t hv ht, sub_self, zero_smul, one_smul, zero_add,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, (hzero t).2]
    abel
  have hder : ∀ v, ∀ t, v ≤ 1 / 2 ∨ t ∉ Icc (8 * δ) (1 - 8 * δ) →
      deriv (fun u => C (v, u)) t = (1, 0, 0) := by
    intro v t h
    have he : (fun u => C (v, u)) =ᶠ[𝓝 t] fun u => (u, 0, 0) := by
      rcases h with h | h
      · exact Eventually.of_forall fun u => hline v u (.inl h)
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with u hu
        exact hline v u (.inr fun h' => hu (Ioo_subset_Icc_self h'))
    rw [he.deriv_eq]
    exact ((hasDerivAt_id t).prodMk
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv
  have hv : ∀ a : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (4 * p.1 - a) := fun a =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hwd : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 p.2 :=
    ((hv 1).mul ((contDiff_plateau (5 * δ) (6 * δ)).comp contDiff_snd) :)
  have hsC : ContDiff ℝ ∞ fun p : ℝ × ℝ => (s p.1, p.2) := (hv 2).prodMk contDiff_snd
  have hTi : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T p.2 : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (hT.comp contDiff_snd)).mul contDiff_const
  have hL₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => L p.2) (univ ×ˢ Icc 0 1) :=
    hL.comp contDiffOn_snd fun p hp => hp.2
  have hZ : ContDiffOn ℝ ∞ Z (univ ×ˢ Icc 0 1) :=
    (((contDiff_const (c := (1 : ℝ))).sub hwd).contDiffOn.smul hL₂ |>.add
      (hwd.smul hTi).contDiffOn).cexp
  have hZ₃ : ContDiffOn ℝ ∞ (fun p => ((0 : ℝ), (Z p).re, (Z p).im)) (univ ×ˢ Icc 0 1) :=
    contDiffOn_const.prodMk ((Complex.reCLM.contDiff.comp_contDiffOn hZ).prodMk
      (Complex.imCLM.contDiff.comp_contDiffOn hZ))
  have hM₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => M₀ (s p.1, p.2) := hM.comp hsC
  have hM₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => M₀ (0, p.2) :=
    hM.comp (contDiff_const.prodMk contDiff_snd)
  have hMs : ContDiffOn ℝ ∞ M (univ ×ˢ Icc 0 1) := hZ₃.add (hM₁.sub hM₂).contDiffOn
  refine ⟨C, M, hC.comp hsC, ?_, hline, fun v t ht h => ?_, fun v t ht => hin _ t ht,
    fun v t => hnear _ t, fun v => hinj (s v), fun v t ht => ?_, fun t ht => ?_⟩
  · exact hMs
  · have hw : w v t = 0 := h.elim (fun h => hws v h t) fun h => hwp v t h
    rw [hMZ v t (h.imp (fun h => by linarith) fun h hm => h ⟨by linarith [hm.1],
      by linarith [hm.2]⟩)]
    simp [Z, hw, hLN t ht]
  · by_cases h : 1 / 2 ≤ v ∧ t ∈ Icc (6 * δ) (1 - 6 * δ)
    · rw [hkink v t h.1 h.2]
      exact hind (s v) t
    · have h' : v ≤ 1 / 2 ∨ t ∉ Icc (8 * δ) (1 - 8 * δ) := (not_and_or.1 h).imp
        (fun h => (not_le.1 h).le) fun h hm => h ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [hder v t h', hMZ v t (h'.imp_right fun h hm => h (Ioo_subset_Icc_self hm)),
        LinearIndependent.pair_iff]
      intro x y hxy
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_one, mul_zero,
        add_zero, zero_add] at hxy
      refine ⟨hxy.1, by_contra fun hy => Complex.exp_ne_zero _ (show Z (v, t) = 0 from ?_)⟩
      exact Complex.ext ((mul_eq_zero.1 hxy.2.1).resolve_left hy)
        ((mul_eq_zero.1 hxy.2.2).resolve_left hy)
  · by_cases h : t ∈ Icc (6 * δ) (1 - 6 * δ)
    · have hs1 : s 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simp only [hkink 1 t (by norm_num) h, C, hs1]
      exact (hflat t).2
    · have h' : t ∉ Icc (8 * δ) (1 - 8 * δ) := fun hm =>
        h ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [hder 1 t (.inr h'), hMZ 1 t (.inr fun hm => h' (Ioo_subset_Icc_self hm))]
      simp only [one_mul, mul_zero, sub_zero]
      refine (hre 1 t ht ?_).ne'
      simp only [mem_Icc, not_and_or, not_le] at h'
      exact h'.imp le_of_lt le_of_lt

end Skein.MarkedBridge
