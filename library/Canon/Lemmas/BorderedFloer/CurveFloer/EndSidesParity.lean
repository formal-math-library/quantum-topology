/-
The parity of the crossings of two lifts.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSides
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.AxisModel
import Canon.Lemmas.BorderedFloer.CurveFloer.SimpleZeros

/-!
# The parity of the crossings of two lifts

Two lifts without a common period cross finitely often, and an odd number of times exactly when
their ends are linked.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.finite_liftCrossings`: finiteness.
* `BorderedFloer.CurveFloer.LiftedPair.odd_ncard_liftCrossings_iff`: the parity.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveFloer.LiftedPair

open CurvePosition

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ') {g : FreeGroup (Fin 2)}

/-- A class without a fixing shift has no common period. -/
theorem hasNoCommonPeriod (hg : L.fixer g = ⊥) : HasNoCommonPeriod L.period₁ L.period₂ g :=
  fun m n e => by
    have hmem : (m, n) ∈ L.fixer g := e
    rw [hg, AddSubgroup.mem_bot] at hmem
    exact congrArg Prod.snd hmem

variable {Φ : DiscChart L.period₁}

/-- The height of the second line is differentiable. -/
theorem differentiable_snd_otherLine (h' : ContDiff ℝ ∞ γ') :
    Differentiable ℝ fun t => (L.otherLine Φ g t).2 :=
  ((L.contDiff_otherLine Φ g h').differentiable (by simp)).snd

/-- The zeros of the height of the second line are simple. -/
theorem deriv_snd_otherLine_ne (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) (h : ContDiff ℝ ∞ γ)
    (h' : ContDiff ℝ ∞ γ') (ht : IsTransverse γ γ') (t : ℝ) (h0 : (L.otherLine Φ g t).2 = 0) :
    deriv (fun s => (L.otherLine Φ g s).2) t ≠ 0 := by
  rw [show (fun s => (L.otherLine Φ g s).2) = Prod.snd ∘ L.otherLine Φ g from rfl,
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := L.otherLine Φ g t)).comp_hasDerivAt t
    ((L.contDiff_otherLine Φ g h').differentiable (by simp) t).hasDerivAt).deriv]
  exact L.snd_deriv_otherLine_ne hΦ h h' ht h0

/-- The crossings of the two lifts are the zeros of the height of the second line. -/
theorem liftCrossings_eq_image (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) :
    L.liftCrossings g =
      (fun t => ((L.otherLine Φ g t).1, t)) '' {t | (L.otherLine Φ g t).2 = 0} := by
  ext ⟨s, t⟩
  rw [L.mem_liftCrossings_iff_otherLine hΦ, mem_image]
  constructor
  · intro e
    exact ⟨t, congrArg Prod.snd e, Prod.ext (congrArg Prod.fst e :) rfl⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact Prod.ext rfl hu

/-- Beyond some parameter the second line does not meet the axis, and its height has one sign on
each side. -/
theorem exists_height_tails (hg : L.fixer g = ⊥) (h' : ContDiff ℝ ∞ γ') :
    ∃ T : ℝ, 0 ≤ T ∧ (∀ t, T ≤ |t| → (L.otherLine Φ g t).2 ≠ 0) ∧
      (∀ s ≥ T, 0 < (L.otherLine Φ g T).2 * (L.otherLine Φ g s).2) ∧
      ∀ s ≤ -T, 0 < (L.otherLine Φ g s).2 * (L.otherLine Φ g (-T)).2 := by
  obtain ⟨T₀, hT₀⟩ := (L.hasNoCommonPeriod hg).exists_lt_height Φ L.isEquivariantCurve_lift₂
    L.isEquivariantCurve_lift₂ 0
  have hc := (L.differentiable_snd_otherLine (Φ := Φ) (g := g) h').continuous
  have key : ∀ t, max T₀ 0 ≤ |t| → (L.otherLine Φ g t).2 ≠ 0 := by
    intro t ht e
    have := hT₀ t ((le_max_left _ _).trans ht) 0 ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero,
      act_floor_fract L.isEquivariantCurve_lift₂] at this
    rw [otherLine] at e
    rw [e, abs_zero] at this
    exact lt_irrefl _ this
  exact ⟨max T₀ 0, le_max_right _ _, key,
    fun s hs => mul_pos_of_ne_zero hc hs fun x hx => key x (hx.1.trans (le_abs_self x)),
    fun s hs => mul_pos_of_ne_zero hc hs fun x hx =>
      key x (le_trans (by linarith [hx.2]) (neg_le_abs x))⟩

/-- The height of the second line vanishes finitely often on a bounded interval. -/
theorem finite_zeros_otherLine (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) (h : ContDiff ℝ ∞ γ)
    (h' : ContDiff ℝ ∞ γ') (ht : IsTransverse γ γ') (a b : ℝ) :
    {t ∈ Icc a b | (L.otherLine Φ g t).2 = 0}.Finite := by
  have hd := L.differentiable_snd_otherLine (Φ := Φ) (g := g) h'
  have hK : IsCompact {t ∈ Icc a b | (L.otherLine Φ g t).2 = 0} :=
    isCompact_Icc.inter_right (isClosed_eq hd.continuous continuous_const)
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover
    (fun x => {y | (L.otherLine Φ g y).2 = 0 → y = x}) fun x hx => by
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_pos_of_simple_zero (hd x).hasDerivAt
        hx.2 (L.deriv_snd_otherLine_ne hΦ h h' ht x hx.2))] with y hy hy0
      by_contra hne
      have := hy hne
      simp only [hy0, mul_zero, lt_self_iff_false] at this
  refine F.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hF hy)
  rwa [hxy hy.2]

variable (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ') (hd : ∀ t, deriv γ t ≠ 0)
  (ht : IsTransverse γ γ') (hW : L.period₁ ≠ 1) (hinj : Function.Injective L.lift₁)
  (hg : L.fixer g = ⊥)
include h h' hd ht hW hinj hg

/-- Without common periods two lifts cross finitely often, and the parity is that of the linking
of their ends. -/
theorem finite_liftCrossings_and_odd_iff : (L.liftCrossings g).Finite ∧
    (Odd (L.liftCrossings g).ncard ↔ LinkedEnds L.period₁ L.period₂ g) := by
  obtain ⟨Φ, hΦ⟩ := L.exists_axisChart h hd hW hinj
  obtain ⟨T, hT0, hT, hup, hdown⟩ := L.exists_height_tails (Φ := Φ) hg h'
  have hall : {t | (L.otherLine Φ g t).2 = 0} =
      {t ∈ Icc (-T) T | (L.otherLine Φ g t).2 = 0} := by
    ext t
    refine ⟨fun e => ⟨abs_le.1 (le_of_not_gt fun hlt => hT t hlt.le e), e⟩, fun e => e.2⟩
  have hfin := L.finite_zeros_otherLine hΦ h h' ht (-T) T (g := g)
  rw [L.liftCrossings_eq_image hΦ, hall,
    ncard_image_of_injective _ fun a b e => congrArg Prod.snd e]
  refine ⟨hfin.image _, ?_⟩
  rw [linkedEnds_iff_separates (L.hasNoCommonPeriod hg) Φ L.isEquivariantCurve_lift₂,
    ← Nat.not_even_iff_odd, even_ncard_zeros_iff (L.differentiable_snd_otherLine h')
      (L.deriv_snd_otherLine_ne hΦ h h' ht) (by linarith)
      (hT _ (by rw [abs_neg]; exact le_abs_self T)) (hT _ (le_abs_self T)) hfin]
  constructor
  · intro hle
    refine ⟨T, fun s hs t ht' => ?_⟩
    show (L.otherLine Φ g s).2 * (L.otherLine Φ g t).2 < 0
    have hne : (L.otherLine Φ g (-T)).2 * (L.otherLine Φ g T).2 < 0 :=
      (not_lt.1 hle).lt_of_ne (mul_ne_zero (hT _ (by rw [abs_neg]; exact le_abs_self T))
        (hT _ (le_abs_self T)))
    by_contra hst
    nlinarith [mul_pos (hup s hs) (hdown t ht'),
      mul_nonpos_of_nonpos_of_nonneg hne.le (not_lt.1 hst)]
  · rintro ⟨T', hT'⟩ hpos
    have h₁ := hup (max T T') (le_max_left _ _)
    have h₂ := hdown (-max T T') (by linarith [le_max_left T T'])
    have h₃ : (L.otherLine Φ g (max T T')).2 * (L.otherLine Φ g (-max T T')).2 < 0 :=
      hT' _ (le_max_right _ _) _ (by linarith [le_max_right T T'])
    nlinarith [mul_pos h₁ h₂, mul_neg_of_pos_of_neg hpos h₃]

/-- Two lifts without a common period cross finitely often. -/
theorem finite_liftCrossings : (L.liftCrossings g).Finite :=
  (L.finite_liftCrossings_and_odd_iff h h' hd ht hW hinj hg).1

/-- Two lifts without a common period cross an odd number of times exactly when their ends are
linked. -/
theorem odd_ncard_liftCrossings_iff :
    Odd (L.liftCrossings g).ncard ↔ LinkedEnds L.period₁ L.period₂ g :=
  (L.finite_liftCrossings_and_odd_iff h h' hd ht hW hinj hg).2

end BorderedFloer.CurveFloer.LiftedPair
