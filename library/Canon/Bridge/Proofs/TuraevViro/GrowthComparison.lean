/-
Lower bounds on the growth of the invariants at the odd levels from bounds on the SO(3) sums.
-/
import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.GrowthRate

/-!
# Comparison of growth rates

The invariant at an odd level is a fixed positive multiple of the SO(3) state sum, so positive
lower bounds of exponential rate `V` for the state sums bound the lower growth rate by `V`.

## Main results

* `TuraevViro.GluedTetrahedra.lowerGrowthRate_of_le_invariantSO3`
* `TuraevViro.GluedTetrahedra.lowerGrowthRate_le_upperGrowthRate`
-/

open Filter
open scoped Topology Real ENNReal

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The lower growth rate is at most the upper one. -/
theorem lowerGrowthRate_le_upperGrowthRate : T.lowerGrowthRate ≤ T.upperGrowthRate :=
  have := OddLevels.neBot
  liminf_le_limsup

/-- Positive numbers of exponential rate `V` below the SO(3) state sums at `A = exp (πi/r)` make
the lower growth rate at least `V`, and the invariants grow exponentially when `V > 0`. -/
theorem lowerGrowthRate_of_le_invariantSO3 {w : ℕ → ℝ} {V₀ V : ℝ} (hV₀ : 0 < V₀) (hV : V₀ ≤ V)
    (hw : ∀ r : ℕ, Odd r → 3 ≤ r → 0 < w r)
    (hle : ∀ r : ℕ, Odd r → 3 ≤ r → ∃ x : ℝ, T.invariantSO3 r
      (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = x ∧ w r ≤ x)
    (hlim : Tendsto (fun r : ℕ => 2 * π / r * Real.log (w r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 V)) :
    (V₀ : EReal) ≤ T.lowerGrowthRate ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        Real.exp (B * r) ≤ ‖T.invariantOdd r‖ := by
  set l : Filter ℕ := atTop ⊓ 𝓟 {r : ℕ | Odd r}
  have : l.NeBot := OddLevels.neBot
  set c : ℝ := (2 : ℝ) ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) : ℤ) -
      T.numClosedComponents)
  have hc : 0 < c := zpow_pos two_pos _
  have hodd : ∀ᶠ r : ℕ in l, 3 ≤ r ∧ Odd r :=
    OddLevels.eventually_iff.2 ⟨3, fun r h h' => ⟨h, h'⟩⟩
  have hnorm : ∀ᶠ r : ℕ in l, c * w r ≤ ‖T.invariantOdd r‖ ∧ 0 < c * w r := by
    filter_upwards [hodd] with r ⟨h3, ho⟩
    obtain ⟨x, hx, hwx⟩ := hle r ho h3
    have hroot : (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ^ 2 =
        QuantumGroup.turaevViroRoot r := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, QuantumGroup.turaevViroRoot,
        Complex.expPrimitiveRoot, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have := hw r ho h3
    rw [T.invariantOdd_eq_two_zpow_mul ho h3 hroot, hx, norm_mul, norm_zpow, RCLike.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs]
    exact ⟨mul_le_mul_of_nonneg_left (hwx.trans (le_abs_self x)) hc.le, mul_pos hc this⟩
  have hlog : Tendsto (fun r : ℕ => 2 * π / r * Real.log (c * w r)) l (𝓝 V) := by
    have h0 := ((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mono_left
      (inf_le_left : l ≤ atTop)).mul_const (Real.log c)
    rw [zero_mul] at h0
    have := h0.add hlim
    rw [zero_add] at this
    refine this.congr' (hodd.mono fun r ⟨h3, ho⟩ => ?_)
    show _ = 2 * π / r * Real.log (c * w r)
    rw [Real.log_mul hc.ne' (hw r ho h3).ne', mul_add]
  refine ⟨(EReal.coe_le_coe_iff.2 hV).trans ?_, V / (4 * π), by
    have : 0 < V := hV₀.trans_le hV
    positivity, ?_⟩
  · rw [← ((EReal.tendsto_coe.2 hlog).liminf_eq)]
    refine liminf_le_liminf (hnorm.mono fun r ⟨hn, hp⟩ => ?_)
    have hpos : 0 < ‖T.invariantOdd r‖ := hp.trans_le hn
    show _ ≤ levelRate T.invariantOdd r
    rw [levelRate, ← ofReal_norm, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    gcongr
  · have hV' : V / 2 < V := by linarith
    filter_upwards [hnorm, hlog.eventually (lt_mem_nhds hV'), hodd] with r h1 hr h2
    obtain ⟨hn, hp⟩ := h1
    obtain ⟨h3, -⟩ := h2
    refine le_trans ?_ hn
    rw [← Real.le_log_iff_exp_le hp]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast show 0 < r by omega
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr0] at hr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end TuraevViro.GluedTetrahedra
