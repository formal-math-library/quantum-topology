/-
Pieces on which a power map is injective.
-/
import Canon.Lemmas.FloerAnalysis.TRI.StripTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sectors of a power map

The plane less a point `a` falls into `m` sectors about `a` on each of which `z ↦ b + c (z - a) ^ m`
is injective: the pieces of `BranchPull` at a branch point.

## Main results

* `BorderedFloer.Strips.Index.exists_powerPieces`
-/

open MeasureTheory Set Function FloerAnalysis
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Index

open Complex (equivRealProdCLM)

/-- The sectors about a point on which the power map is injective. -/
theorem exists_powerPieces {m : ℕ} (hm : 0 < m) (a b : ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ A : Fin m → Set (ℝ × ℝ), (∀ l, MeasurableSet (A l)) ∧ Pairwise (Disjoint on A) ∧
      (∀ l, ∀ x ∈ A l, equivRealProdCLM.symm x ≠ a) ∧
      (∀ l, InjOn (holoMap fun z => b + c * (z - a) ^ m) (A l)) ∧
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∃ l, x ∈ A l := by
  set θ : ℝ × ℝ → ℝ := fun x => ((equivRealProdCLM.symm x - a).arg + π) * m / (2 * π)
  have hθm : Measurable θ :=
    (((Complex.measurable_arg.comp ((Complex.equivRealProdCLM.symm.continuous.measurable).sub_const
      a)).add_const π).mul_const (m : ℝ)).div_const _
  have hθ : ∀ x, 0 < θ x ∧ θ x ≤ m := fun x => by
    have h1 := Complex.neg_pi_lt_arg (equivRealProdCLM.symm x - a)
    have h2 := Complex.arg_le_pi (equivRealProdCLM.symm x - a)
    refine ⟨div_pos (mul_pos (by linarith) (Nat.cast_pos.2 hm)) Real.two_pi_pos, ?_⟩
    rw [div_le_iff₀ Real.two_pi_pos]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨fun l => {x | equivRealProdCLM.symm x ≠ a} ∩ θ ⁻¹' Ioc (l : ℝ) ((l : ℝ) + 1), fun l => ?_,
    fun l j hlj => ?_, fun l x hx => hx.1, fun l x hx y hy h => ?_, ?_⟩
  · exact (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous
      continuous_const).measurableSet.inter
      (hθm measurableSet_Ioc)
  · refine disjoint_left.2 fun x hxl hxj => hlj (Fin.ext ?_)
    have e1 : (l : ℝ) < j + 1 := hxl.2.1.trans_le hxj.2.2
    have e2 : (j : ℝ) < l + 1 := hxj.2.1.trans_le hxl.2.2
    have e1' : (l : ℕ) < j + 1 := by exact_mod_cast e1
    have e2' : (j : ℕ) < l + 1 := by exact_mod_cast e2
    omega
  · have hxa : equivRealProdCLM.symm x - a ≠ 0 := sub_ne_zero.2 hx.1
    have hya : equivRealProdCLM.symm y - a ≠ 0 := sub_ne_zero.2 hy.1
    have hp : (equivRealProdCLM.symm x - a) ^ m = (equivRealProdCLM.symm y - a) ^ m := by
      have := Complex.equivRealProdCLM.injective h
      exact mul_left_cancel₀ hc (add_left_cancel this)
    have hn : ‖equivRealProdCLM.symm x - a‖ = ‖equivRealProdCLM.symm y - a‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').1
        (by rw [← norm_pow, ← norm_pow, hp])
    have harg : (equivRealProdCLM.symm x - a).arg = (equivRealProdCLM.symm y - a).arg := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (equivRealProdCLM.symm x - a)
      have h2 := Complex.norm_mul_exp_arg_mul_I (equivRealProdCLM.symm y - a)
      have hp' := hp
      rw [← h1, ← h2, mul_pow, mul_pow, hn, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hp'
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hya))) hp')
      have hn'' : (m : ℝ) * (equivRealProdCLM.symm x - a).arg =
          m * (equivRealProdCLM.symm y - a).arg + n * (2 * π) := by
        have := congrArg Complex.im hn'
        simpa using this
      have hθxy : θ x = θ y + n := by
        simp only [θ]
        field_simp
        linear_combination hn''
      have hlo : (-1 : ℤ) < n := by
        exact_mod_cast (show (-1 : ℝ) < n by linarith [hx.2.1, hy.2.2])
      have hhi : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by linarith [hx.2.2, hy.2.1])
      rw [show n = 0 by omega, Int.cast_zero, zero_mul, add_zero] at hn''
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm.ne') hn''
    refine Complex.equivRealProdCLM.symm.injective (sub_left_injective (b := a) ?_)
    show equivRealProdCLM.symm x - a = equivRealProdCLM.symm y - a
    rw [← Complex.norm_mul_exp_arg_mul_I (equivRealProdCLM.symm x - a), hn, harg,
      Complex.norm_mul_exp_arg_mul_I]
  · have : (volume : Measure (ℝ × ℝ)) {Complex.equivRealProdCLM a} = 0 := by
      rw [show ({Complex.equivRealProdCLM a} : Set (ℝ × ℝ)) = {a.re} ×ˢ {a.im} by
          ext x; simp [Prod.ext_iff],
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
    have hxa : equivRealProdCLM.symm x ≠ a := fun h => hx (by
      rw [mem_singleton_iff, ← h, Complex.equivRealProdCLM.apply_symm_apply])
    obtain ⟨h0, h1⟩ := hθ x
    have hceil : 1 ≤ ⌈θ x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h0).ne'
    refine ⟨⟨⌈θ x⌉₊ - 1, by have := Nat.ceil_le.2 h1; omega⟩, hxa, ?_, ?_⟩ <;>
      simp only [Nat.cast_sub hceil, Nat.cast_one, sub_add_cancel]
    · linarith [Nat.ceil_lt_add_one h0.le]
    · exact Nat.le_ceil _

end BorderedFloer.Strips.Index
