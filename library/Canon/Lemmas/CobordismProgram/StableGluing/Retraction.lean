import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real

/-!
# Radial retraction of a cylinder over a cube

The cylinder `I × Iᵈ` retracts onto its bottom and its sides by projection from the point above
the centre of its top at height `2`.

## Main results

* `CobordismProgram.StableGluing.exists_cylinder_retraction`: such a retraction exists.
-/

open Set
open scoped unitInterval Topology

namespace CobordismProgram.StableGluing

/-- The cylinder over a cube retracts onto its bottom and its sides. -/
theorem exists_cylinder_retraction (d : ℕ) :
    ∃ r : C(I × (Fin d → I), I × (Fin d → I)),
      (∀ p, (r p).1 = 0 ∨ (r p).2 ∈ Cube.boundary (Fin d)) ∧
        ∀ p, p.1 = 0 ∨ p.2 ∈ Cube.boundary (Fin d) → r p = p := by
  let w : (Fin d → I) → Fin d → ℝ := fun x i => 2 * (x i : ℝ) - 1
  have hwc : Continuous w := by fun_prop
  have hw : ∀ x i, |w x i| ≤ 1 := fun x i => by
    rw [abs_le]; constructor <;> simp only [w] <;> linarith [(x i).2.1, (x i).2.2]
  let a : (Fin d → I) → ℝ := fun x => ‖w x‖
  have ha : ∀ x, a x ≤ 1 := fun x => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    simpa only [Real.norm_eq_abs] using hw x i
  let b : I × (Fin d → I) → ℝ := fun p => max (2 - (p.1 : ℝ)) (2 * a p.2)
  have hb : ∀ p, 1 ≤ b p ∧ b p ≤ 2 := fun p =>
    ⟨le_trans (by linarith [p.1.2.2]) (le_max_left _ _),
      max_le (by linarith [p.1.2.1]) (by linarith [ha p.2])⟩
  have hbc : Continuous b := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
    (continuous_const.mul (continuous_norm.comp (hwc.comp continuous_snd)))
  have hne : ∀ p, b p ≠ 0 := fun p => by linarith [(hb p).1]
  let h : I × (Fin d → I) → ℝ := fun p => 2 - 2 * (2 - (p.1 : ℝ)) / b p
  let z : I × (Fin d → I) → Fin d → ℝ := fun p i => 2 * w p.2 i / b p
  have hh : ∀ p, h p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h0 : 0 < b p := by linarith [(hb p).1]
    constructor
    · have : 2 * (2 - (p.1 : ℝ)) / b p ≤ 2 := (div_le_iff₀ h0).2 (by
        linarith [le_max_left (2 - (p.1 : ℝ)) (2 * a p.2)])
      simp only [h]; linarith
    · have : 1 ≤ 2 * (2 - (p.1 : ℝ)) / b p := (le_div_iff₀ h0).2 (by
        linarith [(hb p).2, p.1.2.2])
      simp only [h]; linarith
  have hz : ∀ p i, |z p i| ≤ 1 := fun p i => by
    have h0 : 0 < b p := by linarith [(hb p).1]
    rw [abs_div, abs_of_pos h0, div_le_one h0, abs_mul, abs_two]
    have : |w p.2 i| ≤ a p.2 := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w p.2) i
    linarith [le_max_right (2 - (p.1 : ℝ)) (2 * a p.2)]
  have hm : ∀ p i, (z p i + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun p i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hz p i)
    constructor <;> linarith
  refine ⟨⟨fun p => (⟨h p, hh p⟩, fun i => ⟨(z p i + 1) / 2, hm p i⟩),
    ((continuous_const.sub ((by fun_prop : Continuous fun p : I × (Fin d → I) =>
      2 * (2 - (p.1 : ℝ))).div hbc hne)).subtype_mk _).prodMk (continuous_pi fun i =>
        ((((by fun_prop : Continuous fun p : I × (Fin d → I) => 2 * w p.2 i).div hbc hne).add
          continuous_const).div_const 2).subtype_mk _)⟩, fun p => ?_, fun p hp => ?_⟩
  · rcases max_choice (2 - (p.1 : ℝ)) (2 * a p.2) with hc | hc
    · refine Or.inl (Subtype.ext ?_)
      show 2 - 2 * (2 - (p.1 : ℝ)) / b p = ((0 : I) : ℝ)
      rw [show b p = 2 - (p.1 : ℝ) from hc, mul_div_assoc,
        div_self (by linarith [p.1.2.2]), mul_one, sub_self]
      rfl
    · refine Or.inr ?_
      have hpos : 0 < a p.2 := by
        have : b p = 2 * a p.2 := hc
        linarith [(hb p).1]
      obtain ⟨i, hi⟩ : ∃ i, |w p.2 i| = a p.2 := by
        by_contra hno
        push Not at hno
        have : a p.2 < a p.2 := (pi_norm_lt_iff hpos).2 fun i =>
          lt_of_le_of_ne (norm_le_pi_norm (w p.2) i) (by simpa [Real.norm_eq_abs] using hno i)
        exact lt_irrefl _ this
      refine ⟨i, ?_⟩
      have hzi : z p i = w p.2 i / a p.2 := by
        show 2 * w p.2 i / b p = _
        rw [show b p = 2 * a p.2 from hc, mul_div_mul_left _ _ two_ne_zero]
      rcases abs_choice (w p.2 i) with hs | hs
      · refine Or.inr (Subtype.ext ?_)
        show (z p i + 1) / 2 = ((1 : I) : ℝ)
        rw [hzi, show w p.2 i = a p.2 by linarith, div_self hpos.ne']
        norm_num
      · refine Or.inl (Subtype.ext ?_)
        show (z p i + 1) / 2 = ((0 : I) : ℝ)
        rw [hzi, show w p.2 i = -a p.2 by linarith, neg_div, div_self hpos.ne']
        norm_num
  · have hb2 : b p = 2 := by
      refine le_antisymm (hb p).2 ?_
      rcases hp with hp | ⟨i, hi⟩
      · exact le_trans (by rw [hp]; simp) (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : |w p.2 i| = 1 := by rcases hi with hi | hi <;> norm_num [w, hi]
        have h2 : |w p.2 i| ≤ a p.2 := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w p.2) i
        linarith
    refine Prod.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · show 2 - 2 * (2 - (p.1 : ℝ)) / b p = (p.1 : ℝ)
      rw [hb2]; ring
    · show (2 * w p.2 i / b p + 1) / 2 = (p.2 i : ℝ)
      rw [hb2]; simp only [w]; ring

end CobordismProgram.StableGluing
