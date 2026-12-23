/-
A loop of invertible linear maps that is not constant.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# A loop of invertible linear maps

* `FactorizationHomology.exists_loop_units_ne_one`: in the group of invertible continuous linear
  maps of a normed space with a nonzero vector there is a loop at the identity that is not
  constant: the multiplication by `1 + t (1 - t)` at the time `t`.
-/

namespace FactorizationHomology

/-- A loop at the identity in the group of invertible continuous linear maps of a nontrivial
real normed space that is not the identity at the time `1 / 2`: the multiplication by
`1 + t (1 - t)` at the time `t`. -/
theorem exists_loop_units_ne_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ γ : C(unitInterval, (E →L[ℝ] E)ˣ), γ 0 = 1 ∧ γ 1 = 1 ∧
      γ ⟨1 / 2, by norm_num, by norm_num⟩ ≠ 1 := by
  have hpos : ∀ t : unitInterval, (1 + (t : ℝ) * (1 - t)) ≠ 0 := fun t =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))).ne'
  let c : unitInterval → (E →L[ℝ] E)ˣ := fun t =>
    ⟨(1 + (t : ℝ) * (1 - t)) • (1 : E →L[ℝ] E), (1 + (t : ℝ) * (1 - t))⁻¹ • (1 : E →L[ℝ] E),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hpos t), one_mul, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ (hpos t), one_mul, one_smul]⟩
  have hc : Continuous c := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (continuous_const.add (continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val))).smul continuous_const
    · exact ((continuous_const.add (continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val))).inv₀ hpos).smul continuous_const
  refine ⟨⟨c, hc⟩, Units.ext ?_, Units.ext ?_, fun h => ?_⟩
  · change (1 + ((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ))) • (1 : E →L[ℝ] E) = 1
    rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul]
  · change (1 + ((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ))) • (1 : E →L[ℝ] E) = 1
    rw [Set.Icc.coe_one, sub_self, mul_zero, add_zero, one_smul]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h1 : (1 + (1 / 2 : ℝ) * (1 - 1 / 2)) • v = v :=
      congrArg (fun A : (E →L[ℝ] E)ˣ => A.1 v) h
    have h2 : ((1 + (1 / 2 : ℝ) * (1 - 1 / 2)) - 1) • v = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact hv h3

end FactorizationHomology
