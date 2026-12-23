import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

namespace Pin2Widening.SeibergWittenMap

open Metric Quaternion

def leftMulIso (g : pin2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun x := ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  invFun x := star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  map_add' := mul_add _
  map_smul' c x := mul_smul_comm c _ x
  left_inv x := by
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  right_inv x := by
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  norm_map' x := by simp [norm_mul]

def leftMulAct : pin2 →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun := leftMulIso
  map_one' := LinearIsometryEquiv.ext fun x => by simp [leftMulIso]
  map_mul' g h := LinearIsometryEquiv.ext fun x => by simp [leftMulIso, mul_assoc]

theorem continuous_leftMulAct (v : ℍ[ℝ]) : Continuous fun g => leftMulAct g v := by
  have hc : Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hc.mul continuous_const

def cubicSW : SeibergWittenMap ℍ[ℝ] ℍ[ℝ] where
  act₁ := leftMulAct
  act₂ := leftMulAct
  continuous_act₁ := continuous_leftMulAct
  continuous_act₂ := continuous_leftMulAct
  linearPart := ContinuousLinearMap.id ℝ ℍ[ℝ]
  isFredholm :=
    { isStrictMap := by exact Topology.IsStrictMap.id
      isClosed_range := Submodule.closed_of_finiteDimensional _
      finite_ker := inferInstance
      finite_coker := Submodule.CoFG.of_finite
      closedComplemented_ker :=
        (ContinuousLinearMap.id ℝ ℍ[ℝ]).ker_closedComplemented_of_finiteDimensional_range }
  compactPart x := (‖x‖ ^ 2) • x
  continuous_compactPart := by fun_prop
  isCompact_closure_image s hs := by
    obtain ⟨r, hr⟩ := hs.subset_closedBall 0
    refine (isCompact_closedBall (0 : ℍ[ℝ]) (|r| ^ 2 * |r|)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    rintro _ ⟨x, hx, rfl⟩
    have h := mem_closedBall_zero_iff.1 (hr hx)
    have h' : ‖x‖ ≤ |r| := h.trans (le_abs_self r)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) h' 2) h' (norm_nonneg x) (by positivity)
  R₀ := 1
  ε := 1
  ε_pos := one_pos
  norm_map_zero_le := by simp
  norm_le_of_norm_map_le x hx := by
    have h : (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 1 := by
      have e : (ContinuousLinearMap.id ℝ ℍ[ℝ]) x + (‖x‖ ^ 2) • x = (1 + ‖x‖ ^ 2) • x := by
        rw [add_smul, one_smul]; rfl
      rwa [e, norm_smul, Real.norm_of_nonneg (by positivity)] at hx
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  linearPart_equivariant _ _ := rfl
  map_equivariant g x := by
    have hg : ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ])‖ = 1 :=
      CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2
    simp only [leftMulAct, leftMulIso, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.id_apply, norm_mul, hg, one_mul, mul_add, mul_smul_comm]

theorem cubicSW_nondegenerate :
    (∃ g : pin2, cubicSW.act₁ g 1 ≠ 1) ∧ cubicSW.compactPart 1 = 1 ∧
      cubicSW.linearPart 1 + cubicSW.compactPart 1 = 2 := by
  refine ⟨⟨⟨-1, mem_pin2.2 (Or.inl ⟨?_, ?_⟩)⟩, ?_⟩, ?_, ?_⟩
  · change (-(1 : ℍ[ℝ])).imJ = 0
    simp
  · change (-(1 : ℍ[ℝ])).imK = 0
    simp
  · change -(1 : ℍ[ℝ]) * 1 ≠ 1
    rw [mul_one]
    intro h
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
    norm_num at h1
  · change (‖(1 : ℍ[ℝ])‖ ^ 2) • (1 : ℍ[ℝ]) = 1
    simp
  · change (1 : ℍ[ℝ]) + (‖(1 : ℍ[ℝ])‖ ^ 2) • (1 : ℍ[ℝ]) = 2
    rw [norm_one, one_pow, one_smul]
    norm_num

theorem cubicSW_domain_finrank :
    FiniteDimensional ℝ ℍ[ℝ] ∧ Module.finrank ℝ ℍ[ℝ] = 4 :=
  ⟨inferInstance, Quaternion.finrank_eq_four⟩

end Pin2Widening.SeibergWittenMap
