import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2

open Metric

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Pin2

open Quaternion

/-- Unit quaternions have norm `1`. -/
theorem norm_pin2 (g : pin2) : ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ])‖ = 1 :=
  CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2

/-- `g ↦ g v` is continuous on Pin(2) for left multiplication on `ℍ`. -/
theorem continuous_mul_apply (v : ℍ[ℝ]) :
    Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v := by
  have hc : Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hc.mul continuous_const

/-- Left multiplication by a unit quaternion, as a linear isometry equivalence of `ℍ`. -/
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

@[simp]
theorem leftMulIso_apply (g : pin2) (x : ℍ[ℝ]) :
    leftMulIso g x = ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x := rfl

/-- The action of Pin(2) on `H = ℍ` by left multiplication. -/
def leftMulAct : pin2 →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun := leftMulIso
  map_one' := LinearIsometryEquiv.ext fun x => by simp
  map_mul' g h := LinearIsometryEquiv.ext fun x => by simp [mul_assoc]

@[simp]
theorem leftMulAct_apply (g : pin2) (x : ℍ[ℝ]) :
    leftMulAct g x = ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x := rfl

/-- The 4-dimensional Pin(2)-representation `H`: left multiplication on `ℍ`, by isometries
(HLSX Theorem 1.14). -/
def pin2RepH : Pin2Rep where
  carrier := ℍ[ℝ]
  ρ := pin2Quaternion
  norm_ρ g v := by
    show ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v‖ = ‖v‖
    rw [norm_mul, norm_pin2, one_mul]
  continuous_ρ v := continuous_mul_apply v

/-- The Seiberg–Witten-type map `SW x = x + ‖x‖² x` on `H = ℍ`: Fredholm part `L = id`,
compact cubic part `C x = ‖x‖² x`, `ε = 1`, `R₀ = 1`; Pin(2) acts on both sides by left
multiplication. -/
def quaternionSW : SeibergWittenMap ℍ[ℝ] ℍ[ℝ] where
  act₁ := leftMulAct
  act₂ := leftMulAct
  continuous_act₁ := continuous_mul_apply
  continuous_act₂ := continuous_mul_apply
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
    simp only [ContinuousLinearMap.id_apply, leftMulAct_apply, norm_mul, norm_pin2, one_mul,
      mul_add, mul_smul_comm]

/-- The approximation of `quaternionSW` at `V₂ = H`: `SW^apr x = x + ‖x‖² x`, of norm
`5 · 2 = 10 > ε = 1` on the sphere `‖x‖ = R₀ + 1 = 2`. -/
def quaternionApproximation : quaternionSW.Approximation where
  V₂ := ⊤
  invariant _ _ _ := Submodule.mem_top
  sup_range_eq_top := top_sup_eq _
  lt_norm_approx x hx := by
    have hx2 : ‖(x : ℍ[ℝ])‖ = 2 := by rw [hx]; norm_num [quaternionSW]
    have hp : (((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto
        (quaternionSW.compactPart x) : ℍ[ℝ])) = quaternionSW.compactPart x :=
      congrArg Subtype.val ((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨quaternionSW.compactPart x, Submodule.mem_top⟩)
    have e : ((quaternionSW.approx ⊤ x : (⊤ : Submodule ℝ ℍ[ℝ])) : ℍ[ℝ]) =
        (1 + ‖(x : ℍ[ℝ])‖ ^ 2) • (x : ℍ[ℝ]) := by
      change (x : ℍ[ℝ]) + (((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto
        (quaternionSW.compactPart x) : ℍ[ℝ])) = _
      rw [hp, add_smul, one_smul]; rfl
    change _ < ‖((quaternionSW.approx ⊤ x : (⊤ : Submodule ℝ ℍ[ℝ])) : ℍ[ℝ])‖
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), hx2]
    norm_num [quaternionSW]

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Pin2
