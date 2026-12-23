import Canon.Geometry.Manifold.FlatConnection.SUTwo
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory Set Quaternion FlatConnection
open scoped Manifold ContDiff Real Quaternion

noncomputable section

namespace FlatConnection.Sanity

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1])

/-- The quaternion `j`. -/
def qj : ℍ[ℝ] := (⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,0,-1])

/-- The quaternion `k`. -/
def qk : ℍ[ℝ] := (⟨0, 0, 0, 1⟩ : ℍ[ℝ,-1,0,-1])

/-- Components of `i`. -/
@[simp] theorem qi_re : qi.re = 0 := rfl
/-- Components of `i`. -/
@[simp] theorem qi_imI : qi.imI = 1 := rfl
/-- Components of `i`. -/
@[simp] theorem qi_imJ : qi.imJ = 0 := rfl
/-- Components of `i`. -/
@[simp] theorem qi_imK : qi.imK = 0 := rfl
/-- Components of `j`. -/
@[simp] theorem qj_re : qj.re = 0 := rfl
/-- Components of `j`. -/
@[simp] theorem qj_imI : qj.imI = 0 := rfl
/-- Components of `j`. -/
@[simp] theorem qj_imJ : qj.imJ = 1 := rfl
/-- Components of `j`. -/
@[simp] theorem qj_imK : qj.imK = 0 := rfl

/-- `SU(2) = unitary ℍ` is the unit sphere of `ℍ`. -/
theorem mem_unitary_iff_norm_eq_one (x : ℍ[ℝ]) : x ∈ unitary ℍ[ℝ] ↔ ‖x‖ = 1 := by
  refine ⟨CStarRing.norm_of_mem_unitary, fun h ↦ Unitary.mem_iff.2 ?_⟩
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, normSq_eq_norm_mul_self, h, mul_one]
  exact ⟨Quaternion.coe_one, Quaternion.coe_one⟩

/-- `G` contains `i, j, k` and not `1`. -/
theorem pureImaginary_ijk :
    qi ∈ pureImaginary ∧ qj ∈ pureImaginary ∧ qk ∈ pureImaginary ∧
      (1 : ℍ[ℝ]) ∉ pureImaginary := by
  refine ⟨rfl, rfl, rfl, fun h ↦ ?_⟩
  have h1 : (1 : ℍ[ℝ]).re = 0 := h
  exact one_ne_zero h1

/-- `G` is Mathlib's `skewAdjoint ℍ[ℝ]` (the Lie algebra of the unitary group), as an additive
subgroup. -/
theorem pureImaginary_toAddSubgroup : pureImaginary.toAddSubgroup = skewAdjoint ℍ[ℝ] := by
  ext x
  exact (skewAdjoint.mem_iff.trans Quaternion.star_eq_neg).symm

/-- `i` is a unit vector and `i ⊥ j` for `(·,·)`. -/
theorem suTwoInner_i_i_i_j :
    suTwoInner ⟨qi, pureImaginary_ijk.1⟩ ⟨qi, pureImaginary_ijk.1⟩ = 1 ∧
      suTwoInner ⟨qi, pureImaginary_ijk.1⟩ ⟨qj, pureImaginary_ijk.2.1⟩ = 0 := by
  simp only [suTwoInner, LinearMap.compl₁₂_apply, Submodule.subtype_apply, innerₗ_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.inner_self, normSq_def']
    simp
  · rw [Quaternion.inner_def, Quaternion.re_mul]
    simp

/-- `⟨i, i⟩ = 1/(2π²)`. -/
theorem suTwoInnerNormalized_i_i :
    suTwoInnerNormalized ⟨qi, pureImaginary_ijk.1⟩ ⟨qi, pureImaginary_ijk.1⟩ = (2 * π ^ 2)⁻¹ := by
  rw [suTwoInnerNormalized, LinearMap.smul_apply, LinearMap.smul_apply, suTwoInner_i_i_i_j.1,
    smul_eq_mul, mul_one]

/-- `(·,·)` in coordinates: for pure imaginary `x`, `y` it is the dot product of the coefficients
of `i`, `j`, `k`. -/
theorem suTwoInner_eq_dot (x y : pureImaginary) :
    suTwoInner x y = (x : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imI + (x : ℍ[ℝ]).imJ * (y : ℍ[ℝ]).imJ +
      (x : ℍ[ℝ]).imK * (y : ℍ[ℝ]).imK := by
  have hx : (x : ℍ[ℝ]).re = 0 := x.2
  show inner ℝ (x : ℍ[ℝ]) (y : ℍ[ℝ]) = _
  rw [Quaternion.inner_def, Quaternion.re_mul, hx]
  simp

/-- `⟨·,·⟩` in coordinates: `⟨a i + b j + c k, a' i + b' j + c' k⟩ = (a a' + b b' + c c')/(2π²)`. -/
theorem suTwoInnerNormalized_eq_dot (x y : pureImaginary) :
    suTwoInnerNormalized x y = ((x : ℍ[ℝ]).imI * (y : ℍ[ℝ]).imI +
      (x : ℍ[ℝ]).imJ * (y : ℍ[ℝ]).imJ + (x : ℍ[ℝ]).imK * (y : ℍ[ℝ]).imK) / (2 * π ^ 2) := by
  rw [suTwoInnerNormalized, LinearMap.smul_apply, LinearMap.smul_apply, suTwoInner_eq_dot,
    smul_eq_mul, div_eq_inv_mul]

/-- `i`, `j`, `k` are orthonormal for `(·,·)`. -/
theorem suTwoInner_orthonormal :
    suTwoInner ⟨qj, pureImaginary_ijk.2.1⟩ ⟨qj, pureImaginary_ijk.2.1⟩ = 1 ∧
      suTwoInner ⟨qk, pureImaginary_ijk.2.2.1⟩ ⟨qk, pureImaginary_ijk.2.2.1⟩ = 1 ∧
      suTwoInner ⟨qi, pureImaginary_ijk.1⟩ ⟨qk, pureImaginary_ijk.2.2.1⟩ = 0 ∧
      suTwoInner ⟨qj, pureImaginary_ijk.2.1⟩ ⟨qk, pureImaginary_ijk.2.2.1⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [suTwoInner_eq_dot] <;> simp [qi, qj, qk]

/-- `⟨j, j⟩ = ⟨k, k⟩ = 1/(2π²)` and `⟨j, k⟩ = 0`. -/
theorem suTwoInnerNormalized_j_k :
    suTwoInnerNormalized ⟨qj, pureImaginary_ijk.2.1⟩ ⟨qj, pureImaginary_ijk.2.1⟩ =
        (2 * π ^ 2)⁻¹ ∧
      suTwoInnerNormalized ⟨qk, pureImaginary_ijk.2.2.1⟩ ⟨qk, pureImaginary_ijk.2.2.1⟩ =
        (2 * π ^ 2)⁻¹ ∧
      suTwoInnerNormalized ⟨qj, pureImaginary_ijk.2.1⟩ ⟨qk, pureImaginary_ijk.2.2.1⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [suTwoInnerNormalized_eq_dot] <;> simp [qj, qk]

/-- `⟨·,·⟩` is symmetric. -/
theorem suTwoInnerNormalized_comm (x y : pureImaginary) :
    suTwoInnerNormalized x y = suTwoInnerNormalized y x := by
  rw [suTwoInnerNormalized_eq_dot, suTwoInnerNormalized_eq_dot]
  ring

/-- `⟨·,·⟩` is positive definite. -/
theorem suTwoInnerNormalized_pos {x : pureImaginary} (hx : x ≠ 0) :
    0 < suTwoInnerNormalized x x := by
  rw [suTwoInnerNormalized_eq_dot]
  have hπ : 0 < 2 * π ^ 2 := mul_pos two_pos (pow_pos Real.pi_pos 2)
  refine div_pos ?_ hπ
  have hre : (x : ℍ[ℝ]).re = 0 := x.2
  by_contra hneg
  have hI := mul_self_nonneg (x : ℍ[ℝ]).imI
  have hJ := mul_self_nonneg (x : ℍ[ℝ]).imJ
  have hK := mul_self_nonneg (x : ℍ[ℝ]).imK
  have h1 : (x : ℍ[ℝ]).imI = 0 := mul_self_eq_zero.1 (by linarith)
  have h2 : (x : ℍ[ℝ]).imJ = 0 := mul_self_eq_zero.1 (by linarith)
  have h3 : (x : ℍ[ℝ]).imK = 0 := mul_self_eq_zero.1 (by linarith)
  exact hx (Subtype.ext (Quaternion.ext _ _ hre h1 h2 h3))

/-- `G` is closed under the commutator of `ℍ`: it is a Lie algebra. -/
theorem commutator_mem_pureImaginary {x y : ℍ[ℝ]} (hx : x ∈ pureImaginary)
    (hy : y ∈ pureImaginary) : x * y - y * x ∈ pureImaginary := by
  have hx' : x.re = 0 := hx
  have hy' : y.re = 0 := hy
  show (x * y - y * x).re = 0
  rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul, hx', hy']
  ring

/-- The bracket of `G` on the basis: `[i, j] = 2k`. -/
theorem commutator_qi_qj : qi * qj - qj * qi = (2 : ℝ) • qk := by
  have hk : qk.re = 0 ∧ qk.imI = 0 ∧ qk.imJ = 0 ∧ qk.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  ext
  · rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul, Quaternion.re_smul, hk.1]
    simp
  · rw [Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.imI_mul, Quaternion.imI_smul, hk.2.1]
    simp
  · rw [Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.imJ_mul, Quaternion.imJ_smul,
      hk.2.2.1]
    simp
  · rw [Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_mul, Quaternion.imK_smul,
      hk.2.2.2]
    simp
    norm_num

/-- `⟨·,·⟩` is invariant under the bracket: `⟨[x, y], z⟩ = ⟨x, [y, z]⟩`. -/
theorem suTwoInnerNormalized_commutator (x y z : pureImaginary) :
    suTwoInnerNormalized ⟨x * y - y * x, commutator_mem_pureImaginary x.2 y.2⟩ z =
      suTwoInnerNormalized x ⟨y * z - z * y, commutator_mem_pureImaginary y.2 z.2⟩ := by
  have hx : (x : ℍ[ℝ]).re = 0 := x.2
  have hy : (y : ℍ[ℝ]).re = 0 := y.2
  have hz : (z : ℍ[ℝ]).re = 0 := z.2
  rw [suTwoInnerNormalized_eq_dot, suTwoInnerNormalized_eq_dot]
  congr 1
  simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, hx, hy, hz]
  ring

/-- The real part of a product of quaternions does not depend on the order. -/
theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- The adjoint action of `SU(2)` preserves `G`. -/
theorem conj_mem_pureImaginary (u : unitary ℍ[ℝ]) {x : ℍ[ℝ]} (hx : x ∈ pureImaginary) :
    (u : ℍ[ℝ]) * x * star (u : ℍ[ℝ]) ∈ pureImaginary := by
  show ((u : ℍ[ℝ]) * x * star (u : ℍ[ℝ])).re = 0
  rw [re_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  exact hx

/-- `⟨·,·⟩` is invariant under the adjoint action of `SU(2)`: `⟨u x u⁻¹, u y u⁻¹⟩ = ⟨x, y⟩`. -/
theorem suTwoInnerNormalized_conj (u : unitary ℍ[ℝ]) (x y : pureImaginary) :
    suTwoInnerNormalized ⟨(u : ℍ[ℝ]) * x * star (u : ℍ[ℝ]), conj_mem_pureImaginary u x.2⟩
      ⟨(u : ℍ[ℝ]) * y * star (u : ℍ[ℝ]), conj_mem_pureImaginary u y.2⟩ =
        suTwoInnerNormalized x y := by
  have h1 : star (u : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 := Unitary.star_mul_self_of_mem u.2
  have e : (u : ℍ[ℝ]) * x * star (u : ℍ[ℝ]) *
      star ((u : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) =
        (u : ℍ[ℝ]) * ((x : ℍ[ℝ]) * star (y : ℍ[ℝ])) * star (u : ℍ[ℝ]) := by
    rw [star_mul, star_mul, star_star]
    calc (u : ℍ[ℝ]) * x * star (u : ℍ[ℝ]) * ((u : ℍ[ℝ]) * (star (y : ℍ[ℝ]) * star (u : ℍ[ℝ])))
        = (u : ℍ[ℝ]) * x * (star (u : ℍ[ℝ]) * (u : ℍ[ℝ])) *
            (star (y : ℍ[ℝ]) * star (u : ℍ[ℝ])) := by simp only [mul_assoc]
      _ = (u : ℍ[ℝ]) * ((x : ℍ[ℝ]) * star (y : ℍ[ℝ])) * star (u : ℍ[ℝ]) := by
          rw [h1, mul_one]
          simp only [mul_assoc]
  show (2 * π ^ 2)⁻¹ • inner ℝ ((u : ℍ[ℝ]) * x * star (u : ℍ[ℝ]))
    ((u : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) = (2 * π ^ 2)⁻¹ • inner ℝ (x : ℍ[ℝ]) (y : ℍ[ℝ])
  rw [Quaternion.inner_def, Quaternion.inner_def, e, re_mul_comm, ← mul_assoc, h1, one_mul]

/-- `G` has dimension `3`. -/
theorem finrank_pureImaginary : Module.finrank ℝ pureImaginary = 3 := by
  let e : pureImaginary ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![(x : ℍ[ℝ]).imI, (x : ℍ[ℝ]).imJ, (x : ℍ[ℝ]).imK]
      map_add' := fun x y => by
        funext i
        fin_cases i <;> rfl
      map_smul' := fun c x => by
        funext i
        fin_cases i <;> simp
      invFun := fun v => ⟨(⟨0, v 0, v 1, v 2⟩ : ℍ[ℝ,-1,0,-1]), rfl⟩
      left_inv := fun x => Subtype.ext (Quaternion.ext _ _ (Eq.symm x.2) rfl rfl rfl)
      right_inv := fun v => by
        funext i
        fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The discontinuous map `ℝ → {±1} ⊂ SU(2)`, `t ↦ 1` for `t ≥ 0` and `-1` otherwise. -/
def stepMap : unitary (ℝ → ℍ[ℝ]) :=
  ⟨fun t ↦ if 0 ≤ t then 1 else -1, Unitary.mem_iff.2 ⟨funext fun t ↦ by
    by_cases h : 0 ≤ t <;> simp [h], funext fun t ↦ by by_cases h : 0 ≤ t <;> simp [h]⟩⟩

/-- A gauge transformation is smooth: the sign map `ℝ → SU(2)` is not one. -/
theorem stepMap_not_mem_suTwoGaugeGroup : stepMap ∉ suTwoGaugeGroup 𝓘(ℝ, ℝ) ℝ := by
  intro h
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ ((stepMap : unitary (ℝ → ℍ[ℝ])) : ℝ → ℍ[ℝ]) := h
  have hc : Continuous fun t ↦ ((stepMap : unitary (ℝ → ℍ[ℝ])) : ℝ → ℍ[ℝ]) t |>.re :=
    Quaternion.continuous_re.comp hs.continuous
  obtain ⟨t, ht⟩ := intermediate_value_univ (-1 : ℝ) 0 hc
    (show (0 : ℝ) ∈ Icc _ _ by norm_num [stepMap])
  by_cases h0 : 0 ≤ t <;> simp [stepMap, h0] at ht

/-- The circle subgroup `t ↦ cos t + sin t · i`. -/
def rotI (t : ℝ) : ℍ[ℝ] := Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qi

/-- `|cos t + sin t · i|² = 1`. -/
theorem normSq_rotI (t : ℝ) : normSq (rotI t) = 1 := by
  have h1 : (rotI t).re = Real.cos t := by simp [rotI]
  have h2 : (rotI t).imI = Real.sin t := by simp [rotI]
  have h3 : (rotI t).imJ = 0 := by simp [rotI]
  have h4 : (rotI t).imK = 0 := by simp [rotI]
  rw [normSq_def']
  change (rotI t).re ^ 2 + (rotI t).imI ^ 2 + (rotI t).imJ ^ 2 + (rotI t).imK ^ 2 = 1
  rw [h1, h2, h3, h4]
  linear_combination Real.cos_sq_add_sin_sq t

/-- The circle subgroup as a gauge transformation of `ℝ`. -/
def rotGauge : suTwoGaugeGroup 𝓘(ℝ, ℝ) ℝ :=
  ⟨⟨rotI, Unitary.mem_iff.2 ⟨funext fun t ↦ by
      change star (rotI t) * rotI t = 1
      rw [Quaternion.star_mul_self, normSq_rotI, Quaternion.coe_one],
    funext fun t ↦ by
      change rotI t * star (rotI t) = 1
      rw [Quaternion.self_mul_star, normSq_rotI, Quaternion.coe_one]⟩⟩,
    contMDiff_iff_contDiff.2 <|
      (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)⟩

/-- The gauge transform `0^g = g⁻¹ dg` of the trivial connection by `g(t) = cos t + sin t · i` is
`i dt` at `t = 0` (the sign of `g⁻¹ dg`; `g` is abelian with `g(0) = 1`, so the side is not tested
here). -/
theorem suTwoGaugeAct_rotGauge_zero : suTwoGaugeAct 𝓘(ℝ, ℝ) ℝ rotGauge 0 0 (1 : ℝ) = qi := by
  have hd : HasDerivAt rotI (-Real.sin 0 • (1 : ℍ[ℝ]) + Real.cos 0 • qi) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add ((Real.hasDerivAt_sin 0).smul_const qi)
  show star (rotI 0) * ((0 : ℍ[ℝ]) * rotI 0 +
    @id ℍ[ℝ] (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) rotI 0 (1 : ℝ))) = qi
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  simp [rotI]
  exact one_smul ℝ qi

/-- `Ω¹(ℝ, G)` admits the constant form `v ↦ v • i`. -/
theorem smulRight_qi_mem_suTwoForms :
    (fun _ : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight qi) ∈ suTwoForms 𝓘(ℝ, ℝ) ℝ := by
  refine ⟨?_, fun _ (v : ℝ) ↦ ?_⟩
  · have h := ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).contMDiff (n := ∞)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := ∞))
    exact (ContDiff.contMDiff (contDiff_snd.smul (contDiff_const (c := qi)))).comp h
  · show (v • qi).re = 0
    rw [re_smul]
    exact mul_zero v

/-- `Ω¹(ℝ, G)` excludes the smooth form `v ↦ v • 1`, whose values are not pure imaginary. -/
theorem smulRight_one_not_mem_suTwoForms :
    (fun _ : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])) ∉ suTwoForms 𝓘(ℝ, ℝ) ℝ := by
  intro h
  have h1 : ((1 : ℝ) • (1 : ℍ[ℝ])).re = 0 := h.2 0 (1 : ℝ)
  rw [one_smul] at h1
  exact one_ne_zero h1

/-- The form `sign(x) i dx` on `ℝ`, whose coefficient jumps at `0`. -/
def stepForm (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((if 0 ≤ x then (1 : ℝ) else -1) • qi)

/-- The coefficient of `i` in `sign(x) i dx`. -/
theorem stepForm_apply_one_imI (x : ℝ) :
    (stepForm x (1 : ℝ)).imI = if 0 ≤ x then 1 else -1 := by
  show ((1 : ℝ) • ((if 0 ≤ x then (1 : ℝ) else -1) • qi)).imI = _
  rw [one_smul, Quaternion.imI_smul, qi_imI, smul_eq_mul, mul_one]

/-- A form of `Ω¹(ℝ, G)` is smooth: `sign(x) i dx`, with pure imaginary values and a coefficient
that is not continuous, is not one. -/
theorem stepForm_not_mem_suTwoForms : stepForm ∉ suTwoForms 𝓘(ℝ, ℝ) ℝ := by
  intro h
  have hs : Continuous fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ stepForm v.1 v.2 := h.1.continuous
  have hsec : Continuous fun x : ℝ ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (x, 1) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc : Continuous fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else -1 :=
    (Quaternion.continuous_imI.comp (hs.comp hsec)).congr stepForm_apply_one_imI
  obtain ⟨t, ht⟩ := intermediate_value_univ (-1 : ℝ) 0 hc
    (show (0 : ℝ) ∈ Icc _ _ by norm_num)
  by_cases h0 : 0 ≤ t <;> simp [h0] at ht

/-- A surface: on the plane `ℝ²`, `Ω¹(ℝ², G)` contains the constant form `i dx`. -/
theorem smulRight_qi_mem_suTwoForms_plane :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.proj (0 : Fin 2)).smulRight qi) ∈
      suTwoForms (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨?_, fun _ (v : EuclideanSpace ℝ (Fin 2)) ↦ ?_⟩
  · have h := (((𝓡 2).prod (𝓡 2)).contMDiff (n := ∞)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 2) (n := ∞))
    exact (ContDiff.contMDiff (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_snd).smul (contDiff_const (c := qi)))).comp h
  · show (v 0 • qi).re = 0
    rw [re_smul]
    exact mul_zero _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The constant gauge transformation with value `u`. -/
def constGauge (u : unitary ℍ[ℝ]) : suTwoGaugeGroup I S :=
  ⟨⟨fun _ ↦ (u : ℍ[ℝ]), Unitary.mem_iff.2 ⟨funext fun _ ↦ Unitary.star_mul_self_of_mem u.2,
    funext fun _ ↦ Unitary.mul_star_self_of_mem u.2⟩⟩, contMDiff_const⟩

/-- A constant gauge transformation `u` acts by `a ↦ u⁻¹ a u` (a right action). -/
theorem suTwoGaugeAct_constGauge (u : unitary ℍ[ℝ]) (a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ])
    (x : S) (v : TangentSpace I x) :
    suTwoGaugeAct I S (constGauge u) a x v = star (u : ℍ[ℝ]) * a x v * u := by
  show star (u : ℍ[ℝ]) * (a x v * u +
    @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun _ : S ↦ (u : ℍ[ℝ])) x v)) = _
  simp [mul_assoc]
  exact Or.inl rfl

/-- The gauge action on a tangent vector: `a^g (v) = g⁻¹ (a(v) g + dg(v))`. -/
theorem suTwoGaugeAct_apply (g : suTwoGaugeGroup I S) (a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ])
    (x : S) (v : TangentSpace I x) :
    suTwoGaugeAct I S g a x v = star (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x) *
      (a x v * ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x +
        @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x v)) :=
  rfl

/-- A gauge transformation takes values in the unit quaternions. -/
theorem star_mul_self_gauge (g : suTwoGaugeGroup I S) (x : S) :
    star (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x) * ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x = 1 :=
  congrFun (Unitary.star_mul_self_of_mem (g : unitary (S → ℍ[ℝ])).2) x

/-- A gauge transformation is differentiable. -/
theorem hasMFDerivAt_gauge (g : suTwoGaugeGroup I S) (x : S) :
    HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x
      (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x) :=
  ((g.2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ _).mdifferentiable (by simp) x).hasMFDerivAt

/-- The algebra behind the right action law. -/
theorem gauge_mul_aux (G K A DG DK : ℍ[ℝ]) (hu : star G * G = 1) :
    star K * star G * (A * (G * K) + (G * DK + DG * K)) =
      star K * (star G * (A * G + DG) * K + DK) := by
  have h1 : star G * (G * DK) = DK := by rw [← mul_assoc, hu, one_mul]
  calc star K * star G * (A * (G * K) + (G * DK + DG * K))
      = star K * (star G * (A * G + DG) * K + star G * (G * DK)) := by noncomm_ring
    _ = _ := by rw [h1]

/-- The trivial gauge transformation acts trivially. -/
theorem suTwoGaugeAct_one (a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ]) :
    suTwoGaugeAct I S 1 a = a := by
  funext x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [suTwoGaugeAct_apply]
  have h1 : (((1 : suTwoGaugeGroup I S) : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) = fun _ ↦ (1 : ℍ[ℝ]) :=
    rfl
  rw [h1, mfderiv_const]
  show star (1 : ℍ[ℝ]) * (a x v * 1 + 0) = a x v
  simp

/-- The gauge action is a right action: `a^(gh) = (a^g)^h`. -/
theorem suTwoGaugeAct_mul (g h : suTwoGaugeGroup I S) (a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ]) :
    suTwoGaugeAct I S (g * h) a = suTwoGaugeAct I S h (suTwoGaugeAct I S g a) := by
  funext x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [suTwoGaugeAct_apply, suTwoGaugeAct_apply, suTwoGaugeAct_apply]
  have hgh : (((g * h : suTwoGaugeGroup I S) : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) =
      ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) * ((h : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) := rfl
  have hd := ((hasMFDerivAt_gauge g x).mul' (hasMFDerivAt_gauge h x)).mfderiv
  rw [hgh, hd]
  have hu := star_mul_self_gauge g x
  simp only [Pi.mul_apply, star_mul, id]
  exact gauge_mul_aux _ _ _ _ _ hu

/-- Quaternion conjugation as a continuous real-linear map. -/
def starCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap (LinearMap.mk (R := ℝ) ⟨(star : ℍ[ℝ] → ℍ[ℝ]), star_add⟩
    fun c x ↦ by simp only [Quaternion.star_smul, RingHom.id_apply])

/-- The Maurer–Cartan term `g⁻¹ dg` of a gauge transformation has values in `G`: differentiating
`ḡ g = 1` gives `ḡ dg(v) + \overline{dg(v)} g = 0`. -/
theorem star_gauge_mul_mfderiv (g : suTwoGaugeGroup I S) (x : S) (v : TangentSpace I x) :
    star (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x) *
        @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x v) +
      star (@id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x v)) *
        ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x = 0 := by
  have hstar : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) (starCLM ∘ ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ])) x
      (starCLM.comp (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x)) :=
    HasMFDerivAt.comp x starCLM.hasMFDerivAt (hasMFDerivAt_gauge g x)
  have hprod := hstar.mul' (hasMFDerivAt_gauge g x)
  have hconst : (starCLM ∘ ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ])) *
      ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) = fun _ ↦ (1 : ℍ[ℝ]) :=
    funext fun y ↦ star_mul_self_gauge g y
  rw [hconst] at hprod
  have h0 := hasMFDerivAt_unique hprod (hasMFDerivAt_const (1 : ℍ[ℝ]) x)
  exact congrArg (fun f : TangentSpace I x →L[ℝ] ℍ[ℝ] ↦ f v) h0

/-- The gauge action preserves `Ω¹(Σ, G)`. -/
theorem suTwoGaugeAct_mem_suTwoForms_of_mem [IsManifold I ∞ S] (g : suTwoGaugeGroup I S)
    {a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ]} (ha : a ∈ suTwoForms I S) :
    suTwoGaugeAct I S g a ∈ suTwoForms I S := by
  refine ⟨?_, fun x v ↦ ?_⟩
  · have hG : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : TangentBundle I S ↦ ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) p.1) :=
      (g.2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ _).comp (Bundle.contMDiff_proj (TangentSpace I))
    have hD : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : TangentBundle I S ↦
        @id ℍ[ℝ] (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) p.1 p.2)) := by
      have h1 := (g.2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ _).contMDiff_tangentMap (m := ∞) le_rfl
      have h2 := ((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])).contMDiff (n := ∞)).comp
        (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℍ[ℝ])) (n := ∞))
      exact ((contDiff_snd (𝕜 := ℝ) (E := ℍ[ℝ]) (F := ℍ[ℝ])).contMDiff.comp h2).comp h1
    have hstar : ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : TangentBundle I S ↦ star (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) p.1)) :=
      starCLM.contDiff.comp_contMDiff hG
    exact contDiff_mul.comp_contMDiff
      (hstar.prodMk_space ((contDiff_mul.comp_contMDiff (ha.1.prodMk_space hG)).add hD))
  · rw [suTwoGaugeAct_apply, ← Quaternion.star_eq_neg]
    have hA : star (a x v) = -a x v := Quaternion.star_eq_neg.2 (ha.2 x v)
    have hs := star_gauge_mul_mfderiv g x v
    rw [star_mul, star_add, star_mul, star_star, hA, mul_add, add_mul, eq_neg_of_add_eq_zero_right hs]
    noncomm_ring

/-- The non-abelian gauge transformation `g(t) = j (cos t + sin t · i)` of `ℝ`. -/
def jRotGauge : suTwoGaugeGroup 𝓘(ℝ, ℝ) ℝ :=
  ⟨(constGauge (I := 𝓘(ℝ, ℝ)) (S := ℝ) ⟨qj, Unitary.mem_iff.2 ⟨by
      rw [Quaternion.star_mul_self, normSq_def']; simp, by
      rw [Quaternion.self_mul_star, normSq_def']; simp⟩⟩ : unitary (ℝ → ℍ[ℝ])) *
    (rotGauge : unitary (ℝ → ℍ[ℝ])),
    (suTwoGaugeGroup 𝓘(ℝ, ℝ) ℝ).mul_mem (constGauge _).2 rotGauge.2⟩

/-- `jRotGauge` is `t ↦ j (cos t + sin t · i)`. -/
theorem jRotGauge_apply (t : ℝ) :
    ((jRotGauge : unitary (ℝ → ℍ[ℝ])) : ℝ → ℍ[ℝ]) t = qj * rotI t := rfl

/-- The derivative of `t ↦ j (cos t + sin t · i)` at `t = 0`. -/
theorem hasDerivAt_jRot :
    HasDerivAt (fun t ↦ qj * rotI t) (qj * (-Real.sin 0 • (1 : ℍ[ℝ]) + Real.cos 0 • qi)) 0 :=
  (((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
    ((Real.hasDerivAt_sin 0).smul_const qi)).const_mul qj

/-- The side of the Maurer–Cartan term: for `g(t) = j (cos t + sin t · i)`, `0^g = g⁻¹ dg` is
`i dt` at `t = 0`, while `dg g⁻¹` there is `-i dt`. -/
theorem suTwoGaugeAct_jRotGauge_zero :
    suTwoGaugeAct 𝓘(ℝ, ℝ) ℝ jRotGauge 0 0 (1 : ℝ) = qi := by
  show star (qj * rotI 0) * ((0 : ℍ[ℝ]) * (qj * rotI 0) +
    @id ℍ[ℝ] (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun t ↦ qj * rotI t) 0 (1 : ℝ))) = qi
  rw [mfderiv_eq_fderiv, hasDerivAt_jRot.hasFDerivAt.fderiv]
  change star (qj * rotI 0) * ((0 : ℍ[ℝ]) * (qj * rotI 0) +
    (1 : ℝ) • (qj * (-Real.sin 0 • (1 : ℍ[ℝ]) + Real.cos 0 • qi))) = qi
  simp only [rotI, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add,
    zero_mul]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

variable (S) (x₀ : S)

/-- Conjugate representations define the same point of `M(Σ, SU(2))`. -/
theorem moduliSpaceSU2_conj (ρ : FundamentalGroup S x₀ →* unitary ℍ[ℝ]) (u : unitary ℍ[ℝ]) :
    @Eq (ModuliSpaceSU2 S x₀) (Quotient.mk _ ((MulAut.conj u).toMonoidHom.comp ρ))
      (Quotient.mk _ ρ) :=
  Quotient.sound ⟨u⁻¹, fun γ ↦ by
    show ρ γ = u⁻¹ * (u * ρ γ * u⁻¹) * u⁻¹⁻¹
    group⟩

/-- The class of the trivial representation (the trivial connection) contains only it. -/
theorem moduliSpaceSU2_eq_one (ρ : FundamentalGroup S x₀ →* unitary ℍ[ℝ])
    (h : @Eq (ModuliSpaceSU2 S x₀) (Quotient.mk _ ρ) (Quotient.mk _ 1)) : ρ = 1 := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact MonoidHom.ext fun γ ↦ conj_eq_one_iff.1 (hg γ).symm

/-- For a simply connected space (a point), `M(·, SU(2))` is a single point. -/
theorem moduliSpaceSU2_unit : Subsingleton (ModuliSpaceSU2 Unit ()) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun ρ σ ↦ by
    rw [show ρ = σ from MonoidHom.ext fun γ ↦ by rw [Subsingleton.elim γ 1, map_one, map_one]]⟩

/-- The sphere `S²`, the closed surface of genus `0`: it is simply connected, so `M(S², SU(2))`
is a single point. -/
theorem moduliSpaceSU2_sphere (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Subsingleton (ModuliSpaceSU2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun ρ σ ↦ by
    rw [show ρ = σ from MonoidHom.ext fun γ ↦ by rw [Subsingleton.elim γ 1, map_one, map_one]]⟩

/-- The representation of `π₁(S¹ × S¹) = ℤ × ℤ` in `SU(2)` sending the first generator to `u`
and the second to `1`. -/
def torusRep (u : unitary ℍ[ℝ]) : FundamentalGroup (Circle × Circle) (1, 1) →* unitary ℍ[ℝ] :=
  ((zpowersHom (unitary ℍ[ℝ]) u).comp (MonoidHom.fst _ _)).comp
    (FundamentalGroup.torusEquiv 1 1).toMonoidHom

/-- The value of `torusRep u` on the first generator is `u`. -/
theorem torusRep_apply_symm (u : unitary ℍ[ℝ]) :
    torusRep u ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)) = u := by
  show zpowersHom (unitary ℍ[ℝ]) u ((FundamentalGroup.torusEquiv 1 1)
    ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))).1 = u
  rw [MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The torus `S¹ × S¹`, the closed surface of genus `1`: `M(S¹ × S¹, SU(2))` is not a single
point, since the representation sending the first generator of `π₁ = ℤ × ℤ` to `-1` is not
conjugate to the trivial one. -/
theorem not_subsingleton_moduliSpaceSU2_torus :
    ¬ Subsingleton (ModuliSpaceSU2 (Circle × Circle) (1, 1)) := by
  intro h
  have h1 : torusRep (-1) = 1 :=
    moduliSpaceSU2_eq_one (Circle × Circle) (1, 1) (torusRep (-1)) (h.elim _ _)
  have h2 := torusRep_apply_symm (-1)
  rw [h1, MonoidHom.one_apply] at h2
  have h3 : ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re :=
    congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) h2
  have h4 : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := rfl
  rw [h4] at h3
  norm_num at h3

/-- The unit quaternion `i`, as an element of `SU(2)`. -/
def unitaryI : unitary ℍ[ℝ] :=
  ⟨qi, Unitary.mem_iff.2 ⟨by rw [Quaternion.star_mul_self, normSq_def']; simp, by
    rw [Quaternion.self_mul_star, normSq_def']; simp⟩⟩

/-- The unit quaternion `j`, as an element of `SU(2)`. -/
def unitaryJ : unitary ℍ[ℝ] :=
  ⟨qj, Unitary.mem_iff.2 ⟨by rw [Quaternion.star_mul_self, normSq_def']; simp, by
    rw [Quaternion.self_mul_star, normSq_def']; simp⟩⟩

/-- `j i j⁻¹ = i⁻¹` in `SU(2)`. -/
theorem unitaryJ_mul_unitaryI : unitaryJ * unitaryI * unitaryJ⁻¹ = unitaryI⁻¹ := by
  refine Subtype.ext ?_
  show qj * qi * star qj = star qi
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- Conjugating `torusRep u` by `g` gives `torusRep (g u g⁻¹)`. -/
theorem conj_comp_torusRep (g u : unitary ℍ[ℝ]) :
    (MulAut.conj g).toMonoidHom.comp (torusRep u) = torusRep (g * u * g⁻¹) := by
  refine MonoidHom.ext fun γ ↦ ?_
  simp only [torusRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    zpowersHom_apply, conj_zpow]

/-- The quotient is by conjugation in the non-abelian group `SU(2)`: on the torus the
representations sending the first generator to `i` and to `i⁻¹ = -i` are different, but they are
conjugate by `j` and give one point of `M(S¹ × S¹, SU(2))`. -/
theorem moduliSpaceSU2_torus_unitaryI :
    torusRep unitaryI ≠ torusRep unitaryI⁻¹ ∧
      @Eq (ModuliSpaceSU2 (Circle × Circle) (1, 1)) (Quotient.mk _ (torusRep unitaryI))
        (Quotient.mk _ (torusRep unitaryI⁻¹)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : unitaryI = unitaryI⁻¹ := by
      have h2 := congrArg (fun ρ : FundamentalGroup (Circle × Circle) (1, 1) →* unitary ℍ[ℝ] ↦
        ρ ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))) h
      simpa only [torusRep_apply_symm] using h2
    have h3 : qi.imI = (star qi).imI := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).imI) h1
    norm_num at h3
  · rw [← unitaryJ_mul_unitaryI, ← conj_comp_torusRep]
    exact (moduliSpaceSU2_conj (Circle × Circle) (1, 1) (torusRep unitaryI) unitaryJ).symm

/-- For `λ = id : ℤˣ → ℤˣ` and `ρ` trivial, `(λ.ρ)(-1) = -1`. -/
theorem signTwist_id_one : signTwist (MonoidHom.id ℤˣ) 1 (-1) = -1 := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  show (if (-1 : ℤˣ) = 1 then (1 : unitary ℍ[ℝ]) else -1) = -1
  rw [if_neg hne]

/-- The trivial class acts trivially. -/
theorem signTwist_one {Γ : Type*} [Group Γ] (ρ : Γ →* unitary ℍ[ℝ]) : signTwist 1 ρ = ρ :=
  MonoidHom.ext fun γ ↦ by simp [signTwist]

/-- `λ.(λ.ρ) = ρ`: `H¹(Σ; ℤ₂)` acts through a group of exponent 2. -/
theorem signTwist_signTwist {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) (ρ : Γ →* unitary ℍ[ℝ]) :
    signTwist χ (signTwist χ ρ) = ρ :=
  MonoidHom.ext fun γ ↦ by by_cases h : χ γ = 1 <;> simp [signTwist, h]

/-- `M(Σ, SO(3))` is a quotient of `M(Σ, SU(2))` by `H¹(Σ; ℤ₂)`: the points of `M(Σ, SO(3))`
given by `ρ` and by `λ.ρ` coincide. -/
theorem signTwist_mem_moduliSpaceSO3 (χ : FundamentalGroup S x₀ →* ℤˣ)
    (ρ : FundamentalGroup S x₀ →* unitary ℍ[ℝ]) :
    (⟨CharacterVariety.repClass ((QuotientGroup.mk' _).comp (signTwist χ ρ)),
        CharacterVariety.repClass (signTwist χ ρ), rfl⟩ : moduliSpaceSO3 S x₀) =
      ⟨CharacterVariety.repClass ((QuotientGroup.mk' _).comp ρ), CharacterVariety.repClass ρ,
        rfl⟩ := by
  have hc : (-1 : unitary ℍ[ℝ]) ∈ Subgroup.center (unitary ℍ[ℝ]) :=
    Subgroup.mem_center_iff.2 fun z ↦ by simp
  have hm : ∀ x : unitary ℍ[ℝ], QuotientGroup.mk' (Subgroup.center (unitary ℍ[ℝ])) (-x) =
      QuotientGroup.mk' _ x := fun x ↦ by
    rw [← neg_one_mul x, map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hc,
      one_mul]
  refine Subtype.ext (congrArg CharacterVariety.repClass (MonoidHom.ext fun γ ↦ ?_))
  show QuotientGroup.mk' _ (if χ γ = 1 then ρ γ else -ρ γ) = QuotientGroup.mk' _ (ρ γ)
  split_ifs
  · rfl
  · exact hm _

/-- Every point of `M(Σ, SO(3))` is the image of a representation into `SU(2)` (the trivial
`SO(3)`-bundle: no `w₂ ≠ 0` component). -/
theorem moduliSpaceSO3_lift (x) (hx : x ∈ moduliSpaceSO3 S x₀) :
    ∃ ρ : FundamentalGroup S x₀ →* unitary ℍ[ℝ],
      x = Quotient.mk _ ((QuotientGroup.mk' _).comp ρ) := by
  obtain ⟨y, rfl⟩ := hx
  induction y using Quotient.inductionOn with
  | h ρ => exact ⟨ρ, rfl⟩

/-- The trivial flat connection: the class of the trivial representation lies in `M(Σ, SO(3))`. -/
theorem repClass_one_mem_moduliSpaceSO3 : CharacterVariety.repClass 1 ∈ moduliSpaceSO3 S x₀ :=
  ⟨CharacterVariety.repClass 1, congrArg CharacterVariety.repClass (MonoidHom.comp_one _)⟩

/-- Membership on representatives: the class of `ρ̄ : π₁ → SO(3)` lies in `M(Σ, SO(3))` iff `ρ̄`
itself lifts to `SU(2)` (a conjugate of a lift is a lift). -/
theorem repClass_mem_moduliSpaceSO3_iff
    (ρ' : FundamentalGroup S x₀ →* unitary ℍ[ℝ] ⧸ Subgroup.center (unitary ℍ[ℝ])) :
    CharacterVariety.repClass ρ' ∈ moduliSpaceSO3 S x₀ ↔
      ∃ ρ : FundamentalGroup S x₀ →* unitary ℍ[ℝ], ρ' = (QuotientGroup.mk' _).comp ρ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨ρ, hρ⟩ ↦ ⟨CharacterVariety.repClass ρ, hρ ▸ rfl⟩⟩
  induction y using Quotient.inductionOn with
  | h σ =>
    obtain ⟨g, hg⟩ := Quotient.exact hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (unitary ℍ[ℝ])) g
    refine ⟨(MulAut.conj g).toMonoidHom.comp σ, MonoidHom.ext fun γ ↦ ?_⟩
    rw [hg γ]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv]

/-- The standard orientation of the plane `ℝ²` (preferred chart the identity, sign `+1`). -/
def planeOrientation : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y => by
    have hd : tangentCoordChange (𝓡 2) x y y = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, show (extChartAt (𝓡 2) y ∘ (extChartAt (𝓡 2) x).symm) = id
        from rfl, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
    rw [hd]
    simp

/-- The determinant form of `ℝ²` in the standard basis, as a continuous alternating map. -/
def detForm : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det with
    cont := by
      have h : ∀ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
        intro v
        rw [Module.Basis.det_apply, Matrix.det_fin_two]
        simp only [Fin.isValue, Module.Basis.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      refine Continuous.congr ?_ fun v ↦ (h v).symm
      fun_prop }

/-- The determinant form is `1` on the standard frame. -/
theorem detForm_single : detForm (fun i ↦ EuclideanSpace.single i 1) = 1 := by
  have : (fun i : Fin 2 ↦ (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    funext i
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _ = 1
  rw [this, Module.Basis.det_self]

/-- The chart transitions of the model space `ℝ²` are the identity. -/
theorem tangentCoordChange_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange (𝓡 2) x y y = ContinuousLinearMap.id ℝ _ := by
  rw [tangentCoordChange_def, show (extChartAt (𝓡 2) y ∘ (extChartAt (𝓡 2) x).symm) = id
    from rfl, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]

/-- The oriented-volume carrier is inhabited: `ℝ²` with its standard orientation carries Lebesgue
measure with the determinant form. -/
theorem nonempty_orientedVolumeN_plane :
    Nonempty (ChernSimons.OrientedVolumeN 2 (𝓡 2) (EuclideanSpace ℝ (Fin 2)) planeOrientation) :=
  ⟨{ μ := volume
     ν := fun _ ↦ detForm
     pos := fun x ↦ by
       show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * detForm _
       rw [detForm_single]
       norm_num
     map_chart := fun x ↦ by
       simp only [extChartAt_model_space_eq_id, chartAt_self_eq, PartialEquiv.refl_target,
         PartialEquiv.refl_symm, PartialEquiv.refl_coe, OpenPartialHomeomorph.refl_partialEquiv,
         id, tangentCoordChange_plane, ContinuousLinearMap.id_apply, Measure.restrict_univ,
         Measure.map_id]
       show volume.restrict univ = volume.withDensity fun _ ↦
         ENNReal.ofReal |detForm fun i ↦ EuclideanSpace.single i 1|
       rw [detForm_single, abs_one, ENNReal.ofReal_one, Measure.restrict_univ]
       exact withDensity_one.symm
     continuousOn_chart := fun x ↦ by
       simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id,
         tangentCoordChange_plane, ContinuousLinearMap.id_apply]
       exact continuousOn_const }⟩

variable {S} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [MeasurableSpace S] {o : HQFT.ManifoldOrientation (𝓡 2) S}

/-- For a real 2-form read on a frame the integral is `∫_Σ (f(e)/ν(e)) dμ`, `e = (∂₁, ∂₂)`. -/
theorem integral_frame (A : ChernSimons.OrientedVolumeN 2 (𝓡 2) S o)
    (f : ∀ x : S, (Fin 2 → TangentSpace (𝓡 2) x) → ℝ) :
    A.integral f = ∫ x, f x (fun i ↦ EuclideanSpace.single i 1) /
      A.ν x (fun i ↦ EuclideanSpace.single i 1) ∂A.μ := by
  simp only [ChernSimons.OrientedVolumeN.integral, smul_eq_mul, div_eq_inv_mul]

/-- The area form integrates to the total area: `∫_Σ ν = μ(Σ)` for finite `μ`. -/
theorem integral_ν_eq_measure_univ (A : ChernSimons.OrientedVolumeN 2 (𝓡 2) S o)
    [IsFiniteMeasure A.μ] :
    A.integral (fun x e ↦ A.ν x ![e 0, e 1]) = (A.μ univ).toReal := by
  have h : ∀ x, A.ν x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] /
      A.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 := fun x ↦ by
    have hne : A.ν x (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := fun h0 ↦ by
      have := A.pos x
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have hv : (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :
        Fin 2 → TangentSpace (𝓡 2) x) = fun i ↦ EuclideanSpace.single i 1 :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [hv, div_self hne]
  simp only [integral_frame, h, integral_const, smul_eq_mul, mul_one,
    Measure.real]

end FlatConnection.Sanity
