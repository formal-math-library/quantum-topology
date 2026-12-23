/-
Two-dimensional weight modules of the unrolled quantum group at `q = i` in a basis adapted to
the braiding.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.Lemmas.CGP.QPowTwo
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink

/-!
# Modes: the modules `V_α` and their duals at `r = 2`

At `r = 2` (`q = i`) the module `V_α` and its dual are two-dimensional.  Each has a highest
weight vector `vac`, of weight `μ`, and a vector `eps` of weight `μ - 2` with `E eps = vac`; then
`F vac = ((q ^ μ - q ^ (-μ)) / (q - q⁻¹)) eps`.  Such a pair is called a *mode* of weight `μ`
here.  In the bases of two modes the braiding and its inverse are given by four monomials in
`q ^ (μ ν / 2)`, `q ^ μ` and `q ^ ν`.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.IsMode`: a mode of weight `μ` of a weight module.
* `QuantumGroup.UnrolledSl2.WeightModuleB.modeCoeff`: the number `(q ^ α + q ^ (-α)) / 2`.

## Main statements

* `IsMode.braiding_hom_*`, `IsMode.braiding_inv_*`: the braiding on two modes.
* `isMode_typicalModule`, `isMode_rightDual_typicalModule`: the modes of `V_α` and of its dual.
* `coevaluation_typicalModule_two`, `twist_hom_app_typicalModule_two`, …: the coevaluation and
  the twist.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-! ### Scalars at `r = 2` -/

/-- `{1} = 2 i` at `r = 2`. -/
theorem qBrace_two_one : CGP.qBrace 2 1 = 2 * Complex.I := by
  unfold CGP.qBrace
  rw [CGP.qPow_two_one_eq_I, CGP.qPow_two_neg_one_eq_neg_I]
  ring

/-- The coefficient of `E ⊗ F` in the R-matrix at `r = 2` is `2 i`. -/
theorem rCoeff_two_one : rCoeff 2 1 = 2 * Complex.I := by
  unfold rCoeff CGP.qBraceFactorial
  have h : ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) / 2 = 0 := by norm_num
  rw [h, CGP.QPow.zero]
  simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, mul_one]
  rw [qBrace_two_one]
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

/-- Two powers of `q` with opposite exponents have product `1`. -/
theorem qPow_mul_qPow_eq_one {x y : ℂ} (h : x + y = 0) : CGP.qPow 2 x * CGP.qPow 2 y = 1 := by
  rw [← CGP.QPow.add, h, CGP.QPow.zero]

/-! ### Isomorphisms of weight modules on vectors -/

/-- An isomorphism of weight modules, on vectors: the inverse after the morphism. -/
theorem hom_inv_apply {r : ℕ} {X Y : WeightModuleB r} (e : X ≅ Y) (x : X.obj.V) :
    e.inv.hom.1 (e.hom.hom.1 x) = x :=
  congrArg (fun f : X ⟶ X => f.hom.1 x) e.hom_inv_id

/-- The inverse of an isomorphism of weight modules sends `x` to `y` when the isomorphism sends
`y` to `x`. -/
theorem inv_apply_eq_of_hom_apply_eq {r : ℕ} {X Y : WeightModuleB r} (e : X ≅ Y) {x : X.obj.V}
    {y : Y.obj.V} (h : e.hom.hom.1 x = y) : e.inv.hom.1 y = x := by
  rw [← h, hom_inv_apply]

/-! ### Modes and the braiding -/

/-- A mode of weight `μ` of a weight module `X` at `r = 2`: a highest weight vector `vac` of
weight `μ` and a vector `eps` of weight `μ - 2` with `E eps = vac`, `F eps = 0` and
`F vac = ((q ^ μ - q ^ (-μ)) / (2 i)) eps`. -/
structure IsMode (X : WeightModuleB 2) (vac eps : X.obj.V) (μ : ℂ) : Prop where
  H_vac : X.obj.ρ H vac = μ • vac
  H_eps : X.obj.ρ H eps = (μ - 2) • eps
  E_vac : X.obj.ρ E vac = 0
  E_eps : X.obj.ρ E eps = vac
  F_vac : X.obj.ρ F vac = ((CGP.qPow 2 μ - CGP.qPow 2 (-μ)) / (2 * Complex.I)) • eps
  F_eps : X.obj.ρ F eps = 0

section Braiding

variable {X Y : WeightModuleB 2} {va ea : X.obj.V} {vb eb : Y.obj.V} {μ ν : ℂ}

/-- The braiding on `vac ⊗ vac`. -/
theorem IsMode.braiding_hom_vac_vac (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ X Y).hom.hom.1 (va ⊗ₜ[ℂ] vb) = CGP.qPow 2 (μ * ν / 2) • (vb ⊗ₜ[ℂ] va) :=
  braiding_apply_tmul_of_E_apply_eq_zero ha.H_vac hb.H_vac ha.E_vac

/-- The braiding on `vac ⊗ eps`. -/
theorem IsMode.braiding_hom_vac_eps (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ X Y).hom.hom.1 (va ⊗ₜ[ℂ] eb) = CGP.qPow 2 (μ * ν / 2 - μ) • (eb ⊗ₜ[ℂ] va) := by
  have h : CGP.qPow 2 (μ * (ν - 2) / 2) = CGP.qPow 2 (μ * ν / 2 - μ) :=
    CGP.QPow.congr 2 (by ring)
  exact (braiding_apply_tmul_of_E_apply_eq_zero ha.H_vac hb.H_eps ha.E_vac).trans
    (congrArg (fun c : ℂ => c • (eb ⊗ₜ[ℂ] va)) h)

/-- The braiding on `eps ⊗ vac`. -/
theorem IsMode.braiding_hom_eps_vac (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ X Y).hom.hom.1 (ea ⊗ₜ[ℂ] vb) =
      CGP.qPow 2 (μ * ν / 2 - ν) • (vb ⊗ₜ[ℂ] ea) +
        (CGP.qPow 2 (μ * ν / 2 - μ) * (CGP.qPow 2 ν - CGP.qPow 2 (-ν))) • (eb ⊗ₜ[ℂ] va) := by
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h1 : 1 * CGP.qPow 2 ((μ - 2) * ν / 2) = CGP.qPow 2 (μ * ν / 2 - ν) := by
    rw [one_mul]
    exact CGP.QPow.congr 2 (by ring)
  have h2 : 2 * Complex.I * CGP.qPow 2 ((μ - 2 + 2) * (ν - 2) / 2) *
      ((CGP.qPow 2 ν - CGP.qPow 2 (-ν)) / (2 * Complex.I)) =
      CGP.qPow 2 (μ * ν / 2 - μ) * (CGP.qPow 2 ν - CGP.qPow 2 (-ν)) := by
    have e : (μ - 2 + 2) * (ν - 2) / 2 = μ * ν / 2 - μ := by ring
    rw [e]
    field_simp
  rw [braiding_apply_tmul ha.H_eps hb.H_vac, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Module.End.one_apply, Nat.cast_zero, Nat.cast_one, mul_zero,
    add_zero, sub_zero, mul_one]
  rw [rCoeff_zero, rCoeff_two_one, ha.E_eps, hb.F_vac, ← TensorProduct.smul_tmul', smul_smul]
  exact congrArg₂ (fun c d : ℂ => c • (vb ⊗ₜ[ℂ] ea) + d • (eb ⊗ₜ[ℂ] va)) h1 h2

/-- The braiding on `eps ⊗ eps`. -/
theorem IsMode.braiding_hom_eps_eps (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ X Y).hom.hom.1 (ea ⊗ₜ[ℂ] eb) = -CGP.qPow 2 (μ * ν / 2 - μ - ν) • (eb ⊗ₜ[ℂ] ea) := by
  have h : CGP.qPow 2 ((μ - 2) * (ν - 2) / 2) = -CGP.qPow 2 (μ * ν / 2 - μ - ν) := by
    have e : (μ - 2) * (ν - 2) / 2 = μ * ν / 2 - μ - ν + 2 := by ring
    rw [e, CGP.QPow.add, CGP.qPow_two_two_eq_neg_one, mul_neg_one]
  exact (braiding_apply_tmul_of_F_apply_eq_zero ha.H_eps hb.H_eps hb.F_eps).trans
    (congrArg (fun c : ℂ => c • (eb ⊗ₜ[ℂ] ea)) h)

/-- The inverse braiding on `vac ⊗ vac`. -/
theorem IsMode.braiding_inv_vac_vac (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ Y X).inv.hom.1 (va ⊗ₜ[ℂ] vb) = CGP.qPow 2 (-(μ * ν / 2)) • (vb ⊗ₜ[ℂ] va) := by
  refine inv_apply_eq_of_hom_apply_eq (β_ Y X) ?_
  rw [map_smul, hb.braiding_hom_vac_vac ha, smul_smul,
    qPow_mul_qPow_eq_one (by ring), one_smul]

/-- The inverse braiding on `eps ⊗ vac`. -/
theorem IsMode.braiding_inv_eps_vac (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ Y X).inv.hom.1 (ea ⊗ₜ[ℂ] vb) = CGP.qPow 2 (ν - μ * ν / 2) • (vb ⊗ₜ[ℂ] ea) := by
  refine inv_apply_eq_of_hom_apply_eq (β_ Y X) ?_
  rw [map_smul, hb.braiding_hom_vac_eps ha, smul_smul,
    qPow_mul_qPow_eq_one (by ring), one_smul]

/-- The inverse braiding on `vac ⊗ eps`. -/
theorem IsMode.braiding_inv_vac_eps (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ Y X).inv.hom.1 (va ⊗ₜ[ℂ] eb) =
      CGP.qPow 2 (μ - μ * ν / 2) • (eb ⊗ₜ[ℂ] va) +
        (CGP.qPow 2 (-(μ * ν / 2)) * (1 - CGP.qPow 2 μ ^ 2)) • (vb ⊗ₜ[ℂ] ea) := by
  have h1 : CGP.qPow 2 (μ - μ * ν / 2) * CGP.qPow 2 (ν * μ / 2 - μ) = 1 :=
    qPow_mul_qPow_eq_one (by ring)
  have h2 : CGP.qPow 2 (μ - μ * ν / 2) *
        (CGP.qPow 2 (ν * μ / 2 - ν) * (CGP.qPow 2 μ - CGP.qPow 2 (-μ))) +
      CGP.qPow 2 (-(μ * ν / 2)) * (1 - CGP.qPow 2 μ ^ 2) * CGP.qPow 2 (ν * μ / 2 - ν) = 0 := by
    have e : μ - μ * ν / 2 = μ + -(μ * ν / 2) := by ring
    have h := CGP.QPow.mul_neg 2 μ
    rw [e, CGP.QPow.add]
    linear_combination (-(CGP.qPow 2 (-(μ * ν / 2)) * CGP.qPow 2 (ν * μ / 2 - ν))) * h
  refine inv_apply_eq_of_hom_apply_eq (β_ Y X) ?_
  rw [map_add, map_smul, map_smul, hb.braiding_hom_eps_vac ha, hb.braiding_hom_vac_eps ha,
    smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul, h1, h2, one_smul,
    zero_smul, add_zero]

/-- The inverse braiding on `eps ⊗ eps`. -/
theorem IsMode.braiding_inv_eps_eps (ha : IsMode X va ea μ) (hb : IsMode Y vb eb ν) :
    (β_ Y X).inv.hom.1 (ea ⊗ₜ[ℂ] eb) = -CGP.qPow 2 (μ + ν - μ * ν / 2) • (eb ⊗ₜ[ℂ] ea) := by
  refine inv_apply_eq_of_hom_apply_eq (β_ Y X) ?_
  rw [map_smul, hb.braiding_hom_eps_eps ha, smul_smul, neg_mul_neg,
    qPow_mul_qPow_eq_one (by ring), one_smul]

end Braiding

/-! ### The modes of a typical module and of its dual -/

/-- The number `(q ^ α + q ^ (-α)) / 2 = cos (π α / 2)` at `q = i`: the coefficient of `E` on the
second basis vector of `V_α`.  It vanishes exactly when `α` is an odd integer. -/
noncomputable def modeCoeff (α : ℂ) : ℂ := (CGP.qPow 2 α + CGP.qPow 2 (-α)) / 2

/-- The coefficient of `E` on `V_α` at `r = 2`. -/
theorem hwCoeff_two_one (α : ℂ) : hwCoeff 2 (α + (2 : ℕ) - 1) 1 = modeCoeff α := by
  have h1 : α + ((2 : ℕ) : ℂ) - 1 + 1 - ((1 : ℕ) : ℂ) = α + 1 := by push_cast; ring
  have h2 : -(α + 1) = -α + -1 := by ring
  unfold hwCoeff modeCoeff
  rw [h1]
  unfold CGP.qBrace
  rw [h2, CGP.QPow.add, CGP.QPow.add, Nat.cast_one, CGP.qPow_two_one_eq_I,
    CGP.qPow_two_neg_one_eq_neg_I]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- `(q ^ α + q ^ (-α)) / 2` is not zero when `α` is not an odd integer. -/
theorem modeCoeff_ne_zero {α : ℂ} (hα : ∀ n : ℤ, α ≠ 2 * n + 1) : modeCoeff α ≠ 0 := by
  intro h
  have h1 : CGP.qPow 2 (2 * α - 2) = 1 := by
    have h2 : (2 : ℂ) * α - 2 = α + α + -2 := by ring
    have h3 : CGP.qPow 2 (-2) = -1 := by
      rw [CGP.QPow.neg, CGP.qPow_two_two_eq_neg_one, inv_neg_one]
    have h4 := CGP.QPow.mul_neg 2 α
    unfold modeCoeff at h
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · rw [h2, CGP.QPow.add, CGP.QPow.add, h3]
      linear_combination (-CGP.qPow 2 α) * h + h4
    · exact absurd h two_ne_zero
  obtain ⟨m, hm⟩ := (qPow_eq_one_iff (r := 2) (by norm_num) _).1 h1
  refine hα m ?_
  push_cast at hm
  linear_combination hm / 2

/-- The coefficient of `F` on the highest weight vector of a mode of weight `α + 1`. -/
theorem modeCoeff_eq_add_one (α : ℂ) :
    (CGP.qPow 2 (α + 1) - CGP.qPow 2 (-(α + 1))) / (2 * Complex.I) = modeCoeff α := by
  have h2 : -(α + 1) = -α + -1 := by ring
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  unfold modeCoeff
  rw [h2, CGP.QPow.add, CGP.QPow.add, CGP.qPow_two_one_eq_I, CGP.qPow_two_neg_one_eq_neg_I]
  field_simp
  ring

/-- The coefficient of `F` on the highest weight vector of a mode of weight `1 - α`. -/
theorem modeCoeff_eq_one_sub (α : ℂ) :
    (CGP.qPow 2 (1 - α) - CGP.qPow 2 (-(1 - α))) / (2 * Complex.I) = modeCoeff α := by
  have h1 : 1 - α = -α + 1 := by ring
  have h2 : -(-α + 1) = α + -1 := by ring
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  unfold modeCoeff
  rw [h1, h2, CGP.QPow.add, CGP.QPow.add, CGP.qPow_two_one_eq_I, CGP.qPow_two_neg_one_eq_neg_I]
  field_simp
  ring

/-- The mode of `V_α`: `vac = v_0`, `eps = v_1 / c_α`, of weight `α + 1`. -/
theorem isMode_typicalModule (α : ℂ) (hα : modeCoeff α ≠ 0) :
    IsMode (typicalModule 2 α) (Pi.single 0 1 : Fin 2 → ℂ)
      ((modeCoeff α)⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ)) (α + 1) where
  H_vac := by
    have h := highestWeightRep_H_single (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1)) (0 : Fin 2)
    have e : α + ((2 : ℕ) : ℂ) - 1 - 2 * (((0 : Fin 2) : ℕ) : ℂ) = α + 1 := by
      rw [Fin.val_zero]
      push_cast
      ring
    rw [e] at h
    exact h
  H_eps := by
    have h := highestWeightRep_H_single (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1)) (1 : Fin 2)
    have e : α + ((2 : ℕ) : ℂ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℂ) = α + 1 - 2 := by
      rw [Fin.val_one]
      push_cast
      ring
    rw [e] at h
    rw [map_smul, h, smul_comm]
  E_vac := highestWeightRep_E_single_zero (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1)) (by norm_num)
  E_eps := by
    have h := highestWeightRep_E_single_succ (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1))
      (i := 0) (by norm_num)
    rw [hwCoeff_two_one] at h
    rw [map_smul]
    refine Eq.trans (congrArg _ h) ?_
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    rfl
  F_vac := by
    have h := highestWeightRep_F_single (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1))
      (i := 0) (by norm_num)
    rw [modeCoeff_eq_add_one, smul_smul, mul_inv_cancel₀ hα, one_smul]
    exact h
  F_eps := by
    have h := highestWeightRep_F_single_last (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1))
      (i := 1) (by norm_num)
    rw [map_smul]
    refine Eq.trans (congrArg _ h) ?_
    rw [smul_zero]

/-- `E v_0^* = -c_α q ^ (1 - α) v_1^*` in the dual of `V_α` at `r = 2`. -/
theorem rightDual_typicalModule_two_E_proj_zero (α : ℂ) :
    ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.ρ E
        (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) =
      (-(modeCoeff α * CGP.qPow 2 (1 - α))) •
        (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) := by
  refine LinearMap.ext fun w => ?_
  have h : (show Module.Dual ℂ (Fin 2 → ℂ) from ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.ρ E
      (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) w =
      (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))
        ((typicalModule 2 α).obj.ρ (HopfAlgebra.antipode ℂ E) w) := rfl
  have e : -(α + ((2 : ℕ) : ℂ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℂ)) = 1 - α := by
    rw [Fin.val_one]
    push_cast
    ring
  rw [h, antipode_E, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
    LinearMap.proj_apply, Pi.neg_apply, highestWeightRep_E_apply, dif_pos (by norm_num),
    highestWeightRep_Kinv_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have h1 : hwCoeff 2 (α + ((2 : ℕ) : ℂ) - 1) (((0 : Fin 2) : ℕ) + 1) = modeCoeff α :=
    hwCoeff_two_one α
  rw [h1]
  change -(modeCoeff α * (CGP.qPow 2 (-(α + ((2 : ℕ) : ℂ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℂ)))
    * w 1)) = _
  rw [e]
  ring

/-- `F v_0^* = 0` in the dual of `V_α` at `r = 2`. -/
theorem rightDual_typicalModule_two_F_proj_zero (α : ℂ) :
    ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.ρ F
        (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) = 0 := by
  refine LinearMap.ext fun w => ?_
  have h : (show Module.Dual ℂ (Fin 2 → ℂ) from ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.ρ F
      (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) w =
      (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))
        ((typicalModule 2 α).obj.ρ (HopfAlgebra.antipode ℂ F) w) := rfl
  rw [h, antipode_F, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
    LinearMap.proj_apply, Pi.neg_apply, highestWeightRep_K_apply, highestWeightRep_F_apply,
    if_neg (by norm_num), mul_zero, neg_zero, LinearMap.zero_apply]

/-- The mode of the dual of `V_α`: `vac = v_1^*`, `eps = v_0^* / (-c_α q ^ (1 - α))`, of weight
`1 - α`. -/
theorem isMode_rightDual_typicalModule (α : ℂ) (hα : modeCoeff α ≠ 0) :
    IsMode ((typicalModule 2 α)ᘁ : WeightModuleB 2)
      (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ))
      ((-(modeCoeff α * CGP.qPow 2 (1 - α)))⁻¹ • (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)))
      (1 - α) where
  H_vac := by
    have h := rightDual_typicalModule_H_proj (r := 2) α 1
    have e : -(α + ((2 : ℕ) : ℂ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℂ)) = 1 - α := by
      rw [Fin.val_one]
      push_cast
      ring
    rw [e] at h
    exact h
  H_eps := by
    have h := rightDual_typicalModule_H_proj (r := 2) α 0
    have e : -(α + ((2 : ℕ) : ℂ) - 1 - 2 * (((0 : Fin 2) : ℕ) : ℂ)) = 1 - α - 2 := by
      rw [Fin.val_zero]
      push_cast
      ring
    rw [e] at h
    rw [map_smul, h, smul_comm]
  E_vac := rightDual_typicalModule_E_proj_last (r := 2) α 1 rfl
  E_eps := by
    have hne : -(modeCoeff α * CGP.qPow 2 (1 - α)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero hα (CGP.QPow.ne_zero 2 _))
    rw [map_smul, rightDual_typicalModule_two_E_proj_zero, smul_smul, inv_mul_cancel₀ hne,
      one_smul]
  F_vac := by
    have hne : -(modeCoeff α * CGP.qPow 2 (1 - α)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero hα (CGP.QPow.ne_zero 2 _))
    have h := rightDual_typicalModule_F_proj_succ (r := 2) α (i := 0) (by norm_num)
    have e : α + ((2 : ℕ) : ℂ) - 1 - 2 * (((0 + 1 : ℕ) : ℕ) : ℂ) = -(1 - α) := by
      push_cast
      ring
    rw [e] at h
    refine Eq.trans h ?_
    rw [modeCoeff_eq_one_sub, smul_smul]
    congr 1
    have h4 := CGP.QPow.mul_neg 2 (1 - α)
    have hc := hα
    have hq := CGP.QPow.ne_zero 2 (1 - α)
    field_simp
    linear_combination (-1 : ℂ) * h4
  F_eps := by
    rw [map_smul, rightDual_typicalModule_two_F_proj_zero, smul_zero]

/-! ### Cup and twist on a typical module -/

/-- The coevaluation of `V_α` at `r = 2`: `1 ↦ v_0 ⊗ v_0^* + v_1 ⊗ v_1^*`. -/
theorem coevaluation_typicalModule_two (α : ℂ) :
    (η_ (typicalModule 2 α) ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 (1 : ℂ) =
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) +
        (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) := by
  have hcoord : ∀ i : Fin 2, (Pi.basisFun ℂ (Fin 2)).coord i = LinearMap.proj i := by
    intro i
    refine LinearMap.ext fun w => ?_
    rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  have h : (η_ (typicalModule 2 α) ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 (1 : ℂ) =
      _root_.coevaluation ℂ (Fin 2 → ℂ) 1 := rfl
  rw [h, LinearMap.coevaluation_apply_one_eq_sum_basis (Pi.basisFun ℂ (Fin 2)),
    Fin.sum_univ_two, hcoord, hcoord, Pi.basisFun_apply, Pi.basisFun_apply]

/-- The coevaluation of `V_α` at `r = 2` in the modes of `V_α` and of its dual:
`c_α (eps ⊗ vac - q ^ (1 - α) vac ⊗ eps)`. -/
theorem coevaluation_typicalModule_two_eq_smul (α : ℂ) (hα : modeCoeff α ≠ 0) :
    (η_ (typicalModule 2 α) ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 (1 : ℂ) =
      modeCoeff α •
        (((modeCoeff α)⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ)) ⊗ₜ[ℂ]
            (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) -
          CGP.qPow 2 (1 - α) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
            ((-(modeCoeff α * CGP.qPow 2 (1 - α)))⁻¹ •
              (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))))) := by
  have hq := CGP.QPow.ne_zero 2 (1 - α)
  have e : modeCoeff α * CGP.qPow 2 (1 - α) * (-(modeCoeff α * CGP.qPow 2 (1 - α)))⁻¹ =
      -1 := by
    field_simp
  rw [coevaluation_typicalModule_two, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hα,
    one_smul, e, neg_one_smul, sub_neg_eq_add, add_comm]

/-- The inverse of the twist is the ribbon operator. -/
theorem twist_inv_apply {r : ℕ} [NeZero r] (W : WeightModuleB r) (w : W.obj.V) :
    ((twist r).inv.app W).hom.1 w = ribbonSum W w := rfl

/-- The scalar `q ^ (-(α² - 1) / 2)` of the ribbon operator on `V_α` at `r = 2`. -/
theorem ribbonSum_scalar_two (α : ℂ) :
    CGP.qPow 2 (((2 - 1 : ℕ) : ℂ) * (α + (2 : ℕ) - 1) - (α + (2 : ℕ) - 1) ^ 2 / 2) =
      CGP.qPow 2 (-((α ^ 2 - 1) / 2)) := by
  apply CGP.QPow.congr
  push_cast
  ring

/-- The inverse of the twist acts on `V_α` at `r = 2` by `q ^ (-(α² - 1) / 2)`. -/
theorem twist_inv_typicalModule_two (α : ℂ) (w : (typicalModule 2 α).obj.V) :
    ((twist 2).inv.app (typicalModule 2 α)).hom.1 w = CGP.qPow 2 (-((α ^ 2 - 1) / 2)) • w := by
  rw [twist_inv_apply, ← ribbonSum_scalar_two]
  exact ribbonSum_typicalModule_apply α w

/-- The inverse of the twist acts on the dual of `V_α` at `r = 2` by `q ^ (-(α² - 1) / 2)`. -/
theorem twist_inv_rightDual_typicalModule_two (α : ℂ)
    (φ : ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.V) :
    ((twist 2).inv.app ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 φ =
      CGP.qPow 2 (-((α ^ 2 - 1) / 2)) • φ := by
  rw [twist_inv_apply, ← ribbonSum_scalar_two]
  exact ribbonSum_rightDual_typicalModule_apply α φ

/-- The twist acts on `V_α` at `r = 2` by `q ^ ((α² - 1) / 2)`. -/
theorem twist_hom_typicalModule_two (α : ℂ) (w : (typicalModule 2 α).obj.V) :
    ((twist 2).hom.app (typicalModule 2 α)).hom.1 w = CGP.qPow 2 ((α ^ 2 - 1) / 2) • w := by
  refine inv_apply_eq_of_hom_apply_eq ((twist 2).symm.app (typicalModule 2 α)) ?_
  change ((twist 2).inv.app (typicalModule 2 α)).hom.1 _ = w
  rw [twist_inv_typicalModule_two, smul_smul, ← CGP.QPow.add, neg_add_cancel, CGP.QPow.zero,
    one_smul]

/-- The twist acts on the dual of `V_α` at `r = 2` by `q ^ ((α² - 1) / 2)`. -/
theorem twist_hom_rightDual_typicalModule_two (α : ℂ)
    (φ : ((typicalModule 2 α)ᘁ : WeightModuleB 2).obj.V) :
    ((twist 2).hom.app ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 φ =
      CGP.qPow 2 ((α ^ 2 - 1) / 2) • φ := by
  refine inv_apply_eq_of_hom_apply_eq
    ((twist 2).symm.app ((typicalModule 2 α)ᘁ : WeightModuleB 2)) ?_
  change ((twist 2).inv.app ((typicalModule 2 α)ᘁ : WeightModuleB 2)).hom.1 _ = φ
  rw [twist_inv_rightDual_typicalModule_two, smul_smul, ← CGP.QPow.add, neg_add_cancel,
    CGP.QPow.zero, one_smul]

/-- The twist of `V_α` at `r = 2` is the scalar `q ^ ((α² - 1) / 2)`. -/
theorem twist_hom_app_typicalModule_two (α : ℂ) :
    (twist 2).hom.app (typicalModule 2 α) =
      CGP.qPow 2 ((α ^ 2 - 1) / 2) • 𝟙 (typicalModule 2 α) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.ext fun w => twist_hom_typicalModule_two α w

/-- The inverse of the twist of `V_α` at `r = 2` is the scalar `q ^ (-((α² - 1) / 2))`. -/
theorem twist_inv_app_typicalModule_two (α : ℂ) :
    (twist 2).inv.app (typicalModule 2 α) =
      CGP.qPow 2 (-((α ^ 2 - 1) / 2)) • 𝟙 (typicalModule 2 α) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.ext fun w => twist_inv_typicalModule_two α w

/-- The twist of the dual of `V_α` at `r = 2` is the scalar `q ^ ((α² - 1) / 2)`. -/
theorem twist_hom_app_rightDual_typicalModule_two (α : ℂ) :
    (twist 2).hom.app ((typicalModule 2 α)ᘁ : WeightModuleB 2) =
      CGP.qPow 2 ((α ^ 2 - 1) / 2) • 𝟙 ((typicalModule 2 α)ᘁ : WeightModuleB 2) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.ext fun w => twist_hom_rightDual_typicalModule_two α w

/-- The inverse of the twist of the dual of `V_α` at `r = 2` is the scalar
`q ^ (-((α² - 1) / 2))`. -/
theorem twist_inv_app_rightDual_typicalModule_two (α : ℂ) :
    (twist 2).inv.app ((typicalModule 2 α)ᘁ : WeightModuleB 2) =
      CGP.qPow 2 (-((α ^ 2 - 1) / 2)) • 𝟙 ((typicalModule 2 α)ᘁ : WeightModuleB 2) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.ext fun w => twist_inv_rightDual_typicalModule_two α w

end WeightModuleB

end UnrolledSl2

end QuantumGroup
