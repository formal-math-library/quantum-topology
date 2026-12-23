import Canon.Lemmas.QuantumTeichmuller.KashaevFlip

/-!
# The flip operator with its two factors exchanged

The flip `exp (2 π i p_i q_j) ψ(q_i + p_j - q_j)` is also `ψ(q_i - p_i + p_j) exp (2 π i p_i q_j)`,
where `ψ` is the inverse of Faddeev's quantum dilogarithm on the line.
-/

noncomputable section

open MeasureTheory Schrodinger Kashaev
open scoped Real SchwartzMap

namespace Checks.FlipOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The operator `q_i - p_i + p_j` on Schwartz functions. -/
def argument (i j : I) : 𝓢(I → ℝ, ℂ) →ₗ[ℂ] 𝓢(I → ℝ, ℂ) where
  toFun f := SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x i : ℂ)) f +
    (2 * π * Complex.I)⁻¹ • (LineDeriv.lineDerivOp (Pi.single j (1 : ℝ) : I → ℝ) f -
      LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : I → ℝ) f)
  map_add' f g := by
    simp only [map_add, LineDerivAdd.lineDerivOp_add, smul_add, smul_sub]
    abel
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, LineDerivSMul.lineDerivOp_smul, smul_add, smul_sub,
      smul_comm c]

/-- The linear form `x_i`. -/
def form (i : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i

/-- The vector `(e_j - e_i) / 2π`. -/
def shift (i j : I) : I → ℝ := Pi.single j (1 / (2 * π)) - Pi.single i (1 / (2 * π))

/-- The group `exp (i t A)` of the closure `A` of `q_i - p_i + p_j`. -/
def group (i j : I) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  phase ⟨fun x => t * form i x + t ^ 2 * (-(1 / (4 * π))), by fun_prop⟩ *
    translation (t • shift i j)

omit [Fintype I] in
/-- The form `x_i` at the shift fixes the quadratic phase of the group. -/
theorem form_shift {i j : I} (hij : i ≠ j) : form i (shift i j) = 2 * -(1 / (4 * π)) := by
  rw [form, shift, ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.single_eq_of_ne hij,
    Pi.single_eq_same]
  ring

/-- The operators of the group form a unitary group. -/
theorem unitaryGroup_group {i j : I} (hij : i ≠ j) : UnitaryGroup (group i j) :=
  unitaryGroup_phase_translation (form i) (shift i j) _ (form_shift hij)

/-- The closure of `q_i - p_i + p_j` on the Schwartz functions generates the group. -/
theorem closure_argument {i j : I} (hij : i ≠ j) :
    let T := ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
        argument i j)).range.toLinearPMap
    T.IsClosable ∧ T.closure = UnitaryGroup.generator (group i j) := by
  refine closure_eq_generator_phase_translation (form_shift hij) (argument i j) (fun f x => ?_) rfl
  have hg : Function.HasTemperateGrowth fun x : I → ℝ => (x i : ℂ) :=
    (Complex.ofRealCLM.comp (form i)).hasTemperateGrowth
  have hv : shift i j = (1 / (2 * π)) • Pi.single j (1 : ℝ) - (1 / (2 * π)) • Pi.single i 1 := by
    rw [shift, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [argument, LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply, sub_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hv, map_sub, map_smul, Complex.real_smul, form, ContinuousLinearMap.proj_apply]
  push_cast
  field_simp

/-- The shear carries the group of `q_i + p_j - q_j` to the group of `q_i - p_i + p_j`. -/
theorem shear_flipGroup {i j : I} (hij : i ≠ j) (t : ℝ) (f : L2 I) :
    shear hij (flipGroup i j t f) = group i j t (shear hij f) := by
  refine Lp.ext ?_
  have q := (measurePreserving_shearMap hij).quasiMeasurePreserving
  have qt := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (t • shift i j)).quasiMeasurePreserving
  rw [group, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_shear hij (flipGroup i j t f), q.ae_eq_comp (coeFn_flipGroup i j t f),
    coeFn_phase ⟨fun x => t * form i x + t ^ 2 * (-(1 / (4 * π))), by fun_prop⟩
      (translation (t • shift i j) (shear hij f)),
    coeFn_translation (t • shift i j) (shear hij f),
    qt.ae_eq_comp (coeFn_shear hij f)] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h5
  rw [h1, h2, h3, h4, h5]
  congr 1
  · simp [shearMap_apply, form, hij, hij.symm]
  · congr 1
    ext l
    simp only [shearMap_apply, shift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases eq_or_ne l i with rfl | hl
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
      ring
    · rcases eq_or_ne l j with rfl | hl'
      · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hl]
        ring
      · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl']

/-- **The flip in the other order**: `T = ψ(q_i - p_i + p_j) exp (2 π i p_i q_j)`, with `ψ` the
inverse of the quantum dilogarithm. -/
theorem flip_eq_functionalCalculus_mul_shear (b : ℝ) {i j : I} (hij : i ≠ j) :
    Kashaev.flip b hij =
      (unitaryGroup_group hij).functionalCalculus (star (Complex.faddeevPhiLine b)) *
        shear hij := by
  rw [Kashaev.flip, UnitaryGroup.functionalCalculus_eq_calculus,
    UnitaryGroup.functionalCalculus_eq_calculus]
  exact ContinuousLinearMap.ext fun f => (unitaryGroup_flipGroup hij).intertwine_calculus
    (unitaryGroup_group hij) (shear hij) (shear_flipGroup hij) _ f

end Checks.FlipOrder
