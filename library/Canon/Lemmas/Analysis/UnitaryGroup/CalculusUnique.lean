/-
The functional calculus of a self-adjoint operator is characterised by the operator.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph

/-!
# Uniqueness of the functional calculus

For the self-adjoint generator `A` of a one-parameter unitary group the functional calculus is the
only homomorphism of `*`-algebras from the bounded continuous functions to the bounded operators
that is strongly continuous along bounded pointwise convergence and gives `A` on its domain as the
limit of `h n (A)`, whenever `h n x` tends to `x` and is bounded by `|x|`.

## Main result

* `UnitaryGroup.eq_functionalCalculus_iff`
-/

open Filter Complex Function
open scoped BoundedContinuousFunction Topology LinearPMap

noncomputable section

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- The function `x ↦ 1 / (x + i)`. -/
def resolventFun : ℝ →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun x : ℝ => ((x : ℂ) + I)⁻¹) (by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    simpa using congrArg im h) 1 fun x => by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    simpa using abs_im_le_norm ((x : ℂ) + I)

theorem resolventFun_apply (x : ℝ) : resolventFun x = ((x : ℂ) + I)⁻¹ := rfl

theorem ofReal_mul_resolventFun (x : ℝ) : (x : ℂ) * resolventFun x = 1 - I * resolventFun x := by
  have h : (x : ℂ) + I ≠ 0 := fun h => by simpa using congrArg im h
  rw [resolventFun_apply]
  field_simp
  ring

theorem norm_mul_resolventFun_le {x : ℝ} {z : ℂ} (hz : ‖z‖ ≤ |x|) : ‖z * resolventFun x‖ ≤ 1 := by
  have h : |x| ≤ ‖(x : ℂ) + I‖ := by simpa using abs_re_le_norm ((x : ℂ) + I)
  rw [norm_mul, resolventFun_apply, norm_inv, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hz.trans h) (norm_nonneg _)

/-- The value at `A` of `x ↦ 1 / (x + i)` is inverse to `A + i`. -/
theorem calculus_resolventFun (hU : UnitaryGroup U) (v : (generator U).domain) :
    hU.calculus resolventFun (generator U v + I • (v : H)) = v := by
  have h1 := hU.hasDerivAt_calculus (F := fun t => TrigPoly.char t * resolventFun)
    (F' := I • (1 - I • resolventFun)) (C := 1) (fun t => ?_) (fun x => ?_)
    (hasDerivAt_const 0 (v : H))
  · have h2 := ((hU.calculus resolventFun).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_generator v)
    have h3 : ∀ t, hU.calculus (TrigPoly.char t * resolventFun) (v : H) =
        hU.calculus resolventFun (U t v) := fun t => by
      rw [mul_comm, map_mul, hU.calculus_char]
      rfl
    simp only [h3] at h1
    have h4 := h2.unique h1
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, map_sub, map_one, sub_apply,
      one_apply_eq_self, smul_apply, _root_.map_zero, add_zero] at h4
    rw [_root_.map_add, map_smul, smul_right_injective H I_ne_zero h4, sub_add_cancel]
  · rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (abs_nonneg _)).2 fun x => ?_
    have h2 : ‖exp ((t * x : ℝ) * I) - 1‖ ≤ |t| * |x| := by
      rw [mul_comm _ I, ← abs_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h3 : |x| * ‖resolventFun x‖ ≤ 1 := by
      simpa using norm_mul_resolventFun_le (x := x) (z := x) (by simp)
    calc ‖TrigPoly.char t x * resolventFun x - TrigPoly.char 0 x * resolventFun x‖
        = ‖exp ((t * x : ℝ) * I) - 1‖ * ‖resolventFun x‖ := by
          rw [← sub_mul, norm_mul]
          simp
      _ ≤ |t| * |x| * ‖resolventFun x‖ := by gcongr
      _ ≤ |t| := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right (abs_nonneg t) h3
  · have h2 : HasDerivAt (fun t : ℝ => exp ((t * x : ℝ) * I)) (x * I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp.mul_const I).cexp
    have h3 := ofReal_mul_resolventFun x
    refine (h2.mul_const (resolventFun x)).congr_deriv ?_
    show x * I * resolventFun x = I * (1 - I * resolventFun x)
    linear_combination I * h3

/-- On its domain `A` is the limit of the bounded operators `h n (A)`, whenever `h n x` tends to `x`
and is bounded by `|x|`. -/
theorem tendsto_functionalCalculus_generator (hU : UnitaryGroup U) {h : ℕ → ℝ →ᵇ ℂ}
    (hb : ∀ n x, ‖h n x‖ ≤ |x|) (hx : ∀ x : ℝ, Tendsto (fun n => h n x) atTop (𝓝 (x : ℂ)))
    (v : (generator U).domain) :
    Tendsto (fun n => hU.functionalCalculus (h n) (v : H)) atTop (𝓝 (generator U v)) := by
  have h1 := hU.tendsto_calculus (F := fun n => h n * resolventFun) (f := 1 - I • resolventFun)
    (C := 1) (fun n => (BoundedContinuousFunction.norm_le one_pos.le).2 fun x =>
      norm_mul_resolventFun_le (hb n x)) (fun x => ?_) (generator U v + I • (v : H))
  · simp only [map_mul, map_sub, map_one, map_smul, mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, smul_apply, hU.calculus_resolventFun, add_sub_cancel_right] at h1
    rwa [hU.functionalCalculus_eq_calculus]
  · exact ((hx x).mul_const _).trans_eq (congrArg 𝓝 (ofReal_mul_resolventFun x))

/-- **Uniqueness of the functional calculus.** It is the only homomorphism of `*`-algebras that is
strongly continuous along bounded pointwise convergence and takes functions that tend to `x`, with
the bound `|x|`, to operators that tend to `A` on the domain of `A`. -/
theorem eq_functionalCalculus_iff (hU : UnitaryGroup U) (φ : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    φ = hU.functionalCalculus ↔
      (∀ (h : ℕ → ℝ →ᵇ ℂ) (f : ℝ →ᵇ ℂ) (C : ℝ), (∀ n, ‖h n‖ ≤ C) →
        (∀ x, Tendsto (fun n => h n x) atTop (𝓝 (f x))) →
          ∀ v, Tendsto (fun n => φ (h n) v) atTop (𝓝 (φ f v))) ∧
      ∀ h : ℕ → ℝ →ᵇ ℂ, (∀ n x, ‖h n x‖ ≤ |x|) →
        (∀ x : ℝ, Tendsto (fun n => h n x) atTop (𝓝 (x : ℂ))) →
          ∀ v : (generator U).domain,
            Tendsto (fun n => φ (h n) (v : H)) atTop (𝓝 (generator U v)) := by
  refine ⟨?_, fun ⟨hd, hc⟩ => ?_⟩
  · rintro rfl
    refine ⟨fun h f C hC hf v => ?_, fun h hb hx v =>
      hU.tendsto_functionalCalculus_generator hb hx v⟩
    rw [hU.functionalCalculus_eq_calculus]
    exact hU.tendsto_calculus hC hf v
  · let V : ℝ → H →L[ℂ] H := fun t => φ (TrigPoly.char t)
    have hV : UnitaryGroup V :=
      { map_zero := by simp [V, TrigPoly.char_zero]
        map_add := fun s t => by simp [V, TrigPoly.char_add]
        norm_map := fun t x => by
          refine ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem φ ?_) x
          rw [Unitary.mem_iff_star_mul_self]
          ext x
          simp [← exp_conj, ← exp_add]
        continuous := fun v => continuous_iff_continuousAt.2 fun t =>
          tendsto_of_seq_tendsto fun s hs => hd _ _ 1 (fun n =>
            (BoundedContinuousFunction.norm_le one_pos.le).2 fun x =>
              (norm_exp_ofReal_mul_I (s n * x)).le)
            (fun x => (Continuous.tendsto (f := fun t : ℝ => exp ((t * x : ℝ) * I)) (by fun_prop)
              t).comp hs) v }
    have hle (v : (generator U).domain) :
        HasDerivAt (fun t => V t (v : H)) (I • generator U v) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine tendsto_of_seq_tendsto fun s hs => ?_
      have h1 := (hc (fun n => (I * s n)⁻¹ • (TrigPoly.char (s n) - 1)) (fun n x => ?_)
        (fun x => ?_) v).const_smul I
      · refine h1.congr fun n => ?_
        rw [comp_apply, slope_def_module, sub_zero, map_smul, smul_apply, smul_smul, mul_inv,
          mul_inv_cancel_left₀ I_ne_zero, map_sub, map_one, sub_apply, ← ofReal_inv, coe_smul]
        simp [V, TrigPoly.char_zero]
      · have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s n * x)
        rw [mul_comm I, Real.norm_eq_abs, abs_mul] at h2
        simpa using inv_mul_le_of_le_mul₀ (abs_nonneg (s n)) (abs_nonneg x) h2
      · have h2 : HasDerivAt (fun t : ℝ => exp ((t * x : ℝ) * I)) (x * I) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp.mul_const I).cexp
        have h3 := (h2.tendsto_slope.comp hs).const_mul I⁻¹
        rw [mul_comm (x : ℂ), inv_mul_cancel_left₀ I_ne_zero] at h3
        refine h3.congr fun n => ?_
        simp [slope_def_module, mul_assoc, mul_left_comm]
    have hUV : U = V := by
      refine hU.eq_of_generator_eq hV (le_antisymm (LinearPMap.le_of_le_graph fun p hp => ?_) ?_)
      · obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
        exact (mem_graph_generator _ _).2 (h1 ▸ h2 ▸ hle x)
      · have h1 : (generator U).IsFormalAdjoint (generator V) := fun x y =>
          hV.inner_deriv_symm (hle x) (hasDerivAt_generator y)
        exact (h1.le_adjoint hU.isSelfAdjoint_generator'.dense_domain).trans_eq
          hU.isSelfAdjoint_generator'
    rw [hU.functionalCalculus_eq_calculus]
    ext f v
    obtain ⟨P, ⟨C, hC⟩, hP⟩ := TrigPoly.exists_tendsto f
    refine tendsto_nhds_unique (hd _ f C hC hP v) ((hU.tendsto_calculus hC hP v).congr fun n => ?_)
    congr 1
    induction P n using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Q R hQ hR => simp [hQ, hR]
    | single t w => rw [TrigPoly.eval_single, map_smul, map_smul, hU.calculus_char, hUV]

end UnitaryGroup

end
