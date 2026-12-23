/-
The quantum dimensions of the simple weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.Checks.UnrolledSl2.Root
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuantumGroup.UnrolledDimension

/-!
# Quantum dimensions of the weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

The duality, the braiding and the twist of the category of weight modules together give each
endomorphism a trace. It is the trace of the linear map `K ^ (1 - r) f`. So the module `S_i` has
quantum dimension `(-1) ^ i (q ^ i + q ^ (i - 2) + ⋯ + q ^ (-i))`, as in the theory of Reshetikhin
and Turaev, and the modules `V_α` have quantum dimension zero. A duality with other evaluations, or
another twist or braiding, would give other numbers.

## Main results

* `Checks.UnrolledSl2.ribbonTrace_eq_trace`: the trace of an endomorphism.
* `Checks.UnrolledSl2.ribbonDim_standardModule`: the quantum dimension of `S_i`.
* `Checks.UnrolledSl2.ribbonDim_typicalModule`: the quantum dimension of `V_α` is zero.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

namespace Checks.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- The trace of an endomorphism `f` of a weight module in the ribbon category is the trace of the
linear map `K ^ (1 - r) f`. -/
theorem ribbonTrace_eq_trace {V : WeightModuleB r} (f : V ⟶ V) :
    TensorCat.ribbonTrace (WeightModuleB.twist r) f =
      LinearMap.trace ℂ V.obj.V (V.obj.ρ Kinv ^ (r - 1) * f.hom.1) • 𝟙 (𝟙_ (WeightModuleB r)) := by
  classical
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      WeightModuleB.ribbonSum W (((WeightModuleB.twist r).hom.app W).hom.1 w) = w := fun V v =>
    (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation, comp_whiskerRight, Category.assoc]
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine LinearMap.ext_ring ?_
  have h1 : ∀ x : V.obj.V ⊗[ℂ] Module.Dual ℂ V.obj.V,
      ((WeightModuleB.twist r).hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ).hom.1
        ((f ▷ (Vᘁ : WeightModuleB r)).hom.1 x) =
      contractLeft ℂ V.obj.V (TensorProduct.comm ℂ _ _
        (TensorProduct.map (V.obj.ρ Kinv ^ (r - 1) * f.hom.1) LinearMap.id x)) := by
    intro x
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v φ => exact WeightModuleB.twistedEvaluation_apply_of_ribbonSum V _ hθ (f.hom.1 v) φ
  have h2 : (η_ V (Vᘁ : WeightModuleB r)).hom.1 (1 : ℂ) =
      ∑ i, Module.Basis.ofVectorSpace ℂ V.obj.V i ⊗ₜ[ℂ]
        (Module.Basis.ofVectorSpace ℂ V.obj.V).coord i := coevaluation_apply_one ℂ V.obj.V
  refine (h1 _).trans ?_
  rw [h2, map_sum, map_sum, map_sum,
    LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofVectorSpace ℂ V.obj.V), Matrix.trace]
  have h3 : ∀ c : ℂ, (c • 𝟙 (𝟙_ (WeightModuleB r)) : 𝟙_ (WeightModuleB r) ⟶ _).hom.1 (1 : ℂ) =
      c := fun c => mul_one c
  refine Eq.trans ?_ (h3 _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  rfl

omit [NeZero r] in
/-- The trace of a power of `K⁻¹` on a weight module with a basis of weight vectors. -/
theorem trace_Kinv_pow {ι : Type*} [Fintype ι] (V : WeightModuleB r)
    (b : Module.Basis ι ℂ V.obj.V) {wt : ι → ℂ} (hb : ∀ i, V.obj.ρ H (b i) = wt i • b i) (m : ℕ) :
    LinearMap.trace ℂ V.obj.V (V.obj.ρ Kinv ^ m) = ∑ i, CGP.qPow r (-(wt i * m)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, WeightModuleB.Kinv_pow_apply (hb i), map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- For `r ≥ 2` the quantum dimension of `V_α` is zero. -/
theorem ribbonDim_typicalModule (hr : 2 ≤ r) (α : ℂ) :
    TensorCat.ribbonDim (WeightModuleB.twist r) (typicalModule r α) = 0 := by
  rw [TensorCat.ribbonDim, ribbonTrace_eq_trace]
  have h1 := trace_Kinv_pow (typicalModule r α) (Pi.basisFun ℂ (Fin r))
    (wt := fun j : Fin r => α + r - 1 - 2 * (j : ℕ)) (fun j => by
      rw [Pi.basisFun_apply]; exact highestWeightRep_H_single _ j) (r - 1)
  rw [WeightModuleB.sum_qPow_neg_mul_pred_eq_zero hr] at h1
  have h2 : (𝟙 (typicalModule r α) : typicalModule r α ⟶ typicalModule r α).hom.1 = 1 := rfl
  rw [h2, mul_one, h1, zero_smul]

/-- The quantum dimension of `S_i` is `(-1) ^ i (q ^ i + q ^ (i - 2) + ⋯ + q ^ (-i))`, that is
`(-1) ^ i {i + 1} / {1}`. -/
theorem ribbonDim_standardModule (hr : 2 ≤ r) (i : Fin r) :
    TensorCat.ribbonDim (WeightModuleB.twist r) (standardModule r i) =
      ((-1) ^ (i : ℕ) * (CGP.qBrace r (i + 1) / CGP.qBrace r 1)) • 𝟙 (𝟙_ (WeightModuleB r)) := by
  have hr0 : r ≠ 0 := by omega
  rw [TensorCat.ribbonDim, ribbonTrace_eq_trace]
  have h1 := trace_Kinv_pow (standardModule r i) (Pi.basisFun ℂ (Fin (Nat.succ i)))
    (wt := fun j => (i : ℕ) - 2 * (j : ℕ)) (fun j => by
      rw [Pi.basisFun_apply]; exact highestWeightRep_H_single _ j) (r - 1)
  have h2 : (𝟙 (standardModule r i) : standardModule r i ⟶ standardModule r i).hom.1 = 1 := rfl
  rw [h2, mul_one, h1]
  congr 1
  -- `q ^ (-(i - 2 j) (r - 1))` is `(-1) ^ i q ^ (i - 2 j)`
  have h3 : ∀ j : ℕ, CGP.qPow r (-(((i : ℕ) - 2 * j) * ((r - 1 : ℕ) : ℂ))) =
      (-1) ^ (i : ℕ) * CGP.qPow r ((i : ℕ) - 2 * j) := by
    intro j
    have h4 : CGP.qPow r ((((2 * j - (i : ℕ) : ℤ) * r : ℤ)) : ℂ) = (-1) ^ (i : ℕ) := by
      rw [CGP.qPow_intCast_eq_zpow, mul_comm, zpow_mul, zpow_natCast, ← CGP.qPow_natCast_eq_pow,
        CGP.qPow_cast_self hr0, zpow_sub₀ (by norm_num), zpow_mul, zpow_natCast, zpow_two,
        neg_one_mul, neg_neg, one_pow, zpow_natCast, one_div, ← inv_pow, inv_neg_one]
    rw [← h4, CGP.qPow_mul_qPow, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  have h5 := qBrace_natCast_mul r (i + 1) 1
  simp only [Nat.cast_add, Nat.cast_one, mul_one, add_sub_cancel_right] at h5
  rw [h5, mul_div_cancel_left₀ _ (CGP.QBrace.one_ne_zero hr), Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range fun j : ℕ => (-1) ^ (i : ℕ) * CGP.qPow r ((i : ℕ) - 2 * j)]
  exact Finset.sum_congr rfl fun j _ => h3 j

end Checks.UnrolledSl2
