import Canon.Lemmas.FormalHom.Basic
import Canon.Other.Proofs.Lemmas.Algebra.Adic.SeriesEnd
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory

/-!
# Series of linear maps as linear maps over formal power series

For finite free modules a sequence of linear maps, read as a series in the parameter, is a linear
map over the power series between the extended modules, and every one arises once.

## Main definitions

* `Bridge.FormalRep.seriesHom`: the linear map of a series.

## Main results

* `Bridge.FormalRep.seriesHom_comp`: composition is the Cauchy product.
* `Bridge.FormalRep.seriesHom_bijective`: every linear map is that of one series.
* `Bridge.FormalRep.seriesHom_rTensor`, `Bridge.FormalRep.seriesHom_lTensor`: tensor products.
* `Bridge.FormalRep.isAdicSum_seriesEnd`: the series of endomorphisms sum adically.
-/

open scoped TensorProduct
open Finset (antidiagonal)
open TensorProduct.AlgebraTensorModule (distribBaseChange)

noncomputable section

namespace Bridge.FormalRep

open Canon (tensorCoeff ofTensorCoeff seriesEnd)

variable {k : Type*} [CommRing k] {M N P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P]

/-- An extended linear map acts on each coefficient. -/
theorem tensorCoeff_baseChange (f : M →ₗ[k] N) (m : ℕ) (x : PowerSeries k ⊗[k] M) :
    tensorCoeff k N m (f.baseChange (PowerSeries k) x) = f (tensorCoeff k M m x) := by
  induction x with
  | zero => simp
  | tmul p v => simp
  | add x y hx hy => simp [hx, hy]

section Hom

variable [Module.Free k N] [Module.Finite k N]

/-- The linear map over the power series of a series of linear maps. -/
def seriesHom (f : ℕ → (M →ₗ[k] N)) :
    PowerSeries k ⊗[k] M →ₗ[PowerSeries k] PowerSeries k ⊗[k] N :=
  LinearMap.liftBaseChange (PowerSeries k) (ofTensorCoeff k N ∘ₗ LinearMap.pi f)

/-- The coefficients of a value are given by the Cauchy product. -/
theorem tensorCoeff_seriesHom (f : ℕ → (M →ₗ[k] N)) (x : PowerSeries k ⊗[k] M) (m : ℕ) :
    tensorCoeff k N m (seriesHom f x) =
      ∑ p ∈ antidiagonal m, f p.1 (tensorCoeff k M p.2 x) := by
  induction x with
  | zero => simp
  | tmul p v =>
    simp only [seriesHom, LinearMap.liftBaseChange_tmul, Canon.tensorCoeff_smul,
      LinearMap.comp_apply, LinearMap.pi_apply, Canon.tensorCoeff_ofTensorCoeff,
      Canon.tensorCoeff_tmul, map_smul]
    exact (Finset.Nat.sum_antidiagonal_swap (n := m)
      (f := fun q => PowerSeries.coeff q.2 p • f q.1 v))
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]

/-- The coefficients of the value at an extended vector. -/
theorem tensorCoeff_seriesHom_tmul (f : ℕ → (M →ₗ[k] N)) (v : M) (m : ℕ) :
    tensorCoeff k N m (seriesHom f ((1 : PowerSeries k) ⊗ₜ[k] v)) = f m v := by
  simp [seriesHom]

/-- A constant series gives the extended map. -/
theorem seriesHom_const (f : M →ₗ[k] N) :
    seriesHom (FormalHom.const f) = f.baseChange (PowerSeries k) :=
  LinearMap.ext fun x => Canon.tensorCoeff_ext fun m => by
    rw [tensorCoeff_seriesHom, tensorCoeff_baseChange, Finset.sum_eq_single (0, m)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have : a ≠ 0 := fun e => hne (Prod.ext e (by simpa [e] using hab))
      simp [FormalHom.const_of_ne f this]
    · simp

/-- The linear map of a sum of series. -/
theorem seriesHom_add (f f' : ℕ → (M →ₗ[k] N)) :
    seriesHom (f + f') = seriesHom f + seriesHom f' :=
  LinearMap.ext fun x => Canon.tensorCoeff_ext fun m => by
    simp [tensorCoeff_seriesHom, Finset.sum_add_distrib]

/-- Composition is the Cauchy product. -/
theorem seriesHom_comp [Module.Free k P] [Module.Finite k P] (g : ℕ → (N →ₗ[k] P))
    (f : ℕ → (M →ₗ[k] N)) : seriesHom (FormalHom.comp g f) = seriesHom g ∘ₗ seriesHom f :=
  LinearMap.ext fun x => Canon.tensorCoeff_ext fun m => by
    simp only [LinearMap.comp_apply, tensorCoeff_seriesHom, FormalHom.comp_apply,
      LinearMap.sum_apply, map_sum, Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨l, r⟩⟩ ↦ ⟨(l, r + j), (r, j)⟩)
      (fun ⟨⟨i, _⟩, ⟨l, r⟩⟩ ↦ ⟨(i + l, r), (i, l)⟩) <;>
      aesop (add simp [add_assoc])

/-- Every linear map over the power series is that of one series. -/
theorem seriesHom_bijective :
    Function.Bijective (seriesHom : (ℕ → (M →ₗ[k] N)) → _) :=
  ⟨fun f f' h => funext fun m => LinearMap.ext fun v => by
      rw [← tensorCoeff_seriesHom_tmul f, h, tensorCoeff_seriesHom_tmul],
    fun g => ⟨fun m => tensorCoeff k N m ∘ₗ (g.restrictScalars k) ∘ₗ
        TensorProduct.mk k (PowerSeries k) M 1, by
      refine LinearMap.ext fun x => ?_
      induction x with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul p v =>
        rw [← mul_one p, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
        congr 1
        exact Canon.tensorCoeff_ext fun m => by simp [tensorCoeff_seriesHom_tmul]⟩⟩

end Hom

section End

variable [Module.Free k M] [Module.Finite k M]

/-- A series of endomorphisms acts by its action. -/
theorem seriesHom_ofSeries (a : PowerSeries (Module.End k M)) :
    seriesHom (FormalHom.ofSeries a) = seriesEnd k M a :=
  LinearMap.ext fun x => Canon.tensorCoeff_ext fun m => by
    simp [tensorCoeff_seriesHom, Canon.tensorCoeff_seriesEnd, FormalHom.ofSeries_apply]

/-- A series of scalars acts by multiplication. -/
theorem seriesEnd_algebraMap (s : PowerSeries k) :
    seriesEnd k M (PowerSeries.map (algebraMap k (Module.End k M)) s) = s • 1 :=
  LinearMap.ext fun x => Canon.tensorCoeff_ext fun m => by
    simp [Canon.tensorCoeff_seriesEnd, Canon.tensorCoeff_smul, Module.algebraMap_end_apply]

end End

section Tensor

variable [Module.Free k N] [Module.Finite k N] [Module.Free k P] [Module.Finite k P]

omit [Module.Free k N] [Module.Finite k N] [Module.Free k P] [Module.Finite k P] in
/-- The coefficients of a tensor product with an extended vector. -/
theorem tensorCoeff_distrib_symm_left (x : PowerSeries k ⊗[k] M) (w : P) (m : ℕ) :
    tensorCoeff k (M ⊗[k] P) m ((distribBaseChange k (PowerSeries k) M P).symm
      (x ⊗ₜ[PowerSeries k] ((1 : PowerSeries k) ⊗ₜ[k] w))) = tensorCoeff k M m x ⊗ₜ[k] w := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
  | tmul p v => simp [TensorProduct.smul_tmul']

omit [Module.Free k N] [Module.Finite k N] [Module.Free k P] [Module.Finite k P] in
/-- The coefficients of a tensor product with an extended vector on the left. -/
theorem tensorCoeff_distrib_symm_right (w : P) (x : PowerSeries k ⊗[k] M) (m : ℕ) :
    tensorCoeff k (P ⊗[k] M) m ((distribBaseChange k (PowerSeries k) P M).symm
      (((1 : PowerSeries k) ⊗ₜ[k] w) ⊗ₜ[PowerSeries k] x)) = w ⊗ₜ[k] tensorCoeff k M m x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  | tmul p v => simp [TensorProduct.tmul_smul]

/-- The tensor product of a series with an identity on the right. -/
theorem seriesHom_rTensor (f : ℕ → (M →ₗ[k] N)) :
    seriesHom (FormalHom.rTensor P f) =
      (distribBaseChange k (PowerSeries k) N P).symm.toLinearMap ∘ₗ
        (seriesHom f).rTensor (PowerSeries k ⊗[k] P) ∘ₗ
          (distribBaseChange k (PowerSeries k) M P).toLinearMap :=
  Canon.WeightRepresentation.baseChange_ext₂ fun v w => Canon.tensorCoeff_ext fun m => by
    simp [tensorCoeff_seriesHom_tmul, tensorCoeff_distrib_symm_left, FormalHom.rTensor]

/-- The tensor product of a series with an identity on the left. -/
theorem seriesHom_lTensor (f : ℕ → (M →ₗ[k] N)) :
    seriesHom (FormalHom.lTensor P f) =
      (distribBaseChange k (PowerSeries k) P N).symm.toLinearMap ∘ₗ
        (seriesHom f).lTensor (PowerSeries k ⊗[k] P) ∘ₗ
          (distribBaseChange k (PowerSeries k) P M).toLinearMap :=
  Canon.WeightRepresentation.baseChange_ext₂ fun w v => Canon.tensorCoeff_ext fun m => by
    simp [tensorCoeff_seriesHom_tmul, tensorCoeff_distrib_symm_right, FormalHom.lTensor]

end Tensor

section Sum

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M] {E : Type*}
  [AddCommGroup E] [Module (PowerSeries k) E]

/-- A series of endomorphisms is the adic sum of its extended coefficients. -/
theorem isAdicSum_seriesEnd (e : (PowerSeries k ⊗[k] M) ≃ₗ[PowerSeries k] E)
    (a : PowerSeries (Module.End k M)) :
    Canon.WeightRepresentation.IsAdicSum
      (fun m => e.conj ((PowerSeries.coeff m a).baseChange (PowerSeries k)))
      (e.conj (seriesEnd k M a)) := by
  intro N x
  refine ⟨e.conj (seriesEnd k M (PowerSeries.mk fun m => PowerSeries.coeff (m + N) a)) x, ?_⟩
  conv_lhs => arg 1; rw [Canon.seriesEnd_eq_sum_add N]
  simp [map_sum, LinearMap.sum_apply]

end Sum

end Bridge.FormalRep

end
