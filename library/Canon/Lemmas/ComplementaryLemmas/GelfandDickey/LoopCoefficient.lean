/-
Coefficients and poles of Laurent series with values in a vector space.
-/
import Canon.Algebra.Lie.Loop.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coefficients of Laurent series with values in a vector space

For a vector space `W` over a field `k`, the elements of `k((t)) ⊗ W` have coefficients in `W`,
which determine them. Those with coefficients in a subspace form the image of `k((t))` tensor that
subspace, and those in `t ^ N W[[t]]` are sums of tensors `f ⊗ x` with `f` in `t ^ N k[[t]]`.

* `ComplementaryLemmas.GelfandDickey.loopCoeff i`: the coefficient of `t ^ i`.
* `ComplementaryLemmas.GelfandDickey.loopSubmodule U`: the series with coefficients in the subspace `U`.
* `ComplementaryLemmas.GelfandDickey.loopPower N`: the series in `t ^ N W[[t]]`.
-/

namespace ComplementaryLemmas.GelfandDickey

open TensorProduct

variable {k W W' : Type*} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- The coefficient of `t ^ i` of a Laurent series with values in `W`. -/
noncomputable def loopCoeff (i : ℤ) : LaurentSeries k ⊗[k] W →ₗ[k] W :=
  TensorProduct.lid k W ∘ₗ (HahnSeries.coeff.linearMap i).rTensor W

@[simp]
theorem loopCoeff_tmul (i : ℤ) (f : LaurentSeries k) (x : W) :
    loopCoeff i (f ⊗ₜ[k] x) = f.coeff i • x := by
  simp [loopCoeff]

theorem loopCoeff_lTensor (i : ℤ) (T : W →ₗ[k] W') (x : LaurentSeries k ⊗[k] W) :
    loopCoeff i (T.lTensor (LaurentSeries k) x) = T (loopCoeff i x) := by
  induction x with
  | zero => simp
  | tmul f x => simp
  | add x y hx hy => simp [hx, hy]

/-- The coordinates of a series are the series of the coordinates. -/
theorem coeff_equivFinsuppOfBasisRight {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k W) (i : ℤ)
    (x : LaurentSeries k ⊗[k] W) (a : ι) :
    (equivFinsuppOfBasisRight e x a).coeff i = e.repr (loopCoeff i x) a := by
  induction x with
  | zero => simp
  | tmul f x => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- A series is determined by its coefficients. -/
theorem loop_ext {x y : LaurentSeries k ⊗[k] W} (h : ∀ i, loopCoeff i x = loopCoeff i y) :
    x = y := by
  classical
  refine (equivFinsuppOfBasisRight (Module.Basis.ofVectorSpace k W)).injective
    (Finsupp.ext fun a => ?_)
  ext i
  rw [coeff_equivFinsuppOfBasisRight, coeff_equivFinsuppOfBasisRight, h]

/-- The series with coefficients in a subspace. -/
noncomputable def loopSubmodule (U : Submodule k W) : Submodule k (LaurentSeries k ⊗[k] W) :=
  ⨅ i, U.comap (loopCoeff i)

theorem mem_loopSubmodule {U : Submodule k W} {x : LaurentSeries k ⊗[k] W} :
    x ∈ loopSubmodule U ↔ ∀ i, loopCoeff i x ∈ U := by
  simp [loopSubmodule]

theorem tmul_mem_loopSubmodule {U : Submodule k W} (f : LaurentSeries k) {x : W} (hx : x ∈ U) :
    f ⊗ₜ[k] x ∈ loopSubmodule U :=
  mem_loopSubmodule.2 fun i => by
    rw [loopCoeff_tmul]
    exact U.smul_mem _ hx

/-- The series with coefficients in a subspace are sums of tensors. -/
theorem loopSubmodule_eq_span (U : Submodule k W) :
    loopSubmodule U = Submodule.span k {u | ∃ (f : LaurentSeries k) (x : W), x ∈ U ∧
      u = f ⊗ₜ[k] x} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, hr⟩ := U.subtype.exists_leftInverse_of_injective (by simp)
    have h : x = U.subtype.lTensor (LaurentSeries k) (r.lTensor (LaurentSeries k) x) :=
      loop_ext fun i => by
        rw [loopCoeff_lTensor, loopCoeff_lTensor]
        exact congrArg U.subtype (LinearMap.congr_fun hr ⟨_, mem_loopSubmodule.1 hx i⟩).symm
    rw [h]
    generalize r.lTensor (LaurentSeries k) x = y
    induction y with
    | zero => simp
    | tmul f y => exact Submodule.subset_span ⟨f, y, y.2, rfl⟩
    | add y z hy hz =>
      rw [map_add]
      exact add_mem hy hz
  · rw [Submodule.span_le]
    rintro _ ⟨f, x, hx, rfl⟩
    exact tmul_mem_loopSubmodule f hx

/-- The series in `t ^ N W[[t]]`, without powers of `t` below the `N`-th. -/
noncomputable def loopPower (N : ℤ) : Submodule k (LaurentSeries k ⊗[k] W) :=
  ⨅ i : Set.Iio N, (loopCoeff i.1).ker

theorem mem_loopPower {N : ℤ} {x : LaurentSeries k ⊗[k] W} :
    x ∈ loopPower N ↔ ∀ i < N, loopCoeff i x = 0 := by
  simp [loopPower]

theorem loopPower_anti {M N : ℤ} (h : M ≤ N) :
    (loopPower N : Submodule k (LaurentSeries k ⊗[k] W)) ≤ loopPower M :=
  fun _ hx => mem_loopPower.2 fun i hi => mem_loopPower.1 hx i (hi.trans_le h)

/-- The series in `t ^ N W[[t]]` are sums of tensors `f ⊗ x` with `f` in `t ^ N k[[t]]`. -/
theorem loopPower_eq_span (N : ℤ) :
    (loopPower N : Submodule k (LaurentSeries k ⊗[k] W)) = Submodule.span k {u |
      ∃ (f : LaurentSeries k) (x : W), (∀ i < N, f.coeff i = 0) ∧ u = f ⊗ₜ[k] x} := by
  apply le_antisymm
  · classical
    intro x hx
    let e := Module.Basis.ofVectorSpace k W
    rw [← (equivFinsuppOfBasisRight e).symm_apply_apply x, equivFinsuppOfBasisRight_symm_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨_, e a, fun i hi => ?_, rfl⟩
    rw [coeff_equivFinsuppOfBasisRight, mem_loopPower.1 hx i hi]
    simp
  · rw [Submodule.span_le]
    rintro _ ⟨f, x, hf, rfl⟩
    exact mem_loopPower.2 fun i hi => by simp [hf i hi]

/-- Every series has a pole of finite order. -/
theorem exists_mem_loopPower (x : LaurentSeries k ⊗[k] W) : ∃ N : ℕ, x ∈ loopPower (-N : ℤ) := by
  induction x with
  | zero => exact ⟨0, zero_mem _⟩
  | tmul f x =>
    refine ⟨f.order.natAbs, mem_loopPower.2 fun i hi => ?_⟩
    rw [loopCoeff_tmul, HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, add_mem (loopPower_anti (by omega) hN) (loopPower_anti (by omega) hM)⟩

end ComplementaryLemmas.GelfandDickey
