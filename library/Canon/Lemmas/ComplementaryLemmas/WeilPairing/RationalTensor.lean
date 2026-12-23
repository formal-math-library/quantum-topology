import Mathlib.RingTheory.Localization.BaseChange

/-!
# Rational vector spaces spanned by abelian groups

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.rationalExtension`: the `ℚ`-bilinear extension of a biadditive map.
* `ComplementaryLemmas.WeilPairing.rational_bilinear_ext`: a bilinear map on `ℚ ⊗ M` and `ℚ ⊗ N` is
  determined by its values on `M` and `N`.
* `ComplementaryLemmas.WeilPairing.exists_eq_smul_tmul`: every element of `ℚ ⊗ M` is a rational multiple of
  an element of `M`.
-/

open scoped TensorProduct nonZeroDivisors

noncomputable section

namespace ComplementaryLemmas.WeilPairing

/-- The `ℚ`-bilinear extension of a biadditive map. -/
def rationalExtension {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →+ N →+ P) : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] N →ₗ[ℚ] ℚ ⊗[ℤ] P :=
  LinearMap.liftBaseChange ℚ (LinearMap.baseChangeHom ℤ ℚ N P ∘ₗ
    (AddMonoidHom.mk' (fun m => (f m).toIntLinearMap) fun m m' => by
      ext n
      simp).toIntLinearMap)

theorem rationalExtension_tmul_tmul {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : M →+ N →+ P) (q r : ℚ) (m : M) (n : N) :
    rationalExtension f (q ⊗ₜ m) (r ⊗ₜ n) = (q * r) ⊗ₜ[ℤ] f m n := by
  rw [rationalExtension, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply]
  change q • (r ⊗ₜ[ℤ] f m n) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

theorem tmul_eq_smul {M : Type*} [AddCommGroup M] (q : ℚ) (m : M) :
    q ⊗ₜ[ℤ] m = q • ((1 : ℚ) ⊗ₜ[ℤ] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A bilinear map on rational vector spaces `ℚ ⊗ M` and `ℚ ⊗ N` is determined by its values on `M`
and `N`. -/
theorem rational_bilinear_ext {M N W : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]
    [Module ℚ W] {f g : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] N →ₗ[ℚ] W}
    (h : ∀ m n, f (1 ⊗ₜ m) (1 ⊗ₜ n) = g (1 ⊗ₜ m) (1 ⊗ₜ n)) : f = g := by
  refine TensorProduct.AlgebraTensorModule.ext fun q m => TensorProduct.AlgebraTensorModule.ext
    fun r n => ?_
  rw [tmul_eq_smul q, tmul_eq_smul r, map_smul, map_smul, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, h]

/-- Every element of `ℚ ⊗ M` is a rational multiple of an element of `M`. -/
theorem exists_eq_smul_tmul {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ (q : ℚ) (m : M), x = q • ((1 : ℚ) ⊗ₜ[ℤ] m) := by
  obtain ⟨⟨m, s⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ M 1) x
  have hs : ((s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero s.2)
  refine ⟨((s : ℤ) : ℚ)⁻¹, m, ?_⟩
  rw [eq_inv_smul_iff₀ hs, Int.cast_smul_eq_zsmul]
  exact h

end ComplementaryLemmas.WeilPairing
