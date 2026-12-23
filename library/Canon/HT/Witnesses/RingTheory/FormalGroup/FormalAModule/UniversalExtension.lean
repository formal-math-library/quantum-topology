import Canon.RingTheory.FormalGroup.FormalAModule.UniversalExtension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

open FormalAModule

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.UniversalExtension

/-- `b^3 ≡ b mod 3ℤ_3` (the kernel of `ℤ_3 → 𝔽_3` is `3ℤ_3`; Fermat in `𝔽_3`). -/
theorem padicInt_sub_pow_mem (b : ℤ_[3]) : b - b ^ 3 ∈ Ideal.span {((3 : ℕ) : ℤ_[3])} := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_pow, ZMod.pow_card, sub_self]

/-- The Lubin–Tate setting `(A, π, q, B, σ) = (ℤ_3, 3, 3, ℤ_3, id)` (30.1.7). -/
def settingThree : LubinTateSetting ℤ_[3] ((3 : ℕ) : ℤ_[3]) 3 ℤ_[3] where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by rw [PadicInt.maximalIdeal_eq_span_p, Algebra.algebraMap_self_apply]
  sub_pow_mem b := by
    rw [Algebra.algebraMap_self_apply, AlgHom.id_apply]
    exact padicInt_sub_pow_mem b

/-- `σ = id` in `settingThree`. -/
theorem settingThree_σ (c : ℤ_[3]) : (settingThree.σ : ℤ_[3] →+* ℤ_[3]) c = c := rfl

/-- The height-two map `η(x_0, x_1) = (3 x_1, x_0)` on `ℤ_3²` (`η e_0 = e_1`,
`η e_1 = 3 e_0`), semilinear for `σ = id`. -/
def etaThree :
    (Fin 2 → ℤ_[3]) →ₛₗ[(settingThree.σ : ℤ_[3] →+* ℤ_[3])] (Fin 2 → ℤ_[3]) where
  toFun x := ![((3 : ℕ) : ℤ_[3]) * x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [settingThree_σ, mul_left_comm]

/-- `η(x) = (3 x_1, x_0)`. -/
theorem etaThree_apply (x : Fin 2 → ℤ_[3]) :
    etaThree x = ![((3 : ℕ) : ℤ_[3]) * x 1, x 0] := rfl

/-- `η² = 3`. -/
theorem etaThree_etaThree (x : Fin 2 → ℤ_[3]) :
    etaThree (etaThree x) = algebraMap ℤ_[3] ℤ_[3] ((3 : ℕ) : ℤ_[3]) • x := by
  ext i; fin_cases i <;> simp [etaThree_apply]

/-- The lifting setting (30.2.19) over `ℤ_3` with `π = q = 3`, `σ = id`, `M = ℤ_3²` and
`η = ζ = (x_0, x_1) ↦ (3 x_1, x_0)`: `ℤ_3` is `3`-adically complete, `ηζ = ζη = 3`, `ζ² M = 3M`. -/
def liftingThree : LubinTateLiftingSetting settingThree etaThree where
  bijective_σ := Function.bijective_id
  isAdicComplete := by
    rw [Algebra.algebraMap_self_apply, ← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  ζ := etaThree.toAddMonoidHom
  map_σ_smul b x := etaThree.map_smulₛₗ b x
  η_ζ x := etaThree_etaThree x
  ζ_η x := etaThree_etaThree x
  exists_iterate_mem := ⟨2, fun x ↦ ⟨x, etaThree_etaThree x⟩⟩

/-- `N = {x | x_0 = 0} = ℤ_3 e_1`. -/
def kerZeroThree : Submodule ℤ_[3] (Fin 2 → ℤ_[3]) := LinearMap.ker (LinearMap.proj 0)

/-- Membership in `kerZeroThree`. -/
theorem mem_kerZeroThree (x : Fin 2 → ℤ_[3]) : x ∈ kerZeroThree ↔ x 0 = 0 := LinearMap.mem_ker

/-- `x ↦ x_0` is onto `ℤ_3`. -/
theorem proj_zero_surjective :
    Function.Surjective (LinearMap.proj 0 : (Fin 2 → ℤ_[3]) →ₗ[ℤ_[3]] ℤ_[3]) :=
  fun b ↦ ⟨fun _ ↦ b, rfl⟩

/-- The additive kernel (30.3.1) `N = ℤ_3 e_1 = {x | x_0 = 0}` of `liftingThree`: `N` and
`M/N ≅ ℤ_3` are free, and `N + 3M = {x | x_0 ∈ 3ℤ_3} = ζM`. -/
def kernelThree : AdditiveKernel liftingThree where
  N := kerZeroThree
  free := .of_basis (Submodule.basisOfPid (Pi.basisFun ℤ_[3] (Fin 2)) kerZeroThree).2
  free_quotient :=
    .of_equiv (LinearMap.quotKerEquivOfSurjective _ proj_zero_surjective).symm
  add_pi_eq_range_ζ x := by
    simp only [Algebra.algebraMap_self_apply]
    constructor
    · rintro ⟨n, hn, z, rfl⟩
      refine ⟨![n 1 + ((3 : ℕ) : ℤ_[3]) * z 1, z 0], ?_⟩
      have h0 := (mem_kerZeroThree n).mp hn
      ext i; fin_cases i <;> simp [liftingThree, etaThree_apply, h0]
    · rintro ⟨z, rfl⟩
      refine ⟨![0, z 0], (mem_kerZeroThree _).mpr rfl, ![z 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [liftingThree, etaThree_apply]

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.UniversalExtension
