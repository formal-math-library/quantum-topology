import Canon.AlgebraicTopology.Spectrum.SModule.RingSpectrum
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.SModule.RingSpectrum

/-- The unit `ℤ → ℤ/2`. -/
def zmodTwoUnit : 𝟙_ (ModuleCat ℤ) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2))

/-- The product `ℤ/2 ⊗[ℤ] ℤ/2 → ℤ/2`. -/
def zmodTwoMul : ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 2))

theorem zmodTwoUnit_apply (n : ℤ) : zmodTwoUnit.hom n = (n : ZMod 2) := by
  change algebraMap ℤ (ZMod 2) n = _
  exact map_intCast _ n

theorem zmodTwoMul_tmul (a b : ZMod 2) : zmodTwoMul.hom (a ⊗ₜ[ℤ] b) = a * b :=
  LinearMap.mul'_apply

/-- The `ℤ`-ring spectrum `ℤ/2` in `ModuleCat ℤ`: unit `ℤ → ℤ/2`, product the multiplication of
`ℤ/2`. Stand-in for `H𝔽₂` as an `Hℤ`-ring spectrum (EKMM Def. V.2.1, p. 95). -/
def zmodTwo : CategoryTheory.RingSpectrum (ModuleCat ℤ) where
  carrier := ModuleCat.of ℤ (ZMod 2)
  unit := zmodTwoUnit
  mul := zmodTwoMul
  unit_mul := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (n : ℤ) (a : ZMod 2)
    change zmodTwoMul.hom (zmodTwoUnit.hom n ⊗ₜ[ℤ] a) = n • a
    rw [zmodTwoMul_tmul, zmodTwoUnit_apply, zsmul_eq_mul]
  mul_unit := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (a : ZMod 2) (n : ℤ)
    change zmodTwoMul.hom (a ⊗ₜ[ℤ] zmodTwoUnit.hom n) = n • a
    rw [zmodTwoMul_tmul, zmodTwoUnit_apply, zsmul_eq_mul, mul_comm]

/-- `zmodTwo` is not the zero object: its unit sends `1` to `1 ≠ 0`. -/
theorem zmodTwo_unit_one_ne_zero : zmodTwoUnit.hom 1 ≠ 0 := by
  rw [zmodTwoUnit_apply]
  exact one_ne_zero

/-- `ℤ/2` is an associative `ℤ`-ring spectrum. -/
theorem zmodTwo_isAssociative : zmodTwo.IsAssociative := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro (a : ZMod 2) (b : ZMod 2) (c : ZMod 2)
  change zmodTwoMul.hom (zmodTwoMul.hom (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) =
    zmodTwoMul.hom (a ⊗ₜ[ℤ] zmodTwoMul.hom (b ⊗ₜ[ℤ] c))
  rw [zmodTwoMul_tmul, zmodTwoMul_tmul, zmodTwoMul_tmul, zmodTwoMul_tmul, mul_assoc]

/-- The action `ℤ/2 ⊗[ℤ] (ℤ/2)² → (ℤ/2)²`, `a ⊗ v ↦ a • v`. -/
def freeTwoAct :
    ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (Fin 2 → ZMod 2) ⟶
      ModuleCat.of ℤ (Fin 2 → ZMod 2) :=
  ModuleCat.ofHom <| TensorProduct.lift
    ((LinearMap.lsmul (ZMod 2) (Fin 2 → ZMod 2)).restrictScalars₁₂ ℤ ℤ)

theorem freeTwoAct_tmul (a : ZMod 2) (v : Fin 2 → ZMod 2) :
    freeTwoAct.hom (a ⊗ₜ[ℤ] v) = a • v :=
  TensorProduct.lift.tmul _ _

/-- The free module `(ℤ/2)²` of rank two over the `ℤ`-ring spectrum `ℤ/2` in `ModuleCat ℤ`,
acting by scalar multiplication (EKMM §V.2, p. 95). -/
def zmodTwoFreeTwo : zmodTwo.Mod where
  carrier := ModuleCat.of ℤ (Fin 2 → ZMod 2)
  act := freeTwoAct
  unit_act := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (n : ℤ) (v : Fin 2 → ZMod 2)
    change freeTwoAct.hom (zmodTwoUnit.hom n ⊗ₜ[ℤ] v) = n • v
    rw [freeTwoAct_tmul, zmodTwoUnit_apply, Int.cast_smul_eq_zsmul]
  mul_act _ := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro (a : ZMod 2) (b : ZMod 2) (v : Fin 2 → ZMod 2)
    change freeTwoAct.hom (zmodTwoMul.hom (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] v) =
      freeTwoAct.hom (a ⊗ₜ[ℤ] freeTwoAct.hom (b ⊗ₜ[ℤ] v))
    rw [zmodTwoMul_tmul, freeTwoAct_tmul, freeTwoAct_tmul, freeTwoAct_tmul, mul_smul]

/-- The action of `zmodTwoFreeTwo` is not the zero map. -/
theorem zmodTwoFreeTwo_act_ne_zero : freeTwoAct.hom (1 ⊗ₜ[ℤ] fun _ => 1) ≠ 0 := by
  rw [freeTwoAct_tmul, one_smul]
  intro h
  exact one_ne_zero (congrFun h 0)

end HT.Witnesses.AlgebraicTopology.Spectrum.SModule.RingSpectrum
