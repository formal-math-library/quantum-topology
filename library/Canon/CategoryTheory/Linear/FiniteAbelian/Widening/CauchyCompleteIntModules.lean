import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic

universe u

namespace CategoryTheory.CauchyCompleteIntModules

open CategoryTheory Limits

theorem isCauchyComplete_moduleCat_int : IsCauchyComplete (ModuleCat.{0} ℤ) :=
  { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

theorem isEmpty_linear_moduleCat_int (k : Type u) [Field k] :
    IsEmpty (Linear k (ModuleCat.{0} ℤ)) := by
  refine ⟨fun L => ?_⟩
  by_cases h2 : (2 : k) = 0
  · let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := 𝟙 _
    have hf : f + f = 0 := by
      rw [← two_smul k f, h2, zero_smul]
    have h := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ.hom (1 : ℤ)) hf
    simp [f] at h
  · let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
    have hg2 : g + g = 0 := by
      ext
      simp only [ModuleCat.hom_add, ModuleCat.hom_zero, LinearMap.add_apply,
        LinearMap.zero_apply]
      change ((1 : ℤ) : ZMod 2) + ((1 : ℤ) : ZMod 2) = 0
      rw [Int.cast_one]
      decide
    have hg : g = 0 := by
      rw [← one_smul k g, ← inv_mul_cancel₀ h2, mul_smul, two_smul, hg2, smul_zero]
    have h := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) => φ.hom (1 : ℤ)) hg
    change ((1 : ℤ) : ZMod 2) = 0 at h
    exact absurd h (by decide)

end CategoryTheory.CauchyCompleteIntModules
