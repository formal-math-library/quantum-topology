import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Positive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear functionals on cusp forms of weight two

The Petersson product is linear in the first argument and Hermitian. If the space of cusp forms has
finite dimension, every linear functional on it is `h ↦ ⟨h, F⟩` for a cusp form `F`.

## Main results

* `ComplementaryLemmas.Haberland.peterssonProduct_conj`
* `ComplementaryLemmas.Haberland.exists_eq_peterssonProduct`
-/

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped Real ComplexConjugate MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

/-- The period from `0` to `i∞` is additive. -/
theorem cuspPeriod_add (f g : CuspForm Γ 2) (s : SL(2, ℤ)) :
    cuspPeriod (⇑f + ⇑g) s = cuspPeriod f s + cuspPeriod g s := by
  have h (f : CuspForm Γ 2) : IntegrableOn
      (fun t : ℝ ↦ (⇑f ∣[(2 : ℤ)] s) (ofComplex (t * I))) (Ioi 0) := by
    refine (hasDecayingPrimitive_slash f s).integrableOn_imaginaryAxis ?_
    rw [← SlashAction.slash_mul]
    exact hasDecayingPrimitive_slash f _
  simp only [cuspPeriod, SlashAction.add_slash, Pi.add_apply]
  rw [integral_add (h f) (h g), mul_add]

/-- The period of a multiple. -/
theorem cuspPeriod_smul (c : ℂ) (f : ℍ → ℂ) (s : SL(2, ℤ)) :
    cuspPeriod (c • f) s = c * cuspPeriod f s := by
  simp only [cuspPeriod, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul,
    integral_const_mul]
  ring

variable [Γ.HasDetOne]

/-- The Petersson product is Hermitian. -/
theorem peterssonProduct_conj (f g : CuspForm Γ 2) :
    conj (CuspForm.peterssonProduct Γ 2 f g) = CuspForm.peterssonProduct Γ 2 g f := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  rw [peterssonProduct_eq_finsum_integral, peterssonProduct_eq_finsum_integral,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← integral_conj]
  simp only [map_mul, conj_conj, mul_comm]

/-- The Petersson product is additive in the first argument. -/
theorem peterssonProduct_add_left (f f' g : CuspForm Γ 2) :
    CuspForm.peterssonProduct Γ 2 (f + f') g =
      CuspForm.peterssonProduct Γ 2 f g + CuspForm.peterssonProduct Γ 2 f' g := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  have h : (48 * π ^ 2 * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine mul_left_cancel₀ h ?_
  simp only [mul_add, peterssonProduct_eq_finsum_cuspPeriod, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib, FunLike.coe_add, cuspPeriod_add, add_mul]

/-- The Petersson product is homogeneous in the first argument. -/
theorem peterssonProduct_smul_left (c : ℂ) (f g : CuspForm Γ 2) :
    CuspForm.peterssonProduct Γ 2 (c • f) g = c * CuspForm.peterssonProduct Γ 2 f g := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  have h : (48 * π ^ 2 * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine mul_left_cancel₀ h ?_
  rw [mul_left_comm, peterssonProduct_eq_finsum_cuspPeriod, peterssonProduct_eq_finsum_cuspPeriod,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  simp only [FunLike.coe_smul, cuspPeriod_smul, mul_assoc]

/-- The functionals `h ↦ ⟨h, F⟩`. -/
def peterssonFunctionals (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] :
    Submodule ℂ (Module.Dual ℂ (CuspForm Γ 2)) where
  carrier := {φ | ∃ F, ∀ h, φ h = CuspForm.peterssonProduct Γ 2 h F}
  zero_mem' := ⟨0, fun h ↦ by
    rw [← peterssonProduct_conj, ← zero_smul ℂ (0 : CuspForm Γ 2), peterssonProduct_smul_left]
    simp⟩
  add_mem' := by
    rintro φ ψ ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F + G, fun h ↦ ?_⟩
    rw [← peterssonProduct_conj, peterssonProduct_add_left, map_add, peterssonProduct_conj,
      peterssonProduct_conj, LinearMap.add_apply, hF, hG]
  smul_mem' := by
    rintro c φ ⟨F, hF⟩
    refine ⟨conj c • F, fun h ↦ ?_⟩
    rw [← peterssonProduct_conj, peterssonProduct_smul_left, map_mul, conj_conj,
      peterssonProduct_conj, LinearMap.smul_apply, hF, smul_eq_mul]

/-- Every linear functional on the cusp forms is the Petersson product with a cusp form. -/
theorem exists_eq_peterssonProduct [FiniteDimensional ℂ (CuspForm Γ 2)]
    (φ : Module.Dual ℂ (CuspForm Γ 2)) :
    ∃ F, ∀ h, φ h = CuspForm.peterssonProduct Γ 2 h F := by
  have h1 : (peterssonFunctionals Γ).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
    by_contra h0
    obtain ⟨r, hr, h⟩ := peterssonProduct_self_pos h0
    let φ : Module.Dual ℂ (CuspForm Γ 2) :=
      { toFun h := CuspForm.peterssonProduct Γ 2 h f
        map_add' h h' := peterssonProduct_add_left h h' f
        map_smul' c h := peterssonProduct_smul_left c h f }
    have h2 := (Submodule.mem_dualCoannihilator f).1 hf φ ⟨f, fun _ ↦ rfl⟩
    exact hr.ne' (ofReal_eq_zero.1 (h.symm.trans h2))
  have h2 : peterssonFunctionals Γ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := peterssonFunctionals Γ), h1,
      Submodule.dualAnnihilator_bot]
  exact h2.ge (Submodule.mem_top (x := φ))

end ComplementaryLemmas.Haberland
