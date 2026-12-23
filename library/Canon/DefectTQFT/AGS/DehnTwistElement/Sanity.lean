import Canon.DefectTQFT.AGS.DehnTwistElement
import Canon.AGS.ModuliAlgebra.Sanity
import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# Tests for the element of a Dehn twist

* In a modular category the element of the Dehn twist of a monodromy whose characters are those
  of the class `x`, `c(b) = s_{x b} / d(x)`, is the twist of `x`; for the unit matrix it is `1`.
* If the characters of `M` multiply by the fusion rules it has the inverse `∑ θ_a⁻¹ χ^a`.
* In the category of `ℤ/3` with the cube root of unity `ω` the element of the Dehn twist at the
  class `1` is `ω`.
-/

namespace DefectTQFT.DehnTwistElementSanity

universe w v u

open CategoryTheory MonoidalCategory MonObj TensorCat _root_.AGS _root_.AGS.ModuliAlgebraSanity
  groupCohomology
open scoped BigOperators

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {A : C}

variable [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]

/-- The element of the Dehn twist of a monodromy with the characters of the class `x` is the
twist of `x`. -/
theorem dehnTwistElement_of_character (h : IsModular k θ) (M : Monodromy A)
    (x : TensorCat.SimpleClass C) (u : 𝟙_ C ⟶ A)
    (hM : ∀ b : TensorCat.SimpleClass C,
      quantumTrace θ M b.out = (sMatrix k θ x b / ribbonScalarDim k θ x.out) • u) :
    dehnTwistElement k θ M = twistScalar k θ x.out • u := by
  classical
  rw [dehnTwistElement, finsum_eq_sum_of_fintype,
    Finset.sum_eq_single x (fun b _ hb => by
      rw [characterProjection_of_character k h M x u hM b, if_neg hb, smul_zero])
      fun hx => absurd (Finset.mem_univ x) hx,
    characterProjection_of_character k h M x u hM x, if_pos rfl]

/-- For the unit matrix the projection at the unit class is the unit, the others vanish, and so
the element of the Dehn twist is the unit. -/
theorem dehnTwistElement_one [MonObj A] (h : IsModular k θ) :
    dehnTwistElement k θ (1 : Monodromy A) = η[A] := by
  have := h.1.1
  have e : twistScalar k θ (SimpleClass.unit k C).out = 1 := h.1.2.1.twistScalar_unit_out k
  rw [dehnTwistElement_of_character k h _ (SimpleClass.unit k C) η[A] fun b => ?_, e, one_smul]
  rw [ModuliAlgebraSanity.quantumTrace_one, sMatrix_unit_left,
    ribbonScalarDim_unit_out k θ h.1.2.1, div_one,
    ← ModularSanity.ribbonScalarDim_smul_id_unit k θ IsFusion.unit_end, Linear.smul_comp,
    Category.id_comp]

variable [DecidableEq (TensorCat.SimpleClass C)]

/-- Then the element of the Dehn twist is invertible: its product with `∑ θ_a⁻¹ χ^a` is the
character of the unit object. -/
theorem invariantMul_dehnTwistElement [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] [MonObj A] (h : IsModular k θ) (M : Monodromy A)
    (hM : ∀ b b' : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M b.out) (quantumTrace θ M b'.out) =
        ∑ w : TensorCat.SimpleClass C,
          (fusionCoeff k b.out b'.out w.out : k) • quantumTrace θ M w.out)
    (hθ : ∀ a : TensorCat.SimpleClass C, twistScalar k θ a.out ≠ 0) :
    invariantMul (dehnTwistElement k θ M)
        (∑ a : TensorCat.SimpleClass C, (twistScalar k θ a.out)⁻¹ • characterProjection k θ M a) =
      quantumTrace θ M (SimpleClass.unit k C).out := by
  rw [dehnTwistElement, finsum_eq_sum_of_fintype, invariantMul_sum_smul,
    ← sum_characterProjection k h M]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [invariantMul_characterProjection k h M hM, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_inv_cancel₀ (hθ a), one_smul]

end General


/-- In the category of `ℤ/3` the element of the Dehn twist at the class `1` is `ω`. -/
theorem dehnTwistElement_cube :
    dehnTwistElement ℂ (VecG.twist cubeCocycle)
        (classMonodromy (k := ℂ) (VecG.twist cubeCocycle) cubeClass) =
      (cubeRoot : ℂ) • 𝟙 (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))) := by
  have := isModular_cube.1.1
  have : Finite (TensorCat.SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))) :=
    isModular_cube.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass
      (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)))
  rw [dehnTwistElement_of_character ℂ isModular_cube _ cubeClass _
    (fun b => quantumTrace_classMonodromy cubeClass b)]
  congr 1
  rw [twistScalar, VecG.endScalar_twist_out]
  change ((cubeRoot ^ (1 * 1) : ℂˣ) : ℂ) = _
  rw [pow_one]

end DefectTQFT.DehnTwistElementSanity
