import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith

universe u w

namespace CategoryTheory.MoritaAlgRegime

open CategoryTheory Bicategory Opposite Quaternion

attribute [local instance] Bimod.monBicategory

/-- Both ways, over every field `K`: a bimodule between finite-dimensional `K`-algebras lies in
the class of 1-cells of `Alg_K` exactly when it is finite-dimensional over `K`.
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
theorem finiteClass_mem_iff (K : Type u) [Field K]
    (A B : {A : AlgCat.{u} K // FiniteDimensional K A})
    (M : Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A.1)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B.1)) :
    (MoritaAlg.finiteClass K).mem (a := A) (b := B) (InducedBicategory.mkHom M) ↔
      Module.Finite K M.X :=
  Iff.rfl

/-- Off the source's regime: `ℝ` is not algebraically closed, and the
regular bimodule of the quaternions `ℍ`, a finite-dimensional `ℝ`-algebra, lies in the class of
1-cells of `Alg_ℝ`; its carrier has dimension `4` over `ℝ`.
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
theorem quaternion_regular_mem_finiteClass :
    ¬ IsAlgClosed ℝ ∧
      (MoritaAlg.finiteClass ℝ).mem
        (a := (⟨AlgCat.of ℝ ℍ[ℝ], inferInstance⟩ : {A : AlgCat.{0} ℝ // FiniteDimensional ℝ A}))
        (b := (⟨AlgCat.of ℝ ℍ[ℝ], inferInstance⟩ : {A : AlgCat.{0} ℝ // FiniteDimensional ℝ A}))
        (InducedBicategory.mkHom
          (Bimod.regular (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of ℝ ℍ[ℝ])))) ∧
      Module.finrank ℝ
        (Bimod.regular (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj
          (AlgCat.of ℝ ℍ[ℝ]))).X = 4 := by
  refine ⟨fun h => ?_, (inferInstance : FiniteDimensional ℝ ℍ[ℝ]), ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℝ) two_pos
    nlinarith [sq_nonneg z]
  · exact Quaternion.finrank_eq_four

/-- Off the source's regime: `Alg_ℝ` has a 1-cell from the quaternions `ℍ` to themselves whose
carrier has dimension `4` over `ℝ`.
Catalogue: qt-def-the-sub-2-categories-alg-k-and-algl-k-of-alg-k. -/
theorem quaternion_finDim_hom :
    ∃ f : (⟨⟨AlgCat.of ℝ ℍ[ℝ], inferInstance⟩⟩ : MoritaAlg.FinDim ℝ) ⟶
        (⟨⟨AlgCat.of ℝ ℍ[ℝ], inferInstance⟩⟩ : MoritaAlg.FinDim ℝ),
      Module.finrank ℝ f.1.hom.X = 4 :=
  ⟨⟨InducedBicategory.mkHom
      (Bimod.regular (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of ℝ ℍ[ℝ]))),
    (inferInstance : FiniteDimensional ℝ ℍ[ℝ])⟩, Quaternion.finrank_eq_four⟩

/-- Over every commutative ring `k`: the 2-cell of a bimodule map `φ` is `φ` at the single
objects.
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem ofBimoduleMap_app (k A B : Type w) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {M N : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (φ : M →ₗ[k] N) (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m)
    (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m) (m : M) :
    (((LinearProfunctor.ofBimoduleMap k A B φ hA hB).hom.app (op (SingleObj.star B))).app
      (SingleObj.star A)).hom m = φ m :=
  rfl

/-- Over `ℚ`: right multiplication by `E₁₂` is a map of
`(M₂(ℚ), ℚ)`-bimodules `M₂(ℚ) → M₂(ℚ)`, and its 2-cell sends `E₂₁` to `E₂₁ E₁₂ = E₂₂`.
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem ofBimoduleMap_matrix_probe :
    ∃ (hA : ∀ (a m : Matrix (Fin 2) (Fin 2) ℚ),
        LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) (a • m) =
          a • LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) m)
      (hB : ∀ (b : ℚᵐᵒᵖ) (m : Matrix (Fin 2) (Fin 2) ℚ),
        LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) (b • m) =
          b • LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) m),
      (((LinearProfunctor.ofBimoduleMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
          (LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ)) hA hB).hom.app
          (op (SingleObj.star ℚ))).app (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))).hom
          (Matrix.single 1 0 1) = (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun a m => ?_, fun b m => ?_, ?_⟩
  · rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, ← MulOpposite.op_unop b,
      op_smul_eq_smul, op_smul_eq_smul, Matrix.smul_mul]
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]

end CategoryTheory.MoritaAlgRegime
