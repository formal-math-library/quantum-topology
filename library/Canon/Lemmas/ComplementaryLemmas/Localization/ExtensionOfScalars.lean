import Canon.RepresentationTheory.Lie.Localization.Functor

/-!
# Extension of scalars along a map of non-commutative rings

For a map `φ : U → D` of rings the functor `D ⊗_U -` from `U`-modules to `D`-modules is left
adjoint to restriction along `φ`.

## Main results

* `ComplementaryLemmas.Localization.tensorInductionAdjunction`
-/

universe u

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ComplementaryLemmas.Localization

variable {U D : Type u} [Ring U] [Ring D] (φ : U →+* D)

/-- The map `m ↦ 1 ⊗ m` from a `U`-module to `D ⊗_U M`. -/
def toTensorInduction (M : ModuleCat.{u} U) :
    M ⟶ (ModuleCat.restrictScalars φ).obj ((ModuleCat.tensorInduction φ).obj M) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj ((ModuleCat.tensorInduction φ).obj M))
    { toFun m := Submodule.Quotient.mk (1 ⊗ₜ[ℤ] m)
      map_add' m m' := by rw [TensorProduct.tmul_add]; rfl
      map_smul' u m := by
        refine ((Submodule.Quotient.eq _).mpr
          (Submodule.subset_span (⟨(u, m), rfl⟩ : _ ∈ Set.range _))).symm.trans ?_
        refine Eq.trans ?_ (Submodule.Quotient.mk_smul _ (φ u) ((1 : D) ⊗ₜ[ℤ] m))
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] }

/-- A map from a `U`-module to the restriction of a `D`-module extends to `D ⊗_U M`. -/
def tensorInductionDesc {M : ModuleCat.{u} U} {N : ModuleCat.{u} D}
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N) : (ModuleCat.tensorInduction φ).obj M ⟶ N :=
  ModuleCat.ofHom (Submodule.liftQ _ (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton D (M →ₗ[ℤ] N) f.hom.toAddMonoidHom.toIntLinearMap)) (by
      rw [Submodule.span_le]
      rintro _ ⟨⟨u, m⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
        TensorProduct.AlgebraTensorModule.lift_tmul, TensorProduct.AlgebraTensorModule.lift_tmul]
      exact ((f.hom.map_smul u m).symm.trans (one_smul D (f.hom (u • m))).symm)))

/-- Extension of scalars `D ⊗_U -` is left adjoint to restriction of scalars. -/
def tensorInductionAdjunction : ModuleCat.tensorInduction φ ⊣ ModuleCat.restrictScalars φ :=
  .mkOfHomEquiv
    { homEquiv M N :=
        { toFun g := toTensorInduction φ M ≫ (ModuleCat.restrictScalars φ).map g
          invFun := tensorInductionDesc φ
          left_inv g := ModuleCat.hom_ext (Submodule.linearMap_qext _
            (TensorProduct.AlgebraTensorModule.ext fun d m ↦
              (g.hom.map_smul d (Submodule.Quotient.mk (1 ⊗ₜ[ℤ] m))).symm.trans
                (congrArg g.hom ((Submodule.Quotient.mk_smul _ d ((1 : D) ⊗ₜ[ℤ] m)).symm.trans
                  (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl)))))
          right_inv f := by
            ext m
            exact one_smul D (f.hom m) }
      homEquiv_naturality_left_symm f g := ModuleCat.hom_ext (Submodule.linearMap_qext _
        (TensorProduct.AlgebraTensorModule.ext fun d m ↦ rfl))
      homEquiv_naturality_right f g := rfl }

end ComplementaryLemmas.Localization
