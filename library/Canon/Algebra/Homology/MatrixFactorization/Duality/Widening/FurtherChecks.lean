import Canon.Algebra.Homology.MatrixFactorization.Duality
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Module.Torsion.Basic

universe v u

namespace MatrixFactorization

open CategoryTheory IsLocalRing TensorProduct

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The quotient `X/mX` of a module `X` over a commutative local ring `R` by the maximal ideal
`m` is a vector space over the residue field `k = R/m`: the residue of `r` acts as `r` does.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
noncomputable scoped instance residueFieldModuleQuotient (X : Type v) [AddCommGroup X]
    [Module R X] : Module (ResidueField R) (X ⧸ (maximalIdeal R • (⊤ : Submodule R X))) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) _)

/-- The actions of `R` and of its residue field `k` on the quotient `X/mX` are compatible: `r`
acts as its residue does.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
scoped instance residueFieldQuotient_isScalarTower (X : Type v) [AddCommGroup X] [Module R X] :
    IsScalarTower R (ResidueField R) (X ⧸ (maximalIdeal R • (⊤ : Submodule R X))) :=
  inferInstanceAs (IsScalarTower R (R ⧸ maximalIdeal R) _)

/-- The `k`-linear isomorphism `k ⊗_R X ≅ X/mX` of a module `X` over a commutative local ring `R`
with maximal ideal `m` and residue field `k`: `TensorProduct.quotTensorEquivQuotSMul` at `m`,
which is `R`-linear, seen as `k`-linear (the map `R → k` is onto).
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
noncomputable def tensorEquivQuotientResidue (X : Type v) [AddCommGroup X] [Module R X] :
    ResidueField R ⊗[R] X ≃ₗ[ResidueField R] X ⧸ (maximalIdeal R • (⊤ : Submodule R X)) :=
  { TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R) with
    map_smul' := fun a x => by
      obtain ⟨r, rfl⟩ := residue_surjective a
      change TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R) (residue R r • x) =
        residue R r • TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R) x
      rw [← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul]
      exact (TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R)).map_smul r x }

/-- The `k`-linear isomorphism `k ⊗_R X ≅ X/mX` is the canonical one: it sends `r̄ ⊗ x`, for
`r ∈ R` with residue `r̄` and `x ∈ X`, to the class of `r • x` in `X/mX`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotientResidue_residue_tmul (X : Type v) [AddCommGroup X] [Module R X]
    (r : R) (x : X) :
    tensorEquivQuotientResidue X (residue R r ⊗ₜ[R] x) =
      Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R X)) (r • x) :=
  TensorProduct.quotTensorEquivQuotSMul_mk_tmul (maximalIdeal R) r x

/-- The `k`-linear map `X/mX → Y/mY` induced on the quotients by an `R`-linear map `d : X → Y`,
for a commutative local ring `R` with maximal ideal `m` and residue field `k`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
noncomputable def quotientMapResidue {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : X →ₗ[R] Y) :
    X ⧸ (maximalIdeal R • (⊤ : Submodule R X)) →ₗ[ResidueField R]
      Y ⧸ (maximalIdeal R • (⊤ : Submodule R Y)) :=
  ((maximalIdeal R • (⊤ : Submodule R X)).mapQ (maximalIdeal R • (⊤ : Submodule R Y)) d
    (Submodule.smul_top_le_comap_smul_top _ d)).extendScalarsOfSurjective residue_surjective

/-- The map `X/mX → Y/mY` induced by `d` sends the class of `x` to the class of `d x`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem quotientMapResidue_mk {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : X →ₗ[R] Y) (x : X) :
    quotientMapResidue d (Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R X)) x) =
      Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R Y)) (d x) :=
  rfl

/-- The `k`-linear isomorphisms `k ⊗_R X ≅ X/mX` are natural in `X`: for every `R`-linear map
`d : X → Y` they carry the base change `k ⊗ d` to the `k`-linear map `X/mX → Y/mY` induced by
`d`, as an equality of `k`-linear maps `k ⊗_R X → Y/mY`; `R` is any commutative local ring.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotientResidue_comp_baseChange {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : X →ₗ[R] Y) :
    (tensorEquivQuotientResidue Y).toLinearMap ∘ₗ d.baseChange (ResidueField R) =
      quotientMapResidue d ∘ₗ (tensorEquivQuotientResidue X).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
    obtain ⟨r, rfl⟩ := residue_surjective a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, tensorEquivQuotientResidue_residue_tmul,
      tensorEquivQuotientResidue_residue_tmul, quotientMapResidue_mk, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- For an `(R, w)`-factorization `M` over a commutative local ring `R`, `w ∈ m`, the `k`-linear
isomorphisms `k ⊗_R Mⁱ ≅ Mⁱ/mMⁱ` carry the differential `d₀` of the reduction `k ⊗_R M` to the
`k`-linear map `M⁰/mM⁰ → M¹/mM¹` induced by `d₀`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotientResidue_reduction_d₀ {w : R} (hw : w ∈ maximalIdeal R)
    (M : MatrixFactorization.{v} R w) :
    (tensorEquivQuotientResidue M.obj.X₁).toLinearMap ∘ₗ ((reduction hw).obj M).d₀ =
      quotientMapResidue M.obj.d₀ ∘ₗ (tensorEquivQuotientResidue M.obj.X₀).toLinearMap :=
  tensorEquivQuotientResidue_comp_baseChange M.obj.d₀

/-- For an `(R, w)`-factorization `M` over a commutative local ring `R`, `w ∈ m`, the `k`-linear
isomorphisms `k ⊗_R Mⁱ ≅ Mⁱ/mMⁱ` carry the differential `d₁` of the reduction `k ⊗_R M` to the
`k`-linear map `M¹/mM¹ → M⁰/mM⁰` induced by `d₁`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotientResidue_reduction_d₁ {w : R} (hw : w ∈ maximalIdeal R)
    (M : MatrixFactorization.{v} R w) :
    (tensorEquivQuotientResidue M.obj.X₀).toLinearMap ∘ₗ ((reduction hw).obj M).d₁ =
      quotientMapResidue M.obj.d₁ ∘ₗ (tensorEquivQuotientResidue M.obj.X₁).toLinearMap :=
  tensorEquivQuotientResidue_comp_baseChange M.obj.d₁

/-- The `k`-linear isomorphisms `k ⊗_R Mⁱ ≅ Mⁱ/mMⁱ` are natural in the factorization: for a
homomorphism `f : M → N` of `(R, w)`-factorizations over a commutative local ring `R`, `w ∈ m`,
they carry the reduction `k ⊗ f` to the `k`-linear maps `Mⁱ/mMⁱ → Nⁱ/mNⁱ` induced by `f⁰`, `f¹`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotientResidue_reduction_map {w : R} (hw : w ∈ maximalIdeal R)
    {M N : MatrixFactorization.{v} R w} (f : M ⟶ N) :
    (tensorEquivQuotientResidue N.obj.X₀).toLinearMap ∘ₗ ((reduction hw).map f).f₀ =
        quotientMapResidue f.hom.f₀ ∘ₗ (tensorEquivQuotientResidue M.obj.X₀).toLinearMap ∧
      (tensorEquivQuotientResidue N.obj.X₁).toLinearMap ∘ₗ ((reduction hw).map f).f₁ =
        quotientMapResidue f.hom.f₁ ∘ₗ (tensorEquivQuotientResidue M.obj.X₁).toLinearMap :=
  ⟨tensorEquivQuotientResidue_comp_baseChange f.hom.f₀,
    tensorEquivQuotientResidue_comp_baseChange f.hom.f₁⟩

end MatrixFactorization
