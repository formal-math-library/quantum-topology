import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Algebra.Lie.Metrized.Casimir
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps


noncomputable section

universe u v

open TensorProduct

namespace HopfAlgebra

variable (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

def sklyaninBracket :
    (TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) →ₗ[R]
      FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G where
  toFun r :=
    let A := FunctionAlgebra R G
    let ρ : Module.Dual R (A ⊗[R] A) := TensorProduct.dualDistrib R A A
      (TensorProduct.map (TangentLieAlgebra.toDual R G) (TangentLieAlgebra.toDual R G) r)
    let Δ₂ : A ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] (A ⊗[R] A) :=
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
        TensorProduct.map Coalgebra.comul Coalgebra.comul
    TensorProduct.lcurry (RingHom.id R) A A A
      ((TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul' R A) ρ ∘ₗ Δ₂ -
        (TensorProduct.lid R A).toLinearMap ∘ₗ TensorProduct.map ρ (LinearMap.mul' R A) ∘ₗ Δ₂)
  map_add' r s := by
    simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right,
      LinearMap.add_comp, LinearMap.comp_add, map_sub]
    abel
  map_smul' c r := by
    simp only [map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      LinearMap.smul_comp, LinearMap.comp_smul, map_sub, smul_sub, RingHom.id_apply]

end HopfAlgebra

namespace PoissonGroup

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

def IsSklyanin (P : PoissonGroup R G) (B : LieBialgebra R (HopfAlgebra.TangentLieAlgebra R G))
    (r : HopfAlgebra.TangentLieAlgebra R G ⊗[R] HopfAlgebra.TangentLieAlgebra R G) : Prop :=
  B.IsCoboundary r ∧ P.bracket = HopfAlgebra.sklyaninBracket R G r

end PoissonGroup

namespace MvPolynomial

variable (K : Type u) {σ τ : Type*} [Field K]

def renameFractionRing (f : σ ↪ τ) :
    FractionRing (MvPolynomial σ K) →ₐ[K] FractionRing (MvPolynomial τ K) :=
  let g : MvPolynomial σ K →ₐ[K] FractionRing (MvPolynomial τ K) :=
    (IsScalarTower.toAlgHom K (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))).comp (rename f)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))).comp
      (rename_injective f f.injective)
  IsFractionRing.liftAlgHom hg

end MvPolynomial

namespace LieAlgebra

variable (K : Type u) {a : Type v} [Field K] [LieRing a] [LieAlgebra K a]

def spectralClassicalYangBaxter (r : FractionRing (MvPolynomial (Fin 2) K) ⊗[K] (a ⊗[K] a)) :
    FractionRing (MvPolynomial (Fin 3) K) ⊗[K] (a ⊗[K] (a ⊗[K] a)) :=
  let F := FractionRing (MvPolynomial (Fin 3) K)
  let μ : a ⊗[K] a →ₗ[K] a := (LieModule.toModuleHom K a a : a ⊗[K] a →ₗ[K] a)
  let t := (TensorProduct.tensorTensorTensorComm K a a a a).toLinearMap
  let P₁ : (a ⊗[K] a) ⊗[K] (a ⊗[K] a) →ₗ[K] a ⊗[K] (a ⊗[K] a) := μ.rTensor (a ⊗[K] a) ∘ₗ t
  let P₂ : (a ⊗[K] a) ⊗[K] (a ⊗[K] a) →ₗ[K] a ⊗[K] (a ⊗[K] a) :=
    (μ.rTensor a).lTensor a ∘ₗ (TensorProduct.assoc K a a a).symm.toLinearMap.lTensor a ∘ₗ
      (TensorProduct.assoc K a a (a ⊗[K] a)).toLinearMap
  let P₃ : (a ⊗[K] a) ⊗[K] (a ⊗[K] a) →ₗ[K] a ⊗[K] (a ⊗[K] a) :=
    (TensorProduct.assoc K a a a).toLinearMap ∘ₗ μ.lTensor (a ⊗[K] a) ∘ₗ t
  let bracket (P : (a ⊗[K] a) ⊗[K] (a ⊗[K] a) →ₗ[K] a ⊗[K] (a ⊗[K] a))
      (x y : F ⊗[K] (a ⊗[K] a)) : F ⊗[K] (a ⊗[K] (a ⊗[K] a)) :=
    TensorProduct.map (LinearMap.mul' K F) P
      (TensorProduct.tensorTensorTensorComm K F (a ⊗[K] a) F (a ⊗[K] a) (x ⊗ₜ y))
  let r₁₂ := (MvPolynomial.renameFractionRing K ⟨![0, 1], by decide⟩).toLinearMap.rTensor _ r
  let r₁₃ := (MvPolynomial.renameFractionRing K ⟨![0, 2], by decide⟩).toLinearMap.rTensor _ r
  let r₂₃ := (MvPolynomial.renameFractionRing K ⟨![1, 2], by decide⟩).toLinearMap.rTensor _ r
  bracket P₁ r₁₂ r₁₃ + bracket P₂ r₁₂ r₂₃ + bracket P₃ r₁₃ r₂₃

/-- The rational function `r(u, v)` with values in `a ⊗ a` solves the **classical Yang–Baxter
equation with spectral parameters**,

`[r₁₂(u₁, u₂), r₁₃(u₁, u₃)] + [r₁₂(u₁, u₂), r₂₃(u₂, u₃)] + [r₁₃(u₁, u₃), r₂₃(u₂, u₃)] = 0`.

Unitarity, which is often asked for together with the equation, is the separate condition
`ComplementaryLemmas.IsSpectralUnitary`.  For a polynomial `r(u, v)`, that is an element of
`a[u] ⊗ a[u]`, the equation is `IsClassicalYangBaxter` in the Lie algebra `a[u]`. -/
def IsSpectralClassicalYangBaxter (r : FractionRing (MvPolynomial (Fin 2) K) ⊗[K] (a ⊗[K] a)) :
    Prop :=
  spectralClassicalYangBaxter K r = 0

def spectralOfPolynomial :
    (Polynomial K ⊗[K] a) ⊗[K] (Polynomial K ⊗[K] a) →ₗ[K]
      FractionRing (MvPolynomial (Fin 2) K) ⊗[K] (a ⊗[K] a) :=
  let F := FractionRing (MvPolynomial (Fin 2) K)
  let ev (i : Fin 2) : Polynomial K →ₐ[K] F :=
    Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X i))
  (Algebra.TensorProduct.productMap (ev 0) (ev 1)).toLinearMap.rTensor (a ⊗[K] a) ∘ₗ
    (TensorProduct.tensorTensorTensorComm K (Polynomial K) a (Polynomial K) a).toLinearMap

end LieAlgebra

/-- The rational function `r(u, v)` with values in `a ⊗ a` is **unitary**: `r₂₁(v, u) = -r(u, v)`,
where `r₂₁` has the two factors of `a ⊗ a` exchanged. -/
def ComplementaryLemmas.IsSpectralUnitary (K : Type u) {a : Type v} [Field K] [AddCommGroup a] [Module K a]
    (r : FractionRing (MvPolynomial (Fin 2) K) ⊗[K] (a ⊗[K] a)) : Prop :=
  TensorProduct.map (MvPolynomial.renameFractionRing K ⟨![1, 0], by decide⟩).toLinearMap
    (TensorProduct.comm K a a).toLinearMap r = -r

/-- The **triangular decomposition** `g = n₊ ⊕ 𝔥 ⊕ n₋` of a Kac–Moody algebra with its standard
form `B`: the form is symmetric and invariant, `𝔥` is abelian and normalises `n₊` and `n₋`, and
each of `n₊` and `n₋` is orthogonal to itself and to `𝔥`. -/
structure AdditionalLemmas.IsTriangularDecomposition {K : Type u} {g : Type v} [Field K] [LieRing g]
    [LieAlgebra K g] (B : LinearMap.BilinForm K g) (nPlus cartan nMinus : LieSubalgebra K g) :
    Prop where
  isSymm : B.IsSymm
  lieInvariant : B.lieInvariant g
  isCompl_nPlus : IsCompl nPlus.toSubmodule (cartan.toSubmodule ⊔ nMinus.toSubmodule)
  isCompl_nMinus : IsCompl nMinus.toSubmodule (cartan.toSubmodule ⊔ nPlus.toSubmodule)
  lie_cartan : ∀ x ∈ cartan, ∀ y ∈ cartan, ⁅x, y⁆ = 0
  lie_nPlus : ∀ x ∈ cartan, ∀ y ∈ nPlus, ⁅x, y⁆ ∈ nPlus
  lie_nMinus : ∀ x ∈ cartan, ∀ y ∈ nMinus, ⁅x, y⁆ ∈ nMinus
  form_nPlus : ∀ x ∈ nPlus, ∀ y ∈ cartan.toSubmodule ⊔ nPlus.toSubmodule, B x y = 0
  form_nMinus : ∀ x ∈ nMinus, ∀ y ∈ cartan.toSubmodule ⊔ nMinus.toSubmodule, B x y = 0

namespace LieAlgebra

variable {K : Type u} {g : Type v} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g]

/-- The **quasitriangular r-element** of a finite-dimensional Kac–Moody algebra `g` with a
nondegenerate invariant form `B` and a triangular decomposition `g = n₊ ⊕ 𝔥 ⊕ n₋`: the component in
`n₊ ⊗ n₋` of the Casimir tensor `t` of `B` and half its component in `𝔥 ⊗ 𝔥`. It solves the
classical Yang–Baxter equation and adds up with its flip to `t`. For `sl₂` with the trace form it
is `e ⊗ f + ¼ h ⊗ h`.

Only finite-dimensional algebras are covered. For the other Kac–Moody algebras, such as the affine
ones, the sum over the roots is infinite and lies in a completion of `g ⊗ g`. -/
def kacMoodyRMatrix (B : LinearMap.BilinForm K g) (hB : B.Nondegenerate)
    (nPlus cartan nMinus : LieSubalgebra K g)
    (h : AdditionalLemmas.IsTriangularDecomposition B nPlus cartan nMinus) : g ⊗[K] g :=
  let πp : g →ₗ[K] g :=
    nPlus.toSubmodule.subtype ∘ₗ nPlus.toSubmodule.projectionOnto _ h.isCompl_nPlus
  let πm : g →ₗ[K] g :=
    nMinus.toSubmodule.subtype ∘ₗ nMinus.toSubmodule.projectionOnto _ h.isCompl_nMinus
  let π₀ : g →ₗ[K] g := LinearMap.id - πp - πm
  TensorProduct.map πp πm (B.casimirTensor hB) +
    (2 : K)⁻¹ • TensorProduct.map π₀ π₀ (B.casimirTensor hB)

end LieAlgebra
