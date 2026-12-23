/-
Tensor products of chain complexes as total modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Canon.Algebra.Homology.TensorProduct

/-!
# The total module of a tensor product of complexes

The sum of all degrees of a tensor product of complexes of modules is the tensor product of the
sums of all degrees.

* `ChainFactorization.ClosedSector.totalTensorEquiv`: this equivalence.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory DirectSum HomologicalComplex
open scoped TensorProduct

variable {K : Type u} [CommRing K] {X Y : ChainComplex (ModuleCat.{u} K) ℤ}

/-- The summand `X p ⊗ Y q` inside the degree `n` of the tensor product. -/
def tensorSummand (p q n : ℤ) (h : p + q = n) :
    X.X p ⊗[K] Y.X q →ₗ[K] (HomologicalComplex.tensorObj X Y).X n :=
  (ιTensorObj X Y p q n h).hom

/-- Linear maps out of a degree of the tensor product agree when they agree on pairs. -/
theorem tensorObj_hom_ext {n : ℤ} {Z : Type u} [AddCommGroup Z] [Module K Z]
    {f g : (HomologicalComplex.tensorObj X Y).X n →ₗ[K] Z}
    (h : ∀ p q (hpq : p + q = n) (x : X.X p) (y : Y.X q),
      f (tensorSummand p q n hpq (x ⊗ₜ y)) = g (tensorSummand p q n hpq (x ⊗ₜ y))) : f = g :=
  congrArg ModuleCat.Hom.hom (mapBifunctor.hom_ext (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)
    fun p q hpq => ModuleCat.MonoidalCategory.tensor_ext fun x y => h p q hpq x y)

variable (X Y) in
/-- One degree of the tensor product, inside the tensor product of the total modules. -/
def totalTensorPart (n : ℤ) : (HomologicalComplex.tensorObj X Y).X n →ₗ[K]
    (⨁ p, (X.X p : Type u)) ⊗[K] (⨁ q, (Y.X q : Type u)) :=
  (mapBifunctorDesc
    (A := ModuleCat.of K ((⨁ p, (X.X p : Type u)) ⊗[K] (⨁ q, (Y.X q : Type u)))) (j := n)
    fun p q _ => ModuleCat.ofHom (TensorProduct.map (lof K ℤ (fun p => (X.X p : Type u)) p)
      (lof K ℤ (fun q => (Y.X q : Type u)) q))).hom

theorem totalTensorPart_summand (p q n : ℤ) (h : p + q = n) (x : X.X p) (y : Y.X q) :
    totalTensorPart X Y n (tensorSummand p q n h (x ⊗ₜ y)) =
      lof K ℤ (fun p => (X.X p : Type u)) p x ⊗ₜ lof K ℤ (fun q => (Y.X q : Type u)) q y := by
  rw [totalTensorPart, tensorSummand, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ι_mapBifunctorDesc]
  rfl

variable (X Y) in
/-- The inverse map on the summands. -/
def totalTensorInv : (⨁ p, (X.X p : Type u)) ⊗[K] (⨁ q, (Y.X q : Type u)) →ₗ[K]
    ⨁ n, ((HomologicalComplex.tensorObj X Y).X n : Type u) :=
  toModule K (ℤ × ℤ) _ (fun pq =>
      lof K ℤ (fun n => ((HomologicalComplex.tensorObj X Y).X n : Type u)) (pq.1 + pq.2) ∘ₗ
        tensorSummand pq.1 pq.2 _ rfl) ∘ₗ
    (TensorProduct.directSum K K (fun p => (X.X p : Type u)) fun q => (Y.X q : Type u)).toLinearMap

theorem totalTensorInv_tmul (p q : ℤ) (x : X.X p) (y : Y.X q) :
    totalTensorInv X Y
        (lof K ℤ (fun p => (X.X p : Type u)) p x ⊗ₜ lof K ℤ (fun q => (Y.X q : Type u)) q y) =
      lof K ℤ (fun n => ((HomologicalComplex.tensorObj X Y).X n : Type u)) (p + q)
        (tensorSummand p q _ rfl (x ⊗ₜ y)) := by
  simp only [totalTensorInv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.directSum_lof_tmul_lof]
  exact toModule_lof _ (p, q) _

variable (X Y) in
/-- **The total module of a tensor product**. -/
def totalTensorEquiv : (⨁ n, ((HomologicalComplex.tensorObj X Y).X n : Type u)) ≃ₗ[K]
    (⨁ p, (X.X p : Type u)) ⊗[K] (⨁ q, (Y.X q : Type u)) :=
  LinearEquiv.ofLinearMap (toModule K ℤ _ (totalTensorPart X Y)) (totalTensorInv X Y)
    (TensorProduct.ext (DirectSum.linearMap_ext K fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext K fun q => LinearMap.ext fun y => by
        simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          LinearMap.id_apply, totalTensorInv_tmul, toModule_lof, totalTensorPart_summand]))
    (DirectSum.linearMap_ext K fun n => tensorObj_hom_ext fun p q h x y => by
      subst h
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toModule_lof, totalTensorPart_summand,
        totalTensorInv_tmul])

end ChainFactorization.ClosedSector
