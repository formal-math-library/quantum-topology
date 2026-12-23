/-
How the general linear group of a module acts on maps of algebras: base change, by entries.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The general linear group of a module on maps of algebras

`Module.generalLinearGroupFunctor k V` takes an algebra `R` to the automorphisms of `R ⊗ V` and a
map `R → S` of algebras to a map that is written through the values on the `1 ⊗ v`.  This file
proves that this map is the base change `S ⊗[R] g` of an automorphism `g`, and that for a free
module of finite rank it applies `R → S` to the entries of the matrix of `g`.

## Main results

* `Checks.GeneralLinear.map_cancelBaseChange`: the map on automorphisms is base change.
* `Checks.GeneralLinear.toMatrix_map`: on matrices it is the map on entries.
-/

open CategoryTheory TensorProduct

namespace Checks.GeneralLinear

universe u

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

private theorem cancelBaseChange_tmul [Algebra R S] [IsScalarTower k R S] (s : S) (y : R ⊗[k] V) :
    AlgebraTensorModule.cancelBaseChange k R S S V (s ⊗ₜ y) =
      s • (IsScalarTower.toAlgHom k R S).toLinearMap.rTensor V y := by
  induction y with
  | zero => simp
  | tmul r v => simp [smul_tmul', Algebra.smul_def, mul_comm]
  | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add, smul_add]

/-- Under `S ⊗ (R ⊗ V) ≃ S ⊗ V` the general linear group of `V` takes an automorphism `g` of
`R ⊗ V` to its base change `S ⊗ g`. -/
theorem map_cancelBaseChange [Algebra R S] [IsScalarTower k R S]
    (g : LinearMap.GeneralLinearGroup R (R ⊗[k] V)) (x : S ⊗[R] (R ⊗[k] V)) :
    (((Module.generalLinearGroupFunctor k V).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S))).hom g :
          LinearMap.GeneralLinearGroup S (S ⊗[k] V)).1
        (AlgebraTensorModule.cancelBaseChange k R S S V x) =
      AlgebraTensorModule.cancelBaseChange k R S S V (g.1.baseChange S x) := by
  induction x with
  | zero => simp
  | tmul s y =>
    induction y with
    | zero => simp
    | tmul r v =>
      have h : (s ⊗ₜ[R] g.1 (r ⊗ₜ[k] v) : S ⊗[R] (R ⊗[k] V)) =
          (r • s) ⊗ₜ[R] g.1 (1 ⊗ₜ[k] v) := by
        rw [smul_tmul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul, h,
        cancelBaseChange_tmul]
      rfl
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a free module of finite rank the general linear group applies a map `φ` of algebras to the
entries of the matrix of an automorphism. -/
theorem toMatrix_map {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)
    (φ : CommAlgCat.of k R ⟶ CommAlgCat.of k S)
    (g : LinearMap.GeneralLinearGroup R (R ⊗[k] V)) :
    LinearMap.toMatrix (Algebra.TensorProduct.basis S b) (Algebra.TensorProduct.basis S b)
        (((Module.generalLinearGroupFunctor k V).map φ).hom g :
          LinearMap.GeneralLinearGroup S (S ⊗[k] V)).1 =
      (LinearMap.toMatrix (Algebra.TensorProduct.basis R b) (Algebra.TensorProduct.basis R b)
        g.1).map φ.hom := by
  have key : ∀ (y : R ⊗[k] V) (i : ι),
      (Algebra.TensorProduct.basis S b).repr (φ.hom.toLinearMap.rTensor V y) i =
        φ.hom ((Algebra.TensorProduct.basis R b).repr y i) := fun y i => by
    induction y with
    | zero => simp
    | tmul r v => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, ← key,
    Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply]
  refine congrArg (fun y => (Algebra.TensorProduct.basis S b).repr y i) ?_
  exact one_smul S _

end Checks.GeneralLinear
