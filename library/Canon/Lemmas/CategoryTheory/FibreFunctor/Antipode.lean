import Canon.Lemmas.CategoryTheory.FibreFunctor.Bialgebra
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra of a fibre functor on a rigid category

If the source of a braided functor `F` to finite-dimensional vector spaces has right duals, then
the matrix of coefficients of every `F X` is invertible over the commutative algebra
`CoendCoalgebra F`: the evaluation of `Xᘁ ⊗ X` gives a left inverse. The inverse matrices form
the antipode.

* `CategoryTheory.FibreFunctor.dualPairing_surjective`: `F` of a right dual is a dual.
* `CategoryTheory.FibreFunctor.coeffMatrix`: the matrix of coefficients of `F X`.
* `CategoryTheory.FibreFunctor.isUnit_coeffMatrix`.
* the `HopfAlgebra` instance on `CoendCoalgebra F`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

noncomputable section

section Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The pairing of `F X` and `F Y` of an exact pairing. -/
def dualPairing (X Y : C) [ExactPairing X Y] : F.obj Y →ₗ[k] Module.Dual k (F.obj X) :=
  (tensorImage F Y X).compr₂ (unitDual F ∘ₗ (F.map (ExactPairing.evaluation X Y)).hom)

theorem dualPairing_apply (X Y : C) [ExactPairing X Y] (y : F.obj Y) (v : F.obj X) :
    dualPairing F X Y y v =
      unitDual F ((F.map (ExactPairing.evaluation X Y)).hom (tensorImage F Y X y v)) := rfl

/-- Every functional on `F X` is the pairing with a vector of the image of the dual. -/
theorem dualPairing_surjective (X Y : C) [ExactPairing X Y] :
    Function.Surjective (dualPairing F X Y) := fun ξ => by
  let κ : F.obj (X ⊗ Y) := (F.map (ExactPairing.coevaluation X Y)).hom (unitVector F)
  refine ⟨TensorProduct.lid k _ (ξ.rTensor _ (tensorSplit F X Y κ)), LinearMap.ext fun v => ?_⟩
  let G : F.obj (X ⊗ Y) →ₗ[k] k := ξ ∘ₗ (F.map (ρ_ X).hom).hom ∘ₗ
    (F.map (X ◁ ExactPairing.evaluation X Y)).hom ∘ₗ (F.map (α_ X Y X).hom).hom ∘ₗ
      (tensorImage F (X ⊗ Y) X).flip v
  let H : F.obj (X ⊗ Y) →ₗ[k] k := (dualPairing F X Y).flip v ∘ₗ
    (TensorProduct.lid k _).toLinearMap ∘ₗ ξ.rTensor _ ∘ₗ tensorSplit F X Y
  have hGH : G = H := linearMap_ext_tensorImage F fun a b => by
    simp only [G, H, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe]
    rw [map_associator_tensorImage, map_whiskerLeft_tensorImage, tensorSplit_tensorImage,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
      dualPairing_apply,
      eq_unitDual_smul F ((F.map (ExactPairing.evaluation X Y)).hom (tensorImage F Y X b v)),
      map_smul, map_smul, map_rightUnitor_tensorImage, map_smul, map_smul,
      unitDual_unitVector, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have hG : G κ = ξ v := by
    simp only [G, κ, LinearMap.comp_apply, LinearMap.flip_apply]
    have hz : ExactPairing.coevaluation X Y ▷ X ≫ (α_ X Y X).hom ≫
        X ◁ ExactPairing.evaluation X Y ≫ (ρ_ X).hom = (λ_ X).hom := by
      rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]
    have h := congrArg (fun f => (F.map f).hom (tensorImage F (𝟙_ C) X (unitVector F) v)) hz
    simp only [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_whiskerRight_tensorImage,
      map_leftUnitor_tensorImage] at h
    rw [h]
  exact (LinearMap.congr_fun hGH κ).symm.trans hG

end Pairing

section Matrix

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided] [∀ X, Module.Finite k (F.obj X)]

/-- The matrix of coefficients of `F X` in the chosen basis. -/
def coeffMatrix (X : C) : Matrix (Fin (Module.finrank k (F.obj X)))
    (Fin (Module.finrank k (F.obj X))) (CoendCoalgebra F) :=
  Matrix.of fun i j => coendMk F X
    ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j)

/-- A matrix of coefficients has a left inverse, given by the coefficients of a dual. -/
theorem exists_mul_coeffMatrix_eq_one (X Y : C) [ExactPairing X Y] :
    ∃ d, d * coeffMatrix F X = 1 := by
  let e := Module.finBasis k (F.obj X)
  choose y hy using fun m => dualPairing_surjective F X Y (e.coord m)
  refine ⟨Matrix.of fun m j => coendMk F Y ((dualPairing F X Y).flip (e j) ⊗ₜ y m), ?_⟩
  refine Matrix.ext fun m l => ?_
  have hφ : unitDual F ∘ₗ (F.map (ExactPairing.evaluation X Y)).hom =
      ∑ j, dualTensorImage F Y X ((dualPairing F X Y).flip (e j)) (e.coord j) :=
    linearMap_ext_tensorImage F fun a b => by
      conv_lhs => rw [← e.sum_repr b]
      simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply,
        dualTensorImage_tensorImage, LinearMap.flip_apply, dualPairing_apply,
        Module.Basis.coord_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h := coendMk_map F (ExactPairing.evaluation X Y) (unitDual F)
    (tensorImage F Y X (y m) (e l))
  rw [hφ, sum_tmul, map_sum, eq_unitDual_smul F ((F.map (ExactPairing.evaluation X Y)).hom _),
    TensorProduct.tmul_smul, map_smul, ← coend_one_eq, ← dualPairing_apply, hy] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, coeffMatrix, coendMk_mul]
  rw [show (Module.finBasis k (F.obj X)) = e from rfl, h, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  rcases eq_or_ne l m with rfl | hlm
  · simp
  · simp [hlm, hlm.symm]

variable [RightRigidCategory C]

/-- The matrices of coefficients are invertible. -/
theorem isUnit_coeffMatrix (X : C) : IsUnit (coeffMatrix F X) := by
  obtain ⟨d, hd⟩ := exists_mul_coeffMatrix_eq_one F X Xᘁ
  exact ⟨⟨coeffMatrix F X, d, mul_eq_one_comm.1 hd, hd⟩, rfl⟩

/-- The matrix of the image of a morphism, over the coefficients. -/
def mapMatrix {X X' : C} (f : X ⟶ X') : Matrix (Fin (Module.finrank k (F.obj X')))
    (Fin (Module.finrank k (F.obj X))) (CoendCoalgebra F) :=
  Matrix.of fun i j => algebraMap k (CoendCoalgebra F)
    ((Module.finBasis k (F.obj X')).coord i ((F.map f).hom (Module.finBasis k (F.obj X) j)))

omit [RightRigidCategory C] in
/-- The matrices of coefficients commute with the images of morphisms. -/
theorem coeffMatrix_mul_mapMatrix {X X' : C} (f : X ⟶ X') :
    coeffMatrix F X' * mapMatrix F f = mapMatrix F f * coeffMatrix F X := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, coeffMatrix, mapMatrix, Matrix.of_apply]
  have h := coendMk_map F f ((Module.finBasis k (F.obj X')).coord i)
    (Module.finBasis k (F.obj X) j)
  conv_lhs at h => rw [← (Module.finBasis k (F.obj X)).sum_dual_apply_smul_coord
    ((Module.finBasis k (F.obj X')).coord i ∘ₗ (F.map f).hom), sum_tmul, map_sum]
  conv_rhs at h => rw [← (Module.finBasis k (F.obj X')).sum_repr ((F.map f).hom
    (Module.finBasis k (F.obj X) j)), tmul_sum, map_sum]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
    LinearMap.comp_apply, ← Module.Basis.coord_apply, Algebra.smul_def] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The antipode on the coefficients of one object. -/
def antipodeAt (X : C) : Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] CoendCoalgebra F :=
  ∑ i, ∑ j, (LinearMap.applyₗ (Module.finBasis k (F.obj X) i)).smulRight
    (((Module.finBasis k (F.obj X)).coord j).smulRight (((isUnit_coeffMatrix F X).unit⁻¹).val i j))

theorem antipodeAt_apply (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    antipodeAt F X ξ v = ∑ i, ∑ j, (ξ (Module.finBasis k (F.obj X) i) *
      (Module.finBasis k (F.obj X)).coord j v) • ((isUnit_coeffMatrix F X).unit⁻¹).val i j := by
  simp [antipodeAt, smul_smul]

/-- The antipode of the coend. -/
def coendAntipode : CoendCoalgebra F →ₗ[k] CoendCoalgebra F :=
  coendLift F (antipodeAt F) fun X X' f η v => by
    let b := Module.finBasis k (F.obj X)
    let b' := Module.finBasis k (F.obj X')
    let N := ((isUnit_coeffMatrix F X).unit⁻¹).val
    let N' := ((isUnit_coeffMatrix F X').unit⁻¹).val
    have hT : mapMatrix F f * N = N' * mapMatrix F f := by
      have h1 : N' * coeffMatrix F X' = 1 := (isUnit_coeffMatrix F X').val_inv_mul
      have h2 : coeffMatrix F X * N = 1 := (isUnit_coeffMatrix F X).mul_val_inv
      calc mapMatrix F f * N = N' * coeffMatrix F X' * (mapMatrix F f * N) := by
              rw [h1, Matrix.one_mul]
        _ = N' * (coeffMatrix F X' * mapMatrix F f) * N := by simp only [Matrix.mul_assoc]
        _ = N' * mapMatrix F f * (coeffMatrix F X * N) := by
              rw [coeffMatrix_mul_mapMatrix]
              simp only [Matrix.mul_assoc]
        _ = N' * mapMatrix F f := by rw [h2, Matrix.mul_one]
    let row : Fin (Module.finrank k (F.obj X')) → CoendCoalgebra F := fun i =>
      algebraMap k _ (η (b' i))
    let col : Fin (Module.finrank k (F.obj X)) → CoendCoalgebra F := fun j =>
      algebraMap k _ (b.coord j v)
    have hrow : Matrix.vecMul row (mapMatrix F f) =
        fun j => algebraMap k _ (η ((F.map f).hom (b j))) := funext fun j => by
      simp only [Matrix.vecMul, dotProduct, row, mapMatrix, Matrix.of_apply, ← map_mul, ← map_sum]
      congr 1
      conv_rhs => rw [← b'.sum_repr ((F.map f).hom (b j)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hcol : Matrix.mulVec (mapMatrix F f) col =
        fun i => algebraMap k _ (b'.coord i ((F.map f).hom v)) := funext fun i => by
      simp only [Matrix.mulVec, dotProduct, col, mapMatrix, Matrix.of_apply, ← map_mul, ← map_sum]
      congr 1
      conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have h := congrArg (fun M => dotProduct row (Matrix.mulVec M col)) hT
    simp only [← Matrix.mulVec_mulVec, hcol] at h
    rw [Matrix.dotProduct_mulVec, hrow] at h
    simp only [antipodeAt_apply, LinearMap.comp_apply, Algebra.smul_def, map_mul]
    simp only [dotProduct, Matrix.mulVec, row, col, N, N', Finset.mul_sum] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem coendAntipode_coendMk (X : C) (i j : Fin (Module.finrank k (F.obj X))) :
    coendAntipode F (coendMk F X
        ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j)) =
      ((isUnit_coeffMatrix F X).unit⁻¹).val i j := by
  classical
  rw [coendAntipode, coendLift_coendMk, antipodeAt_apply]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

omit [RightRigidCategory C] in
/-- Linear maps out of the coend agree if they agree on the entries of every coefficient
matrix. -/
theorem coend_linearMap_ext_basis {M : Type*} [AddCommGroup M] [Module k M]
    {g h : CoendCoalgebra F →ₗ[k] M}
    (H : ∀ (X : C) (i j : Fin (Module.finrank k (F.obj X))),
      g (coendMk F X ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j)) =
        h (coendMk F X ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j))) :
    g = h :=
  coend_linearMap_ext fun X ξ v => by
    rw [← (Module.finBasis k (F.obj X)).sum_dual_apply_smul_coord ξ,
      ← (Module.finBasis k (F.obj X)).sum_repr v]
    simp only [sum_tmul, tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_sum,
      map_smul, H]

omit [RightRigidCategory C] in
/-- The comultiplication of an entry of a coefficient matrix. -/
theorem coendComul_entry (X : C) (i j : Fin (Module.finrank k (F.obj X))) :
    coendComul F (coendMk F X
        ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j)) =
      ∑ l, coeffMatrix F X i l ⊗ₜ coeffMatrix F X l j := by
  rw [coendComul_coendMk, coendCoact_apply, map_sum]
  rfl

omit [RightRigidCategory C] in
/-- The counit of an entry of a coefficient matrix. -/
theorem coendCounit_entry (X : C) (i j : Fin (Module.finrank k (F.obj X))) :
    algebraMap k (CoendCoalgebra F) (coendCounit F (coendMk F X
        ((Module.finBasis k (F.obj X)).coord i ⊗ₜ Module.finBasis k (F.obj X) j))) =
      (1 : Matrix _ _ (CoendCoalgebra F)) i j := by
  rw [coendCounit_coendMk, Module.Basis.coord_apply, Module.Basis.repr_self, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- **The Hopf algebra of a fibre functor on a rigid category.** -/
instance : HopfAlgebra k (CoendCoalgebra F) where
  antipode := coendAntipode F
  mul_antipode_rTensor_comul := coend_linearMap_ext_basis F fun X i j => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    erw [coendComul_entry]
    rw [map_sum, map_sum]
    refine Eq.trans ?_ (coendCounit_entry F X i j).symm
    rw [← (isUnit_coeffMatrix F X).val_inv_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    exact congrArg (· * _) (coendAntipode_coendMk F X i l)
  mul_antipode_lTensor_comul := coend_linearMap_ext_basis F fun X i j => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    erw [coendComul_entry]
    rw [map_sum, map_sum]
    refine Eq.trans ?_ (coendCounit_entry F X i j).symm
    rw [← (isUnit_coeffMatrix F X).mul_val_inv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    exact congrArg (_ * ·) (coendAntipode_coendMk F X l j)

end Matrix

end

end CategoryTheory.FibreFunctor
