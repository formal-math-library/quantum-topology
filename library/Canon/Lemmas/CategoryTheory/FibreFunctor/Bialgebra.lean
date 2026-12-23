import Canon.Comodule.Monoidal
import Canon.Lemmas.CategoryTheory.FibreFunctor.Coalgebra
import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The bialgebra of a monoidal functor to vector spaces

For a monoidal functor `F` to finite-dimensional vector spaces the coend `CoendCoalgebra F` is a
bialgebra: the product of the coefficients `(ξ, v)` at `X` and `(η, w)` at `Y` is the coefficient
of `ξ ⊗ η` and `v ⊗ w` at `X ⊗ Y`. It is commutative when `F` is braided.

* `CategoryTheory.FibreFunctor.dualTensorImage`: the functional `ξ ⊗ η` on `F (X ⊗ Y)`.
* `CategoryTheory.FibreFunctor.coendMk_mul`: the product of two coefficients.
* `CategoryTheory.FibreFunctor.coendCoact_tensorImage`: the coaction on the image of a tensor.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

omit [MonoidalCategory C] [F.Monoidal] in
/-- The coaction of the coend, as a sum over a basis. -/
theorem coendCoact_apply [∀ X, Module.Finite k (F.obj X)] (X : C) (v : F.obj X) :
    coendCoact F X v = ∑ i, Module.finBasis k (F.obj X) i ⊗ₜ
      coendMk F X ((Module.finBasis k (F.obj X)).coord i ⊗ₜ v) := by
  rw [coendCoact, LinearMap.sum_apply]
  rfl

/-- The functional `ξ ⊗ η` on the image of a tensor product. -/
def dualTensorImage (X Y : C) :
    Module.Dual k (F.obj X) →ₗ[k] Module.Dual k (F.obj Y) →ₗ[k] Module.Dual k (F.obj (X ⊗ Y)) :=
  LinearMap.mk₂ k (fun ξ η => LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η ∘ₗ tensorSplit F X Y)
    (fun ξ ξ' η => by rw [TensorProduct.map_add_left, LinearMap.add_comp, LinearMap.comp_add])
    (fun c ξ η => by rw [TensorProduct.map_smul_left, LinearMap.smul_comp, LinearMap.comp_smul])
    (fun ξ η η' => by rw [TensorProduct.map_add_right, LinearMap.add_comp, LinearMap.comp_add])
    (fun c ξ η => by rw [TensorProduct.map_smul_right, LinearMap.smul_comp, LinearMap.comp_smul])

@[simp]
theorem dualTensorImage_tensorImage (X Y : C) (ξ : Module.Dual k (F.obj X))
    (η : Module.Dual k (F.obj Y)) (v : F.obj X) (w' : F.obj Y) :
    dualTensorImage F X Y ξ η (tensorImage F X Y v w') = ξ v * η w' := by
  rw [dualTensorImage, LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    tensorSplit_tensorImage, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The functional `ξ ⊗ η` restricted along a map of the second factor. -/
theorem dualTensorImage_whiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y')
    (ξ : Module.Dual k (F.obj X)) (η : Module.Dual k (F.obj Y')) :
    dualTensorImage F X Y' ξ η ∘ₗ (F.map (X ◁ g)).hom =
      dualTensorImage F X Y ξ (η ∘ₗ (F.map g).hom) :=
  linearMap_ext_tensorImage F fun a b => by
    rw [LinearMap.comp_apply, map_whiskerLeft_tensorImage, dualTensorImage_tensorImage,
      dualTensorImage_tensorImage, LinearMap.comp_apply]

/-- The functional `ξ ⊗ η` restricted along a map of the first factor. -/
theorem dualTensorImage_whiskerRight {X X' : C} (g : X ⟶ X') (Y : C)
    (ξ : Module.Dual k (F.obj X')) (η : Module.Dual k (F.obj Y)) :
    dualTensorImage F X' Y ξ η ∘ₗ (F.map (g ▷ Y)).hom =
      dualTensorImage F X Y (ξ ∘ₗ (F.map g).hom) η :=
  linearMap_ext_tensorImage F fun a b => by
    rw [LinearMap.comp_apply, map_whiskerRight_tensorImage, dualTensorImage_tensorImage,
      dualTensorImage_tensorImage, LinearMap.comp_apply]

/-- The product of coefficients at two given objects. -/
def coendProd (X Y : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    Module.Dual k (F.obj Y) →ₗ[k] F.obj Y →ₗ[k] CoendCoalgebra F :=
  LinearMap.mk₂ k (fun η w' => coendMk F (X ⊗ Y)
      (dualTensorImage F X Y ξ η ⊗ₜ tensorImage F X Y v w'))
    (fun η η' w' => by simp [add_tmul])
    (fun c η w' => by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
    (fun η w₁ w₂ => by simp [tmul_add])
    (fun c η w' => by rw [map_smul, TensorProduct.tmul_smul, map_smul])

/-- Multiplication by the coefficient of `ξ` and `v`. -/
def coendMulLeft (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    CoendCoalgebra F →ₗ[k] CoendCoalgebra F :=
  coendLift F (fun Y => coendProd F X Y ξ v) fun Y Y' g η w' => by
    simp only [coendProd, LinearMap.mk₂_apply]
    rw [← dualTensorImage_whiskerLeft, coendMk_map, map_whiskerLeft_tensorImage]

theorem coendMulLeft_coendMk (X Y : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X)
    (η : Module.Dual k (F.obj Y)) (w' : F.obj Y) :
    coendMulLeft F X ξ v (coendMk F Y (η ⊗ₜ w')) =
      coendMk F (X ⊗ Y) (dualTensorImage F X Y ξ η ⊗ₜ tensorImage F X Y v w') := by
  rw [coendMulLeft, coendLift_coendMk]
  rfl

/-- The multiplication of the coend, as a bilinear map. -/
def coendMulMap : CoendCoalgebra F →ₗ[k] CoendCoalgebra F →ₗ[k] CoendCoalgebra F :=
  coendLift F (fun X => LinearMap.mk₂ k (coendMulLeft F X)
      (fun ξ ξ' v => coend_linearMap_ext fun Y η w' => by
        simp [coendMulLeft_coendMk, add_tmul])
      (fun c ξ v => coend_linearMap_ext fun Y η w' => by
        simp [coendMulLeft_coendMk, ← TensorProduct.smul_tmul'])
      (fun ξ v v' => coend_linearMap_ext fun Y η w' => by
        simp [coendMulLeft_coendMk, tmul_add])
      (fun c ξ v => coend_linearMap_ext fun Y η w' => by
        simp [coendMulLeft_coendMk]))
    fun X X' g ξ v => coend_linearMap_ext fun Y η w' => by
      simp only [LinearMap.mk₂_apply, coendMulLeft_coendMk]
      rw [← dualTensorImage_whiskerRight, coendMk_map, map_whiskerRight_tensorImage]

instance : Mul (CoendCoalgebra F) := ⟨fun a b => coendMulMap F a b⟩

/-- The product of two coefficients. -/
theorem coendMk_mul (X Y : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X)
    (η : Module.Dual k (F.obj Y)) (w' : F.obj Y) :
    coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w') =
      coendMk F (X ⊗ Y) (dualTensorImage F X Y ξ η ⊗ₜ tensorImage F X Y v w') := by
  change coendMulMap F _ _ = _
  rw [coendMulMap, coendLift_coendMk, LinearMap.mk₂_apply, coendMulLeft_coendMk]

/-- The coordinate of the unit vector, as a functional on the image of the unit object. -/
def unitDual : Module.Dual k (F.obj (𝟙_ C)) := (η F).hom

theorem unitDual_unitVector : unitDual F (unitVector F) = 1 := η_unitVector F

theorem eq_unitDual_smul (x : F.obj (𝟙_ C)) : x = unitDual F x • unitVector F :=
  eq_smul_unitVector F x

instance : One (CoendCoalgebra F) := ⟨coendMk F (𝟙_ C) (unitDual F ⊗ₜ unitVector F)⟩

/-- The unit of the coend is the coefficient of the unit object. -/
theorem coend_one_eq :
    (1 : CoendCoalgebra F) = coendMk F (𝟙_ C) (unitDual F ⊗ₜ unitVector F) := rfl

theorem dualTensorImage_unitDual_left (X : C) (ξ : Module.Dual k (F.obj X)) :
    dualTensorImage F (𝟙_ C) X (unitDual F) ξ = ξ ∘ₗ (F.map (λ_ X).hom).hom :=
  linearMap_ext_tensorImage F fun a b => by
    rw [LinearMap.comp_apply, dualTensorImage_tensorImage]
    conv_rhs => rw [eq_unitDual_smul F a, map_smul, LinearMap.smul_apply, map_smul,
      map_leftUnitor_tensorImage, map_smul, smul_eq_mul]

theorem dualTensorImage_unitDual_right (X : C) (ξ : Module.Dual k (F.obj X)) :
    dualTensorImage F X (𝟙_ C) ξ (unitDual F) = ξ ∘ₗ (F.map (ρ_ X).hom).hom :=
  linearMap_ext_tensorImage F fun a b => by
    rw [LinearMap.comp_apply, dualTensorImage_tensorImage]
    conv_rhs => rw [eq_unitDual_smul F b, map_smul, map_smul, map_rightUnitor_tensorImage,
      map_smul, smul_eq_mul, mul_comm]

theorem coend_mul_assoc (a b c : CoendCoalgebra F) : a * b * c = a * (b * c) := by
  have h : (coendMulMap F).compr₂ (coendMulMap F) =
      (LinearMap.llcomp k (CoendCoalgebra F) (CoendCoalgebra F) (CoendCoalgebra F)).compl₁₂
        (coendMulMap F) (coendMulMap F) :=
    coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' =>
      coend_linearMap_ext fun Z θ z => by
        change coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w') * coendMk F Z (θ ⊗ₜ z) =
          coendMk F X (ξ ⊗ₜ v) * (coendMk F Y (η ⊗ₜ w') * coendMk F Z (θ ⊗ₜ z))
        simp only [coendMk_mul]
        have h1 : dualTensorImage F (X ⊗ Y) Z (dualTensorImage F X Y ξ η) θ =
            dualTensorImage F X (Y ⊗ Z) ξ (dualTensorImage F Y Z η θ) ∘ₗ
              (F.map (α_ X Y Z).hom).hom :=
          linearMap_ext_tensorImage₃ F fun p q r => by
            rw [LinearMap.comp_apply, map_associator_tensorImage]
            simp only [dualTensorImage_tensorImage, mul_assoc]
        rw [h1, coendMk_map, map_associator_tensorImage]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h a) b) c

theorem coend_one_mul (a : CoendCoalgebra F) : 1 * a = a := by
  have h : coendMulMap F 1 = LinearMap.id := coend_linearMap_ext fun X ξ v => by
    change (1 : CoendCoalgebra F) * coendMk F X (ξ ⊗ₜ v) = _
    rw [coend_one_eq, coendMk_mul, dualTensorImage_unitDual_left, coendMk_map,
      map_leftUnitor_tensorImage]
    rfl
  exact LinearMap.congr_fun h a

theorem coend_mul_one (a : CoendCoalgebra F) : a * 1 = a := by
  have h : (coendMulMap F).flip 1 = LinearMap.id := coend_linearMap_ext fun X ξ v => by
    change coendMk F X (ξ ⊗ₜ v) * (1 : CoendCoalgebra F) = _
    rw [coend_one_eq, coendMk_mul, dualTensorImage_unitDual_right, coendMk_map,
      map_rightUnitor_tensorImage]
    rfl
  exact LinearMap.congr_fun h a

instance : Ring (CoendCoalgebra F) where
  __ := (inferInstance : AddCommGroup (CoendCoalgebra F))
  mul a b := a * b
  one := 1
  mul_assoc := coend_mul_assoc F
  one_mul := coend_one_mul F
  mul_one := coend_mul_one F
  left_distrib a b c := map_add (coendMulMap F a) b c
  right_distrib a b c := LinearMap.congr_fun (map_add (coendMulMap F) a b) c
  zero_mul a := LinearMap.congr_fun (map_zero (coendMulMap F)) a
  mul_zero a := map_zero (coendMulMap F a)

instance : Algebra k (CoendCoalgebra F) :=
  Algebra.ofModule (fun r a b => LinearMap.congr_fun (map_smul (coendMulMap F) r a) b)
    fun r a b => map_smul (coendMulMap F a) r b

variable [∀ X, Module.Finite k (F.obj X)]

/-- The coaction on the image of a tensor product: coact on both factors and multiply. -/
theorem coendCoact_tensorImage (X Y : C) (v : F.obj X) (w' : F.obj Y) :
    coendCoact F (X ⊗ Y) (tensorImage F X Y v w') =
      (TensorProduct.lift (tensorImage F X Y)).rTensor (CoendCoalgebra F)
        (FDComod.mulTensor k (F.obj X) (F.obj Y) (CoendCoalgebra F)
          (coendCoact F X v ⊗ₜ coendCoact F Y w')) := by
  refine tensor_ext_of_dual fun θ => ?_
  rw [lid_rTensor_coendCoact, coendCoact_apply F X v, coendCoact_apply F Y w', sum_tmul, map_sum,
    map_sum, map_sum, map_sum]
  have hθ : θ = ∑ i, ∑ j, θ (tensorImage F X Y (Module.finBasis k (F.obj X) i)
      (Module.finBasis k (F.obj Y) j)) • dualTensorImage F X Y
        ((Module.finBasis k (F.obj X)).coord i) ((Module.finBasis k (F.obj Y)).coord j) := by
    refine linearMap_ext_tensorImage F fun a b => ?_
    conv_lhs => rw [← (Module.finBasis k (F.obj X)).sum_repr a,
      ← (Module.finBasis k (F.obj Y)).sum_repr b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      dualTensorImage_tensorImage, Module.Basis.coord_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  conv_lhs => rw [hθ]
  simp only [sum_tmul, tmul_sum, map_sum, ← TensorProduct.smul_tmul', map_smul,
    FDComod.mulTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
    TensorProduct.lid_tmul, coendMk_mul]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- The coefficient of a tensor product composed with `μ` is the product of the coefficients. -/
theorem coendCoeff_dualTensorImage_lift (X Y : C) (ξ : Module.Dual k (F.obj X))
    (η : Module.Dual k (F.obj Y)) :
    coendCoeff F (X ⊗ Y) (dualTensorImage F X Y ξ η) ∘ₗ TensorProduct.lift (tensorImage F X Y) =
      LinearMap.mul' k (CoendCoalgebra F) ∘ₗ
        TensorProduct.map (coendCoeff F X ξ) (coendCoeff F Y η) :=
  TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.lift.tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, coendCoeff_apply, coendCoeff_apply,
      coendCoeff_apply, coendMk_mul]

/-- The comultiplication of the coend is multiplicative. -/
theorem coendComul_mul (a b : CoendCoalgebra F) :
    coendComul F (a * b) = coendComul F a * coendComul F b := by
  have h : (coendMulMap F).compr₂ (coendComul F) =
      (LinearMap.mul k (CoendCoalgebra F ⊗[k] CoendCoalgebra F)).compl₁₂ (coendComul F)
        (coendComul F) :=
    coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
      change coendComul F (coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w')) =
        coendComul F (coendMk F X (ξ ⊗ₜ v)) * coendComul F (coendMk F Y (η ⊗ₜ w'))
      rw [coendMk_mul, coendComul_coendMk, coendComul_coendMk, coendComul_coendMk,
        coendCoact_tensorImage, ← LinearMap.rTensor_comp_apply, coendCoeff_dualTensorImage_lift]
      generalize coendCoact F X v = s
      generalize coendCoact F Y w' = t
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p c =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul q d => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy, add_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- The coaction fixes the unit vector. -/
theorem coendCoact_unitVector :
    coendCoact F (𝟙_ C) (unitVector F) = unitVector F ⊗ₜ 1 := by
  refine tensor_ext_of_dual fun θ => ?_
  rw [lid_rTensor_coendCoact, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, coend_one_eq]
  have hθ : θ = θ (unitVector F) • unitDual F := LinearMap.ext fun x => by
    conv_lhs => rw [eq_unitDual_smul F x, map_smul]
    rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  conv_lhs => rw [hθ, ← TensorProduct.smul_tmul', map_smul]

/-- The coend of a monoidal functor to finite-dimensional vector spaces is a bialgebra. -/
instance : Bialgebra k (CoendCoalgebra F) :=
  Bialgebra.mk' k (CoendCoalgebra F)
    (show coendCounit F 1 = 1 by rw [coend_one_eq, coendCounit_coendMk, unitDual_unitVector])
    (fun {a b} => by
      have h : (coendMulMap F).compr₂ (coendCounit F) =
          (LinearMap.mul k k).compl₁₂ (coendCounit F) (coendCounit F) :=
        coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
          change coendCounit F (coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w')) =
            coendCounit F (coendMk F X (ξ ⊗ₜ v)) * coendCounit F (coendMk F Y (η ⊗ₜ w'))
          rw [coendMk_mul, coendCounit_coendMk, coendCounit_coendMk, coendCounit_coendMk,
            dualTensorImage_tensorImage]
      exact LinearMap.congr_fun (LinearMap.congr_fun h a) b)
    (show coendComul F 1 = 1 by
      rw [coend_one_eq, coendComul_coendMk, coendCoact_unitVector, LinearMap.rTensor_tmul,
        coendCoeff_apply, ← coend_one_eq, Algebra.TensorProduct.one_def])
    (fun {a b} => coendComul_mul F a b)

end

end CategoryTheory.FibreFunctor

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided]

/-- The coend of a braided functor is commutative. -/
instance : CommRing (CoendCoalgebra F) where
  __ := (inferInstance : Ring (CoendCoalgebra F))
  mul_comm a b := by
    have h : coendMulMap F = (coendMulMap F).flip :=
      coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
        change coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w') =
          coendMk F Y (η ⊗ₜ w') * coendMk F X (ξ ⊗ₜ v)
        rw [coendMk_mul, coendMk_mul]
        have h1 : dualTensorImage F X Y ξ η =
            dualTensorImage F Y X η ξ ∘ₗ (F.map (β_ X Y).hom).hom :=
          linearMap_ext_tensorImage F fun p q => by
            rw [LinearMap.comp_apply, map_braiding_tensorImage, dualTensorImage_tensorImage,
              dualTensorImage_tensorImage, mul_comm]
        rw [h1, coendMk_map, map_braiding_tensorImage]
    exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

end

end CategoryTheory.FibreFunctor
