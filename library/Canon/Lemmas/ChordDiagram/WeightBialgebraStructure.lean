/-
The space of framed weight systems is a bialgebra.
-/
import Canon.Lemmas.ChordDiagram.WeightBialgebraLaws
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The bialgebra structure of the space of framed weight systems

The structure maps `ChordDiagram.weightProduct`, `ChordDiagram.weightUnit`,
`ChordDiagram.weightCoproduct` and `ChordDiagram.weightCounit` make the space
`ChordDiagram.gradedWeightSystems K` of framed weight systems a commutative and cocommutative
bialgebra in the sense of Mathlib.

* `ChordDiagram.coe_weightProduct_tmul`: the product is the convolution product of the linear
  functionals on the coalgebra of chord diagrams.
* `ChordDiagram.weightProduct_assoc`: the product is associative.
* `ChordDiagram.weightCoproduct_coassoc`: the coproduct is coassociative.
* `ChordDiagram.weightCoproduct_mul`: the coproduct is multiplicative.
* `ChordDiagram.gradedWeightSystems.instBialgebra`: the bialgebra of framed weight systems.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (K : Type*) [Field K]

/-! ### The coalgebra -/

/-- The functional on `A ⊗ (A ⊗ A)` that a tensor of three framed weight systems gives. -/
def weightTensor₃ :
    ↥(gradedWeightSystems K) ⊗[K] (↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K))
      →ₗ[K] Module.Dual K (Space K 1 ⊗[K] (Space K 1 ⊗[K] Space K 1)) :=
  TensorProduct.dualDistrib K (Space K 1) (Space K 1 ⊗[K] Space K 1) ∘ₗ
    TensorProduct.map (gradedWeightSystems K).subtype (weightTensor K)

/-- A tensor of three framed weight systems is determined by the functional that it gives. -/
theorem weightTensor₃_injective : Function.Injective (weightTensor₃ K) :=
  TensorProduct.dualDistrib_map_injective Subtype.val_injective (weightTensor_injective K)

variable {K} in
/-- The functional given by a tensor `w ⊗ t` of framed weight systems takes `x ⊗ z` to the product
of `w x` and the value at `z` of the functional given by `t`. -/
theorem weightTensor₃_tmul (w : gradedWeightSystems K)
    (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)) (x : Space K 1)
    (z : Space K 1 ⊗[K] Space K 1) :
    weightTensor₃ K (w ⊗ₜ[K] t) (x ⊗ₜ[K] z) = w.1 x * weightTensor K t z :=
  rfl

variable {K} in
/-- Applying the coproduct to the second factor of a tensor of framed weight systems multiplies
the last two arguments. -/
theorem weightTensor₃_lTensor_weightCoproduct
    (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)) (x y z : Space K 1) :
    weightTensor₃ K (LinearMap.lTensor _ (weightCoproduct K) t) (x ⊗ₜ[K] (y ⊗ₜ[K] z))
      = weightTensor K t (x ⊗ₜ[K] (y * z)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, weightTensor₃_tmul, weightTensor_weightCoproduct,
      weightTensor_tmul]

variable {K} in
/-- A tensor of a tensor of two framed weight systems and a third one, rebracketed, acts on
`x ⊗ (y ⊗ z)` as the first tensor on `x ⊗ y` times the third one on `z`. -/
theorem weightTensor₃_assoc_tmul (s : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K))
    (b : gradedWeightSystems K) (x y z : Space K 1) :
    weightTensor₃ K (TensorProduct.assoc K _ _ _ (s ⊗ₜ[K] b)) (x ⊗ₜ[K] (y ⊗ₜ[K] z))
      = weightTensor K s (x ⊗ₜ[K] y) * b.1 z := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, zero_mul]
  | add s s' hs hs' =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hs, hs', add_mul]
  | tmul c d =>
    rw [TensorProduct.assoc_tmul, weightTensor₃_tmul, weightTensor_tmul, weightTensor_tmul,
      mul_assoc]

variable {K} in
/-- Applying the coproduct to the first factor of a tensor of framed weight systems multiplies
the first two arguments. -/
theorem weightTensor₃_assoc_rTensor_weightCoproduct
    (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)) (x y z : Space K 1) :
    weightTensor₃ K (TensorProduct.assoc K _ _ _ (LinearMap.rTensor _ (weightCoproduct K) t))
        (x ⊗ₜ[K] (y ⊗ₜ[K] z))
      = weightTensor K t ((x * y) ⊗ₜ[K] z) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, weightTensor₃_assoc_tmul, weightTensor_weightCoproduct,
      weightTensor_tmul]

variable {K} in
/-- The coproduct of framed weight systems is coassociative. -/
theorem weightCoproduct_coassoc (w : gradedWeightSystems K) :
    TensorProduct.assoc K _ _ _
        (LinearMap.rTensor _ (weightCoproduct K) (weightCoproduct K w))
      = LinearMap.lTensor _ (weightCoproduct K) (weightCoproduct K w) :=
  weightTensor₃_injective K (TensorProduct.ext_threefold' fun x y z => by
    rw [weightTensor₃_assoc_rTensor_weightCoproduct, weightTensor₃_lTensor_weightCoproduct,
      weightTensor_weightCoproduct, weightTensor_weightCoproduct, mul_assoc])

/-- The coalgebra of framed weight systems. -/
instance gradedWeightSystems.instCoalgebra : Coalgebra K ↥(gradedWeightSystems K) where
  comul := weightCoproduct K
  counit := weightCounit K
  coassoc := LinearMap.ext fun w => weightCoproduct_coassoc w
  rTensor_counit_comp_comul := LinearMap.ext fun w => by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply,
      ← (TensorProduct.lid K _).symm_apply_eq.mpr
        (lid_rTensor_weightCounit_weightCoproduct w).symm]
    rfl
  lTensor_counit_comp_comul := LinearMap.ext fun w => by
    have h := (TensorProduct.lid K _).symm_apply_eq.mpr
      (lid_rTensor_weightCounit_weightCoproduct w).symm
    rw [LinearMap.comp_apply, lTensor_eq_comm_rTensor_comm, comm_weightCoproduct, ← h]
    rfl

/-! ### The algebra -/

variable {K} in
/-- The product of two framed weight systems is their convolution product: the product of the
convolution algebra of the linear maps from the coalgebra of chord diagrams to the ground
field. -/
theorem coe_weightProduct_tmul (w₁ w₂ : gradedWeightSystems K) :
    (weightProduct K (w₁ ⊗ₜ[K] w₂)).1
      = (WithConv.toConv w₁.1 * WithConv.toConv w₂.1).ofConv := by
  refine LinearMap.ext fun x => ?_
  rw [weightProduct_apply]
  change weightTensor K (w₁ ⊗ₜ[K] w₂) (comul K 1 x)
    = LinearMap.mul' K K (TensorProduct.map w₁.1 w₂.1 (comul K 1 x))
  generalize comul K 1 x = z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b => rfl

variable {K} in
/-- The product of framed weight systems is associative. -/
theorem weightProduct_assoc (w₁ w₂ w₃ : gradedWeightSystems K) :
    weightProduct K (weightProduct K (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] w₃)
      = weightProduct K (w₁ ⊗ₜ[K] weightProduct K (w₂ ⊗ₜ[K] w₃)) :=
  Subtype.ext (by
    rw [coe_weightProduct_tmul, coe_weightProduct_tmul, coe_weightProduct_tmul,
      coe_weightProduct_tmul]
    exact congrArg WithConv.ofConv (mul_assoc _ _ _))

/-- The product of framed weight systems as a multiplication. -/
instance gradedWeightSystems.instMul : Mul ↥(gradedWeightSystems K) :=
  ⟨fun w₁ w₂ => weightProduct K (w₁ ⊗ₜ[K] w₂)⟩

/-- The unit `I_0` of the framed weight systems as a unit element. -/
instance gradedWeightSystems.instOne : One ↥(gradedWeightSystems K) :=
  ⟨weightUnit K⟩

variable {K} in
/-- The product of two framed weight systems is the value of `weightProduct` at their tensor. -/
theorem gradedWeightSystems.mul_def (w₁ w₂ : gradedWeightSystems K) :
    w₁ * w₂ = weightProduct K (w₁ ⊗ₜ[K] w₂) :=
  rfl

/-- The unit element of the framed weight systems is `weightUnit`. -/
theorem gradedWeightSystems.one_def : (1 : gradedWeightSystems K) = weightUnit K :=
  rfl

/-- The commutative ring of framed weight systems. -/
instance gradedWeightSystems.instCommRing : CommRing ↥(gradedWeightSystems K) :=
  { (inferInstance : AddCommGroup ↥(gradedWeightSystems K)),
    gradedWeightSystems.instMul K, gradedWeightSystems.instOne K with
    mul_assoc := weightProduct_assoc
    one_mul := weightProduct_unit_tmul
    mul_one := weightProduct_tmul_unit
    left_distrib := fun a b c => by
      rw [gradedWeightSystems.mul_def, TensorProduct.tmul_add, map_add]
      rfl
    right_distrib := fun a b c => by
      rw [gradedWeightSystems.mul_def, TensorProduct.add_tmul, map_add]
      rfl
    zero_mul := fun a => by
      rw [gradedWeightSystems.mul_def, TensorProduct.zero_tmul, map_zero]
    mul_zero := fun a => by
      rw [gradedWeightSystems.mul_def, TensorProduct.tmul_zero, map_zero]
    mul_comm := fun a b => weightProduct_comm b a }

/-- The algebra of framed weight systems. -/
instance gradedWeightSystems.instAlgebra : Algebra K ↥(gradedWeightSystems K) :=
  Algebra.ofModule
    (fun c a b => by
      rw [gradedWeightSystems.mul_def, ← TensorProduct.smul_tmul', map_smul]
      rfl)
    (fun c a b => by
      rw [gradedWeightSystems.mul_def, TensorProduct.tmul_smul, map_smul]
      rfl)

/-! ### The bialgebra -/

variable {K} in
/-- The action of a tensor of two tensors of framed weight systems after the exchange of the two
middle factors. -/
theorem dualDistrib_weightTensor_tmul_tmul (s₁ s₂ t₁ t₂ : gradedWeightSystems K)
    (p q : Space K 1 ⊗[K] Space K 1) :
    TensorProduct.dualDistrib K _ _
        (weightTensor K (s₁ ⊗ₜ[K] s₂) ⊗ₜ[K] weightTensor K (t₁ ⊗ₜ[K] t₂))
        (TensorProduct.tensorTensorTensorComm K _ _ _ _ (p ⊗ₜ[K] q))
      = weightTensor K (s₁ ⊗ₜ[K] t₁) p * weightTensor K (s₂ ⊗ₜ[K] t₂) q := by
  have h : TensorProduct.dualDistrib K _ _
        (weightTensor K (s₁ ⊗ₜ[K] s₂) ⊗ₜ[K] weightTensor K (t₁ ⊗ₜ[K] t₂)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K (Space K 1) (Space K 1) (Space K 1)
          (Space K 1)).toLinearMap
      = TensorProduct.dualDistrib K _ _
        (weightTensor K (s₁ ⊗ₜ[K] t₁) ⊗ₜ[K] weightTensor K (s₂ ⊗ₜ[K] t₂)) :=
    TensorProduct.ext_fourfold' fun a b c d => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply, weightTensor_tmul,
        weightTensor_tmul, weightTensor_tmul, weightTensor_tmul, mul_mul_mul_comm]
  exact LinearMap.congr_fun h (p ⊗ₜ[K] q)

variable {K} in
/-- The product of two tensors of framed weight systems acts on `x ⊗ y` through the coproducts
of `x` and of `y`. -/
theorem weightTensor_mul (s t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K))
    (x y : Space K 1) :
    weightTensor K (s * t) (x ⊗ₜ[K] y)
      = TensorProduct.dualDistrib K _ _ (weightTensor K s ⊗ₜ[K] weightTensor K t)
          (TensorProduct.tensorTensorTensorComm K _ _ _ _
            (comul K 1 x ⊗ₜ[K] comul K 1 y)) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [zero_mul, map_zero, TensorProduct.zero_tmul, map_zero]
    rfl
  | add s s' hs hs' =>
    rw [add_mul, map_add, LinearMap.add_apply, hs, hs', map_add, TensorProduct.add_tmul, map_add,
      LinearMap.add_apply]
  | tmul s₁ s₂ =>
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [mul_zero, map_zero, TensorProduct.tmul_zero, map_zero]
      rfl
    | add t t' ht ht' =>
      rw [mul_add, map_add, LinearMap.add_apply, ht, ht', map_add, TensorProduct.tmul_add,
        map_add, LinearMap.add_apply]
    | tmul t₁ t₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, weightTensor_tmul,
        dualDistrib_weightTensor_tmul_tmul, gradedWeightSystems.mul_def,
        gradedWeightSystems.mul_def, weightProduct_apply, weightProduct_apply]

variable {K} in
/-- The tensor of two framed weight systems acts on a product in `A ⊗ A` through the
coproducts of the two framed weight systems. -/
theorem weightTensor_tmul_mul (a b : gradedWeightSystems K) (u v : Space K 1 ⊗[K] Space K 1) :
    weightTensor K (a ⊗ₜ[K] b) (u * v)
      = TensorProduct.dualDistrib K _ _
          (weightTensor K (weightCoproduct K a) ⊗ₜ[K] weightTensor K (weightCoproduct K b))
          (TensorProduct.tensorTensorTensorComm K _ _ _ _ (u ⊗ₜ[K] v)) := by
  have h : weightTensor K (a ⊗ₜ[K] b) ∘ₗ LinearMap.mul' K (Space K 1 ⊗[K] Space K 1)
      = TensorProduct.dualDistrib K _ _
          (weightTensor K (weightCoproduct K a) ⊗ₜ[K] weightTensor K (weightCoproduct K b)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K (Space K 1) (Space K 1) (Space K 1)
          (Space K 1)).toLinearMap :=
    TensorProduct.ext_fourfold' fun c d e f => by
      rw [LinearMap.comp_apply, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
        weightTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.dualDistrib_apply,
        weightTensor_weightCoproduct, weightTensor_weightCoproduct]
  exact LinearMap.congr_fun h (u ⊗ₜ[K] v)

variable {K} in
/-- The coproduct of framed weight systems is multiplicative. -/
theorem weightCoproduct_mul (a b : gradedWeightSystems K) :
    weightCoproduct K (a * b) = weightCoproduct K a * weightCoproduct K b :=
  weightCoproduct_eq fun x y => by
    rw [weightTensor_mul, ← weightTensor_tmul_mul, ← comul_mul, ← weightProduct_apply]
    rfl

/-- The bialgebra of framed weight systems. -/
instance gradedWeightSystems.instBialgebra : Bialgebra K ↥(gradedWeightSystems K) :=
  Bialgebra.mk' K _ weightCounit_weightUnit (fun {a b} => weightCounit_weightProduct_tmul a b)
    weightCoproduct_weightUnit (fun {a b} => weightCoproduct_mul a b)

end ChordDiagram

end
