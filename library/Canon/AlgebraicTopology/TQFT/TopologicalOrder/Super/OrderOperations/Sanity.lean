import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.OrderOperations

namespace OrderOperationsSanity

open CliffordAlgebra Algebra.SuperOpposite
open Algebra (SuperOpposite)
open scoped TensorProduct

/-- The odd generator `x` of `Cliff(1)` is its own odd component. -/
theorem proj_one_gen :
    GradedAlgebra.proj (evenOdd cliffOneForm) 1 (ι cliffOneForm 1) = ι cliffOneForm 1 := by
  rw [proj_of_mem _ (ι_mem_evenOdd_one _ 1), if_pos rfl]

/-- In `Cliff(1)ˢᵒᵖ` the odd generator squares to `+1`: `x ∘ x = −x x = 1`. A reading of the
super-opposite as the ordinary opposite (or as `A` itself) gives `−1`. -/
theorem toSuperOpposite_gen_mul_gen :
    toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) *
      toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) = 1 := by
  rw [toSuperOpposite_mul, superMul_of_mem _ (ι_mem_evenOdd_one _ 1) (ι_mem_evenOdd_one _ 1),
    CliffOne.ι_one_mul_self_eq_neg_one, show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl,
    pow_one, neg_one_smul, neg_neg, toSuperOpposite_one]

/-- The same in the bundled order `Cliff(1)ˢᵒᵖ`: its generator squares to `1`, where in
`Cliff(1)` it squares to `−1`. -/
theorem superOpposite_cliffOne_gen_mul_gen :
    (@id FermionicTopologicalOrder.cliffOneOrder.superOpposite.carrier (ι cliffOneForm 1)) *
      (@id FermionicTopologicalOrder.cliffOneOrder.superOpposite.carrier (ι cliffOneForm 1)) =
      1 :=
  toSuperOpposite_gen_mul_gen

/-- `sepMap (x ⊗ x) = −(x ⊗ x)`: the odd-odd part changes sign (the plain flip keeps it). -/
theorem sepMap_gen_tmul_gen :
    sepMap (evenOdd cliffOneForm) (ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) =
      -(toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) ⊗ₜ[ℂ]
        toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1)) := by
  rw [sepMap_tmul, proj_one_gen, two_nsmul]
  abel

/-- `sepMap (1 ⊗ 1 − x ⊗ x) = 1 ⊗ 1 + x ⊗ x`: twice the separability idempotent of `Cliff(1)`
goes to twice one of `Cliff(1)ˢᵒᵖ`. -/
theorem sepMap_cliffOne_idempotent :
    sepMap (evenOdd cliffOneForm)
        ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) - ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) =
      (1 : SuperOpposite (evenOdd cliffOneForm)) ⊗ₜ[ℂ] (1 : SuperOpposite (evenOdd cliffOneForm))
        + toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) ⊗ₜ[ℂ]
          toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) := by
  rw [map_sub, sepMap_gen_tmul_gen, sepMap_tmul, proj_one_one, map_zero,
    TensorProduct.zero_tmul, smul_zero, sub_zero, toSuperOpposite_one, sub_neg_eq_add]

/-- The product of `Cliff(1)ˢᵒᵖ` sends `1 ⊗ 1 + x ⊗ x` to `2`, as `Cliff(1)`'s product sends
`1 ⊗ 1 − x ⊗ x` to `2`. -/
theorem mul'_sepMap_cliffOne_idempotent :
    LinearMap.mul' ℂ (SuperOpposite (evenOdd cliffOneForm))
        (sepMap (evenOdd cliffOneForm)
          ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) -
            ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1)) = 2 := by
  rw [sepMap_cliffOne_idempotent, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply,
    toSuperOpposite_gen_mul_gen, one_mul, one_add_one_eq_two]

/-- A mis-reading: the plain flip `1 ⊗ 1 − x ⊗ x` of the idempotent of `Cliff(1)`, multiplied in
`Cliff(1)ˢᵒᵖ`, gives `0`, not `2`: the sign correction in `sepMap` is needed. -/
theorem mul'_plainFlip_cliffOne_idempotent :
    LinearMap.mul' ℂ (SuperOpposite (evenOdd cliffOneForm))
        ((1 : SuperOpposite (evenOdd cliffOneForm)) ⊗ₜ[ℂ]
            (1 : SuperOpposite (evenOdd cliffOneForm)) -
          toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) ⊗ₜ[ℂ]
            toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1)) = 0 := by
  rw [map_sub, LinearMap.mul'_apply, LinearMap.mul'_apply, toSuperOpposite_gen_mul_gen,
    one_mul, sub_self]

/-- `sepMapOdd (x ⊗ x) = x ⊗ x`: only the even-even part changes sign, and `x` has none. -/
theorem sepMapOdd_gen_tmul_gen :
    sepMapOdd (evenOdd cliffOneForm) (ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) =
      toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) ⊗ₜ[ℂ]
        toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1) := by
  rw [sepMapOdd_tmul, proj_one_gen, sub_self, map_zero, TensorProduct.zero_tmul, smul_zero,
    sub_zero]

/-- `sepMapOdd (1 ⊗ 1) = −(1 ⊗ 1)`: the even-even part changes sign. -/
theorem sepMapOdd_one_tmul_one :
    sepMapOdd (evenOdd cliffOneForm) ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) =
      -((1 : SuperOpposite (evenOdd cliffOneForm)) ⊗ₜ[ℂ]
        (1 : SuperOpposite (evenOdd cliffOneForm))) := by
  rw [sepMapOdd_tmul, proj_one_one, sub_zero, toSuperOpposite_one, two_nsmul]
  abel

/-- `Cliff(1)ˢᵒᵖ` is separable (the theorem applied at `Cliff(1)`). -/
theorem cliffOne_superOpposite_isMultifusion :
    Algebra.IsMultifusion ℂ (SuperOpposite (evenOdd cliffOneForm)) :=
  Algebra.SuperOpposite.isMultifusion _ CliffOne.isMultifusion

/-- `Cliff(1)ˢᵒᵖ` has trivial supercentre (the theorem applied at `Cliff(1)`). -/
theorem cliffOne_superOpposite_hasTrivialSupercenter :
    Algebra.HasTrivialSupercenter (grading (evenOdd cliffOneForm)) :=
  Algebra.SuperOpposite.hasTrivialSupercenter _ CliffOne.hasTrivialSupercenter

/-- `Cliff(1)ˢᵒᵖ` is a fermionic order (the theorem applied at `Cliff(1)`). -/
theorem cliffOne_superOpposite_isFermionicTopologicalOrder :
    Algebra.IsFermionicTopologicalOrder ℂ (grading (evenOdd cliffOneForm)) :=
  Algebra.SuperOpposite.isFermionicTopologicalOrder _
    FermionicTopologicalOrder.cliffOneOrder.isFermionicTopologicalOrder

/-- The odd generator is not supercentral in `Cliff(1)ˢᵒᵖ`: by the agreement of supercentres it
would be supercentral in `Cliff(1)`, hence a scalar. -/
theorem not_isSupercentral_gen :
    ¬ Algebra.IsSupercentral (grading (evenOdd cliffOneForm)) 1
      (toSuperOpposite (evenOdd cliffOneForm) (ι cliffOneForm 1)) := by
  rw [isSupercentral_superOpposite_iff]
  intro h
  obtain ⟨c, hc⟩ := CliffOne.hasTrivialSupercenter.2 1 _ h
  have h0 := CliffOne.eq_zero_of_smul_one_add_smul_ι_eq_zero (a := c) (b := -1)
    (by rw [← Algebra.algebraMap_eq_smul_one, hc, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h0.2)

/-- The unit `1` is supercentral of parity `0` in `Cliff(1)ˢᵒᵖ`, carried over from `Cliff(1)`. -/
theorem isSupercentral_one :
    Algebra.IsSupercentral (grading (evenOdd cliffOneForm)) 0
      (toSuperOpposite (evenOdd cliffOneForm) (1 : CliffordAlgebra cliffOneForm)) := by
  refine isSupercentral_superOpposite _ ⟨SetLike.GradedOne.one_mem, fun j a _ => ?_⟩
  rw [show ((0 : ZMod 2).val * j.val) = 0 by simp, pow_zero, one_smul, one_mul, mul_one]

/-- `Cliff(1)ˢᵒᵖ` has dimension `2`. -/
theorem finrank_cliffOne_superOpposite :
    Module.finrank ℂ FermionicTopologicalOrder.cliffOneOrder.superOpposite.carrier = 2 := by
  rw [FermionicTopologicalOrder.finrank_superOpposite]
  exact CliffOne.finrank_eq_two

/-- The even part of `1 ⊗ x` (bidegree `(0, 1)`) is `0`. -/
theorem tensorEvenPart_one_tmul_gen :
    Algebra.tensorEvenPart (evenOdd cliffOneForm)
      ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] ι cliffOneForm 1) = 0 := by
  rw [Algebra.tensorEvenPart_tmul, proj_one_one, proj_one_gen, sub_self,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

/-- The even part of `1 ⊗ 1 − x ⊗ x` (bidegrees `(0, 0)` and `(1, 1)`) is itself. -/
theorem tensorEvenPart_cliffOne_idempotent :
    Algebra.tensorEvenPart (evenOdd cliffOneForm)
        ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) - ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) =
      (1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) - ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1 := by
  rw [map_sub, Algebra.tensorEvenPart_tmul, Algebra.tensorEvenPart_tmul, proj_one_one,
    proj_one_gen, sub_self, sub_zero]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]

/-- The odd part of `1 ⊗ x + x ⊗ x` is `1 ⊗ x`: the odd part keeps bidegree `(0, 1)` and drops
bidegree `(1, 1)`. -/
theorem tensorOddPart_one_tmul_gen_add :
    Algebra.tensorOddPart (evenOdd cliffOneForm)
        ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] ι cliffOneForm 1 + ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) =
      (1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] ι cliffOneForm 1 := by
  rw [map_add, Algebra.tensorOddPart_tmul, Algebra.tensorOddPart_tmul, proj_one_one,
    proj_one_gen, sub_self, sub_zero]
  simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- `Cliff(1)` has an even separability idempotent (the theorem applied at `Cliff(1)`). -/
theorem cliffOne_exists_even_separabilityIdempotent :
    ∃ e : CliffordAlgebra cliffOneForm ⊗[ℂ] CliffordAlgebra cliffOneForm, Algebra.TensorProduct.IsBimoduleCentral e ∧
      LinearMap.mul' ℂ (CliffordAlgebra cliffOneForm) e = 1 ∧ Algebra.tensorEvenPart (evenOdd cliffOneForm) e = e :=
  Algebra.exists_even_separabilityIdempotent _ CliffOne.isMultifusion

/-- `sepTensor ((x ⊗ x) ⊗ (x ⊗ x)) = −(x ⊗ x) ⊗ (x ⊗ x)` in `(Cliff(1) ⊗̂ Cliff(1))^{⊗ 2}`: the
odd `x` of the second factor passes the odd `x` of the first, so the Koszul sign is `−1`; a
middle interchange without sign gives `+`. -/
theorem sepTensor_gen :
    GradedTensorProduct.sepTensor (evenOdd cliffOneForm) (evenOdd cliffOneForm)
        ((ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1) ⊗ₜ[ℂ]
          (ι cliffOneForm 1 ⊗ₜ[ℂ] ι cliffOneForm 1)) =
      -((ι cliffOneForm 1 ᵍ⊗ₜ[ℂ] ι cliffOneForm 1 :
            evenOdd cliffOneForm ᵍ⊗[ℂ] evenOdd cliffOneForm) ⊗ₜ[ℂ]
          (ι cliffOneForm 1 ᵍ⊗ₜ[ℂ] ι cliffOneForm 1 :
            evenOdd cliffOneForm ᵍ⊗[ℂ] evenOdd cliffOneForm)) := by
  rw [GradedTensorProduct.sepTensor_tmul, proj_one_gen, two_nsmul]
  abel

/-- In `Cliff(1) ⊗̂ Cliff(1)` the two odd generators anticommute: `(x ⊗ 1)(1 ⊗ x) = x ⊗ x` and
`(1 ⊗ x)(x ⊗ 1) = −x ⊗ x` (the product formula with its Koszul sign). -/
theorem gen_tmul_mul_eq :
    ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ι cliffOneForm 1 :
        evenOdd cliffOneForm ᵍ⊗[ℂ] evenOdd cliffOneForm) *
      (ι cliffOneForm 1 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) =
      -(ι cliffOneForm 1 ᵍ⊗ₜ[ℂ] ι cliffOneForm 1) := by
  rw [GradedTensorProduct.tmul_mul_tmul_eq, proj_one_gen]
  simp only [one_mul, mul_one, two_nsmul]
  abel

/-- `Cliff(1) ⊗̂ Cliff(1)` is separable (the theorem applied at `Cliff(1)`, twice). -/
theorem cliffOne_gradedTensor_isMultifusion :
    Algebra.IsMultifusion ℂ (evenOdd cliffOneForm ᵍ⊗[ℂ] evenOdd cliffOneForm) :=
  GradedTensorProduct.isMultifusion _ _ CliffOne.isMultifusion CliffOne.isMultifusion

/-- Over the homogeneous basis of `Cliff(1)`, the odd `1 ⊗ x` has no coefficient at an even
basis vector (a basis that is not homogeneous would fail this). -/
theorem coeff_one_tmul_gen_of_even
    (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex ℂ (evenOdd cliffOneForm i))
    (hβ : β.1 = 0) :
    GradedTensorProduct.coeff (evenOdd cliffOneForm) (evenOdd cliffOneForm) β
      ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ι cliffOneForm 1) = 0 := by
  rw [GradedTensorProduct.coeff_tmul, GradedTensorProduct.homBasis_repr_of_mem _
    (ι_mem_evenOdd_one _ 1) β (by rw [hβ]; decide), zero_smul]

/-- The coefficient of `1 ⊗ b_β` at `β` is `1`. -/
theorem coeff_one_tmul_homBasis
    (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex ℂ (evenOdd cliffOneForm i)) :
    GradedTensorProduct.coeff (evenOdd cliffOneForm) (evenOdd cliffOneForm) β
      ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] GradedTensorProduct.homBasis (evenOdd cliffOneForm) β) = 1 := by
  rw [GradedTensorProduct.coeff_tmul, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

/-- `Cliff(1) ⊗̂ Cliff(1)` has trivial supercentre (the theorem applied at `Cliff(1)`, twice). -/
theorem cliffOne_gradedTensor_hasTrivialSupercenter :
    Algebra.HasTrivialSupercenter
      (TenfoldWay.tensorGrading (evenOdd cliffOneForm) (evenOdd cliffOneForm)) :=
  GradedTensorProduct.hasTrivialSupercenter _ _ CliffOne.hasTrivialSupercenter
    CliffOne.hasTrivialSupercenter

/-- `Cliff(1) ⊗̂ Cliff(1)` is a fermionic order (the theorem applied at `Cliff(1)`, twice). -/
theorem cliffOne_gradedTensor_isFermionicTopologicalOrder :
    Algebra.IsFermionicTopologicalOrder ℂ
      (TenfoldWay.tensorGrading (evenOdd cliffOneForm) (evenOdd cliffOneForm)) :=
  GradedTensorProduct.isFermionicTopologicalOrder _ _
    FermionicTopologicalOrder.cliffOneOrder.isFermionicTopologicalOrder
    FermionicTopologicalOrder.cliffOneOrder.isFermionicTopologicalOrder

/-- `Cliff(1) ⊗̂ Cliff(1)` has dimension `4`. -/
theorem finrank_cliffOne_gradedTensor :
    Module.finrank ℂ (FermionicTopologicalOrder.cliffOneOrder.gradedTensor
      FermionicTopologicalOrder.cliffOneOrder).carrier = 4 := by
  rw [FermionicTopologicalOrder.finrank_gradedTensor]
  change Module.finrank ℂ (CliffordAlgebra cliffOneForm) * Module.finrank ℂ (CliffordAlgebra cliffOneForm) = 4
  rw [CliffOne.finrank_eq_two]

end OrderOperationsSanity
