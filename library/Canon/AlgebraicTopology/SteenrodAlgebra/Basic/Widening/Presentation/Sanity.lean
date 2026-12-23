import Canon.AlgebraicTopology.SteenrodAlgebra.Basic.Widening.Presentation

namespace SteenrodAlgebra.Sanity.Presentation

open SteenrodAlgebra TensorProduct

theorem sumFinsupp_single_inl (n : ℕ) : Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 3)
    (Finsupp.single (Sum.inl n : ℕ ⊕ ℕ) (1 : ZMod 3)) = (Finsupp.single n 1, 0) := by
  ext x
  · simp only [Finsupp.sumFinsuppLEquivProdFinsupp_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_single, Set.mem_range, reduceCtorEq, exists_const, not_false_eq_true,
      Finsupp.comapDomain_single_of_not_mem_range, Finsupp.single_apply]
  · simp only [Finsupp.sumFinsuppLEquivProdFinsupp_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_single, Set.mem_range, reduceCtorEq, exists_const, not_false_eq_true,
      Finsupp.comapDomain_single_of_not_mem_range, Finsupp.coe_zero, Pi.zero_apply]

theorem sumFinsupp_single_inr (n : ℕ) : Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 3)
    (Finsupp.single (Sum.inr n : ℕ ⊕ ℕ) (1 : ZMod 3)) = (0, Finsupp.single n 1) := by
  ext x
  · simp only [Finsupp.sumFinsuppLEquivProdFinsupp_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Set.mem_range, reduceCtorEq, exists_const, not_false_eq_true,
      Finsupp.comapDomain_single_of_not_mem_range, Finsupp.comapDomain_single, Finsupp.coe_zero,
      Pi.zero_apply]
  · simp only [Finsupp.sumFinsuppLEquivProdFinsupp_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Set.mem_range, reduceCtorEq, exists_const, not_false_eq_true,
      Finsupp.comapDomain_single_of_not_mem_range, Finsupp.comapDomain_single, Finsupp.single_apply]

/-- `DualOdd.equivTensor` sends `τ_s` to `1 ⊗ τ_s`. -/
theorem equivTensor_tau (p : ℕ) [Fact p.Prime] (σ : Type) [DecidableEq σ] (hp : p ≠ 2) (s : σ) :
    DualOdd.equivTensor p σ hp (DualOdd.tau p s) =
      1 ⊗ₜ ExteriorAlgebra.ι (ZMod p) (Finsupp.single s 1) := by
  simp only [DualOdd.equivTensor, DualOdd.tau, AlgEquiv.coe_restrictScalars, AlgEquiv.trans_apply,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, CliffordAlgebra.equivBaseChange_apply]
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  dsimp only
  rw [finsuppScalarRight_symm_apply_single, CliffordAlgebra.toBaseChange_ι]

/-- `DualOdd.equivTensor` sends a polynomial `x` (a scalar of the exterior algebra) to `x ⊗ 1`. -/
theorem equivTensor_algebraMap (p : ℕ) [Fact p.Prime] (σ : Type) [DecidableEq σ] (hp : p ≠ 2)
    (x : MvPolynomial σ (ZMod p)) :
    DualOdd.equivTensor p σ hp (algebraMap (MvPolynomial σ (ZMod p)) (DualOdd p σ) x) = x ⊗ₜ 1 := by
  simp only [DualOdd.equivTensor, AlgEquiv.coe_restrictScalars, AlgEquiv.commutes,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- The printed generator: `τₙ` goes to `+(1 ⊗ τₙ)` in `𝔽₃[ξ] ⊗ E(τ)`. -/
theorem equivTensor_tau_three : ∀ n : ℕ, DualOdd.equivTensor 3 ℕ (by decide) (DualOdd.tau 3 n) =
    1 ⊗ₜ ExteriorAlgebra.ι (ZMod 3) (Finsupp.single n 1) := by
  intro n
  simp only [DualOdd.equivTensor, DualOdd.tau, AlgEquiv.coe_restrictScalars, AlgEquiv.trans_apply,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, CliffordAlgebra.equivBaseChange_apply]
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  dsimp only
  rw [finsuppScalarRight_symm_apply_single, CliffordAlgebra.toBaseChange_ι]

/-- The printed generator: `ξₙ₊₁ = X n` goes to `X n ⊗ 1` in `𝔽₃[ξ] ⊗ E(τ)`. -/
theorem equivTensor_X_three : ∀ n : ℕ, DualOdd.equivTensor 3 ℕ (by decide)
    (algebraMap (MvPolynomial ℕ (ZMod 3)) (DualOdd 3 ℕ) (MvPolynomial.X n)) =
      MvPolynomial.X n ⊗ₜ 1 :=
  fun n => SteenrodAlgebra.Sanity.Presentation.equivTensor_algebraMap 3 ℕ (by decide) _

/-- `τ (inl n)` is `1 ⊗ (τₙ ⊗ 1)`: the left factor of the Koszul-signed square. -/
theorem equivTensorSquare_tau_inl : ∀ n : ℕ,
    DualOdd.equivTensorSquare 3 (by decide) (DualOdd.tau 3 (Sum.inl n)) =
      1 ⊗ₜ (CliffordAlgebra.ι _ (Finsupp.single n 1) ᵍ⊗ₜ 1) := by
  intro n
  rw [DualOdd.equivTensorSquare, AlgEquiv.trans_apply,
    SteenrodAlgebra.Sanity.Presentation.equivTensor_tau, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, map_one,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, CliffordAlgebra.prodEquiv_apply]
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  dsimp only
  rw [SteenrodAlgebra.Sanity.Presentation.sumFinsupp_single_inl, CliffordAlgebra.ofProd_ι_mk,
    map_zero]
  simp only [GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero, add_zero]

/-- `τ (inr n)` is `1 ⊗ (1 ⊗ τₙ)`: the right factor of the Koszul-signed square. -/
theorem equivTensorSquare_tau_inr : ∀ n : ℕ,
    DualOdd.equivTensorSquare 3 (by decide) (DualOdd.tau 3 (Sum.inr n)) =
      1 ⊗ₜ (1 ᵍ⊗ₜ CliffordAlgebra.ι _ (Finsupp.single n 1)) := by
  intro n
  rw [DualOdd.equivTensorSquare, AlgEquiv.trans_apply,
    SteenrodAlgebra.Sanity.Presentation.equivTensor_tau, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, map_one,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, CliffordAlgebra.prodEquiv_apply]
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  dsimp only
  rw [SteenrodAlgebra.Sanity.Presentation.sumFinsupp_single_inr, CliffordAlgebra.ofProd_ι_mk,
    map_zero]
  simp only [GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero, zero_add]

/-- `ξ'ₙ₊₁ = X (inl n)` is `(X n ⊗ 1) ⊗ 1`: the left polynomial factor. -/
theorem equivTensorSquare_X_inl : ∀ n : ℕ, DualOdd.equivTensorSquare 3 (by decide)
    (algebraMap (MvPolynomial (ℕ ⊕ ℕ) (ZMod 3)) (DualOdd 3 (ℕ ⊕ ℕ)) (MvPolynomial.X (Sum.inl n))) =
      (MvPolynomial.X n ⊗ₜ 1) ⊗ₜ 1 := by
  intro n
  rw [DualOdd.equivTensorSquare, AlgEquiv.trans_apply,
    SteenrodAlgebra.Sanity.Presentation.equivTensor_algebraMap, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, MvPolynomial.sumAlgEquiv_X_inl,
    AlgEquiv.coe_restrictScalars, MvPolynomial.algebraTensorAlgEquiv_symm_X,
    Algebra.TensorProduct.comm_tmul, map_one]

/-- `ξ''ₙ₊₁ = X (inr n)` is `(1 ⊗ X n) ⊗ 1`: the right polynomial factor. -/
theorem equivTensorSquare_X_inr : ∀ n : ℕ, DualOdd.equivTensorSquare 3 (by decide)
    (algebraMap (MvPolynomial (ℕ ⊕ ℕ) (ZMod 3)) (DualOdd 3 (ℕ ⊕ ℕ)) (MvPolynomial.X (Sum.inr n))) =
      (1 ⊗ₜ MvPolynomial.X n) ⊗ₜ 1 := by
  intro n
  rw [DualOdd.equivTensorSquare, AlgEquiv.trans_apply,
    SteenrodAlgebra.Sanity.Presentation.equivTensor_algebraMap, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, MvPolynomial.sumAlgEquiv_X_inr,
    AlgEquiv.coe_restrictScalars, map_one]
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.comm_tmul]

end SteenrodAlgebra.Sanity.Presentation
