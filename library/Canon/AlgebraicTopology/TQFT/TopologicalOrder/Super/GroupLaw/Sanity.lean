import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.GroupLaw

namespace MatrixTensorSanity

open CliffordAlgebra GradedTensorProduct FermionicTopologicalOrder
open scoped TensorProduct

/-- The grading of `Cliff(1)` by its even and odd parts. -/
abbrev 𝒞 : ZMod 2 → Submodule ℂ (CliffordAlgebra cliffOneForm) :=
  evenOdd cliffOneForm

/-- The odd generator `x` of `Cliff(1)`. -/
abbrev 𝔵 : CliffordAlgebra cliffOneForm :=
  ι cliffOneForm (1 : ℂ)

/-- `σ x = −x` in `Cliff(1)`: `parityAlgHom_of_mem_one` at the odd generator. -/
theorem parityAlgHom_gen : Algebra.parityAlgHom 𝒞 𝔵 = -𝔵 :=
  Algebra.parityAlgHom_of_mem_one 𝒞 (ι_mem_evenOdd_one _ 1)

/-- `σ (x²) = x²`: `parityAlgHom_of_mem_zero` at the even `x² = −1`. -/
theorem parityAlgHom_gen_mul_gen : Algebra.parityAlgHom 𝒞 (𝔵 * 𝔵) = 𝔵 * 𝔵 := by
  have h : 𝔵 * 𝔵 ∈ 𝒞 (1 + 1) :=
    SetLike.GradedMul.mul_mem (ι_mem_evenOdd_one cliffOneForm 1)
      (ι_mem_evenOdd_one cliffOneForm 1)
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h
  exact Algebra.parityAlgHom_of_mem_zero 𝒞 h

/-- `σ (1 + x) = 1 − x`, and `σ (σ (1 + x)) = 1 + x`: `parityAlgHom_mem` keeps the odd part
odd and `parityAlgHom_parityAlgHom` undoes `σ` on an inhomogeneous element. -/
theorem parityAlgHom_parityAlgHom_one_add_gen :
    Algebra.parityAlgHom 𝒞 (1 + 𝔵) = 1 - 𝔵 ∧
      Algebra.parityAlgHom 𝒞 (Algebra.parityAlgHom 𝒞 (1 + 𝔵)) = 1 + 𝔵 ∧
      Algebra.parityAlgHom 𝒞 𝔵 ∈ 𝒞 1 := by
  refine ⟨?_, Algebra.parityAlgHom_parityAlgHom 𝒞 _,
    Algebra.parityAlgHom_mem 𝒞 (ι_mem_evenOdd_one _ 1)⟩
  rw [map_add, map_one, parityAlgHom_gen, sub_eq_add_neg]

theorem parityAlgHom_one_tmul_gen :
    includeRight (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 𝔵 ∈
        TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 1 ∧
      Algebra.parityAlgHom (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)
          ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) = (1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵) := by
  refine ⟨includeRight_mem_tensorGrading _ 𝒞 (ι_mem_evenOdd_one _ 1), ?_⟩
  rw [parityAlgHom_one_tmul, parityAlgHom_gen]

/-- `E₀₁ ⊗ x ↦ E₀₁(1 ⊗ (−x))`: the column index `1` is odd, so `x` is twisted by `σ`. An
untwisted reading `M ⊗ b ↦ (M_pq ⊗ b)` gives `+x`. -/
theorem gradedTensorToMatrix_single_zero_one :
    Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) =
      Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵)) := by
  ext p q
  rw [Matrix.gradedTensorToMatrix_tmul]
  fin_cases p <;> fin_cases q <;>
    simp [parityAlgHom_gen, GradedTensorProduct.tmul]

/-- Non-example: the untwisted value `E₀₁(1 ⊗ x)` is not the image of `E₀₁ ⊗ x`, as
`1 ⊗ (−x) ≠ 1 ⊗ x` in `ℂ ⊗̂ Cliff(1)` (`u ↦ 1 ⊗ u` is injective and `x ≠ 0`). -/
theorem gradedTensorToMatrix_single_zero_one_ne_untwisted :
    Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) ≠
      Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) := by
  rw [gradedTensorToMatrix_single_zero_one]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.single_apply_same, Matrix.single_apply_same] at h01
  have hneg : -𝔵 = 𝔵 :=
    GradedTensorProduct.one_tmul_injective (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞
      (algebraMap ℂ ℂ).injective h01
  have hx0 : 𝔵 = 0 := by
    have h2 : (2 : ℂ) • 𝔵 = 0 := by rw [two_smul]; nth_rewrite 1 [← hneg]; exact neg_add_cancel 𝔵
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 : 𝔵 * 𝔵 = -1 := CliffOne.ι_one_mul_self_eq_neg_one
  rw [hx0, zero_mul, eq_comm, neg_eq_zero] at h1
  have h2 : Module.finrank ℂ (CliffordAlgebra cliffOneForm) = 2 := CliffOne.finrank_eq_two
  have : Subsingleton (CliffordAlgebra cliffOneForm) := subsingleton_of_zero_eq_one h1.symm
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

/-- `E₁₀ ⊗ x ↦ E₁₀(1 ⊗ x)`: the column index `0` is even, no sign. With the previous check, the
twist is by the parity of the column, not of the row. -/
theorem gradedTensorToMatrix_single_one_zero :
    Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.single (1 : Fin 2) 0 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) =
      Matrix.single (1 : Fin 2) 0 ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) := by
  ext p q
  rw [Matrix.gradedTensorToMatrix_tmul]
  fin_cases p <;> fin_cases q <;>
    simp [GradedTensorProduct.tmul]

/-- The Koszul rule of the construction at `E₀₁` (odd in `Mat_{1|1}(ℂ)`) and `x` (odd): the
sign is `(−1)^{1·1} = −1`. -/
theorem mapMatrix_includeLeft_mul_twistDiag_cliffOne :
    ∃ h : Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∈
        Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1,
      (includeLeft (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞).mapMatrix
          ((⟨_, h⟩ : Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1) :
            Matrix (Fin 2) (Fin 2) ℂ) *
          ((Matrix.twistDiag (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)
            ![0, 1]).comp (includeRight (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)) 𝔵 =
        (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) •
          (((Matrix.twistDiag (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)
            ![0, 1]).comp (includeRight (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)) 𝔵 *
          (includeLeft (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞).mapMatrix
            ((⟨_, h⟩ : Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1) :
              Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1 := by
    intro i j
    by_cases hij : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hij
      rw [show (1 : ZMod 2) + ![(0 : ZMod 2), 1] 0 + ![(0 : ZMod 2), 1] 1 = 0 by decide,
        TenfoldWay.pureEvenGrading, if_pos rfl]
      exact Submodule.mem_top
    · convert Submodule.zero_mem _
      exact Matrix.single_apply_of_ne _ _ _ _ _
        (fun h' : (0 : Fin 2) = i ∧ (1 : Fin 2) = j => hij ⟨h'.1.symm, h'.2.symm⟩)
  exact ⟨h, Matrix.mapMatrix_includeLeft_mul_twistDiag _ 𝒞 ![0, 1] ⟨_, h⟩
    ⟨𝔵, ι_mem_evenOdd_one _ 1⟩⟩

/-- The inverse sends `E₀₁(1 ⊗ x)` to `E₀₁ ⊗ (−x)` (`matrixToGradedTensor_single_tmul`, the
twist `twist_apply` at the odd column). -/
theorem matrixToGradedTensor_single_zero_one :
    Matrix.matrixToGradedTensor (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵)) =
      Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵) := by
  rw [Matrix.matrixToGradedTensor_single_tmul,
    if_neg (show ¬((![0, 1] : Fin 2 → ZMod 2) 1 = 0) by decide), parityAlgHom_gen]

/-- `twist_apply` and `twist_twist` at the odd column: `σ x = −x` and `σ (σ x) = x`. -/
theorem twist_gen :
    (if (![0, 1] : Fin 2 → ZMod 2) 1 = 0 then LinearMap.id
        else (Algebra.parityAlgHom 𝒞).toLinearMap) 𝔵 = -𝔵 ∧
      (if (![0, 1] : Fin 2 → ZMod 2) 1 = 0 then
          (if (![0, 1] : Fin 2 → ZMod 2) 1 = 0 then 𝔵 else Algebra.parityAlgHom 𝒞 𝔵)
        else Algebra.parityAlgHom 𝒞
          (if (![0, 1] : Fin 2 → ZMod 2) 1 = 0 then 𝔵 else Algebra.parityAlgHom 𝒞 𝔵)) = 𝔵 := by
  refine ⟨?_, Matrix.twist_twist 𝒞 ![0, 1] 1 𝔵⟩
  rw [Matrix.twist_apply, if_neg (show ¬((![0, 1] : Fin 2 → ZMod 2) 1 = 0) by decide),
    parityAlgHom_gen]

/-- The round trip `Mat_{1|1}(ℂ) ⊗̂ Cliff(1) → Mat₂(ℂ ⊗̂ Cliff(1)) →` back, at `E₀₁ ⊗ x`, and the
other way at `E₀₁(1 ⊗ x)`. -/
theorem round_trips :
    Matrix.matrixToGradedTensor (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
          (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵)) =
        Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵 ∧
      Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
          (Matrix.matrixToGradedTensor (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
            (Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵))) =
        Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) :=
  ⟨Matrix.matrixToGradedTensor_gradedTensorToMatrix _ 𝒞 ![0, 1] _,
    Matrix.gradedTensorToMatrix_matrixToGradedTensor _ 𝒞 ![0, 1] _⟩

/-- The isomorphism at `E₀₁ ⊗ x` and its inverse at `E₀₁(1 ⊗ (−x))`. -/
theorem gradedTensorEquiv_single_zero_one :
    Matrix.gradedTensorEquiv (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
        (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) =
        Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵)) ∧
      (Matrix.gradedTensorEquiv (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]).symm
          (Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵))) =
        Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵 := by
  have h : Matrix.gradedTensorEquiv (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
      (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) =
      Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵)) := by
    rw [Matrix.gradedTensorEquiv_apply, gradedTensorToMatrix_single_zero_one]
  exact ⟨h, (AlgEquiv.symm_apply_eq _).mpr h.symm⟩

/-- The grading at `E₀₁ ⊗ x`: it is even in `Mat_{1|1}(ℂ) ⊗̂ Cliff(1)` (`1 + 1 = 0`), and its
image `E₀₁(1 ⊗ (−x))` is even in `Mat_{1|1}(ℂ ⊗̂ Cliff(1))` (entry `(0, 1)` of degree
`0 + 0 + 1 = 1`, the degree of `1 ⊗ x`); `gradedTensorToMatrix_mem` and `gradedTensorEquiv_mem`. -/
theorem gradedTensorEquiv_mem_single_zero_one :
    Matrix.single (0 : Fin 2) 1 ((1 : ℂ) ᵍ⊗ₜ[ℂ] (-𝔵)) ∈
        Matrix.parityGrading (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)
          ![0, 1] 0 ∧
      Matrix.gradedTensorToMatrix (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞 ![0, 1]
          (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) ∈
        Matrix.parityGrading (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading ℂ ℂ) 𝒞)
          ![0, 1] 0 := by
  have h : Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1 := by
    intro i j
    by_cases hij : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hij
      rw [show (1 : ZMod 2) + ![(0 : ZMod 2), 1] 0 + ![(0 : ZMod 2), 1] 1 = 0 by decide,
        TenfoldWay.pureEvenGrading, if_pos rfl]
      exact Submodule.mem_top
    · convert Submodule.zero_mem _
      exact Matrix.single_apply_of_ne _ _ _ _ _
        (fun h' : (0 : Fin 2) = i ∧ (1 : Fin 2) = j => hij ⟨h'.1.symm, h'.2.symm⟩)
  have hz : (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵 :
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] ᵍ⊗[ℂ] 𝒞) ∈
      TenfoldWay.tensorGrading (Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1])
        𝒞 0 := by
    have h' := tmul_mem_tensorGrading _ 𝒞 h (ι_mem_evenOdd_one cliffOneForm 1)
    rwa [show (1 + 1 : ZMod 2) = 0 by decide] at h'
  have h1 := Matrix.gradedTensorEquiv_mem _ 𝒞 ![0, 1] 0 _ hz
  rw [(gradedTensorEquiv_single_zero_one).1] at h1
  exact ⟨h1, Matrix.gradedTensorToMatrix_mem _ 𝒞 ![0, 1] hz⟩

theorem cliffOne_of_algEquiv_of_algEquiv :
    cliffOneOrder.IsSuperBrauerEquivalent cliffOneOrder :=
  IsSuperBrauerEquivalent.of_algEquiv_of_algEquiv involuteEquiv
    (fun _ _ h => (involute_mem_evenOdd_iff cliffOneForm).mpr h)
    (IsSuperBrauerEquivalent.refl cliffOneOrder) involuteEquiv
    (fun _ _ h => (involute_mem_evenOdd_iff cliffOneForm).mpr h)

/-- The left factor: `ℂ ⊗̂ Cliff(1) ∼ Cliff(1)` gives
`(ℂ ⊗̂ Cliff(1)) ⊗̂ Cliff(1) ∼ Cliff(1) ⊗̂ Cliff(1)`. -/
theorem gradedTensor_left_cliffOne :
    IsSuperBrauerEquivalent
      (((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder).gradedTensor cliffOneOrder)
      (cliffOneOrder.gradedTensor cliffOneOrder) :=
  (isSuperBrauerEquivalent_unitOrder_gradedTensor cliffOneOrder).gradedTensor_left cliffOneOrder

/-- The right factor: `ℂ ⊗̂ Cliff(1) ∼ Cliff(1)` gives
`Cliff(1) ⊗̂ (ℂ ⊗̂ Cliff(1)) ∼ Cliff(1) ⊗̂ Cliff(1)`. -/
theorem gradedTensor_right_cliffOne :
    IsSuperBrauerEquivalent
      (cliffOneOrder.gradedTensor ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder))
      (cliffOneOrder.gradedTensor cliffOneOrder) :=
  IsSuperBrauerEquivalent.gradedTensor_right cliffOneOrder
    (isSuperBrauerEquivalent_unitOrder_gradedTensor cliffOneOrder)


theorem lmul_gen_mem_parityGrading_one :
    Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 ∈ Module.End.parityGrading 𝒞 1 ∧
      (Algebra.parityAlgHom 𝒞).toLinearMap ∈ Module.End.parityGrading 𝒞 0 := by
  refine ⟨(Module.End.mem_parityGrading 𝒞).mpr fun j a ha => ?_, fun j a ha => ?_⟩
  · exact SetLike.GradedMul.mul_mem (ι_mem_evenOdd_one cliffOneForm 1) ha
  · rw [zero_add]
    exact Algebra.parityAlgHom_mem 𝒞 ha

/-- Left multiplication by `x` is not even: `x · 1 = x` would be even and odd, hence `0`, and
then `x² = −1` would be `0` in `Cliff(1)`, of dimension `2`. A reading of the grading that
ignores parity (all of `End_k(A)` even) fails here. -/
theorem lmul_gen_not_mem_parityGrading_zero :
    Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 ∉ Module.End.parityGrading 𝒞 0 := by
  intro h
  have h0 : 𝔵 * 1 ∈ 𝒞 (0 + 0) := h 0 1 (SetLike.GradedOne.one_mem (A := 𝒞))
  rw [mul_one, add_zero] at h0
  have hx : 𝔵 = 0 := by
    have e := Algebra.SuperOpposite.proj_of_mem 𝒞 (j := 1) h0
    rw [Algebra.SuperOpposite.proj_of_mem 𝒞 (ι_mem_evenOdd_one cliffOneForm 1), if_pos rfl,
      if_neg (by decide)] at e
    exact e
  have h1 : 𝔵 * 𝔵 = -1 := CliffOne.ι_one_mul_self_eq_neg_one
  rw [hx, zero_mul, eq_comm, neg_eq_zero] at h1
  have h2 : Module.finrank ℂ (CliffordAlgebra cliffOneForm) = 2 := CliffOne.finrank_eq_two
  have : Subsingleton (CliffordAlgebra cliffOneForm) := subsingleton_of_zero_eq_one h1.symm
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

/-- The parity projections of `L_{1+x}` on `1`: `parityProj 0` gives `1` and `parityProj 1` gives
`x` (`parityProj_apply_of_mem`); `parityProj_mem`, `sum_parityProj` and `parityProj_of_mem`
applied at `L_{1+x}` and at the odd `L_x`. -/
theorem parityProj_lmul_one_add_gen :
    Module.End.parityProj 𝒞 0 (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵)) 1 = 1 ∧
      Module.End.parityProj 𝒞 1 (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵)) 1 = 𝔵 ∧
      Module.End.parityProj 𝒞 1 (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵)) ∈
        Module.End.parityGrading 𝒞 1 ∧
      ∑ d, Module.End.parityProj 𝒞 d (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵)) =
        Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵) ∧
      Module.End.parityProj 𝒞 0 (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) = 0 := by
  have h1 : (1 : CliffordAlgebra cliffOneForm) ∈ 𝒞 0 := SetLike.GradedOne.one_mem
  have hx : 𝔵 ∈ 𝒞 1 := ι_mem_evenOdd_one cliffOneForm 1
  refine ⟨?_, ?_, Module.End.parityProj_mem 𝒞 1 _, Module.End.sum_parityProj 𝒞 _, ?_⟩
  · rw [Module.End.parityProj_apply_of_mem 𝒞 0 _ h1]
    change GradedAlgebra.proj 𝒞 (0 + 0) ((1 + 𝔵) * 1) = 1
    rw [mul_one, add_zero, map_add, Algebra.SuperOpposite.proj_of_mem 𝒞 h1,
      Algebra.SuperOpposite.proj_of_mem 𝒞 hx,
      if_pos rfl, if_neg (by decide), add_zero]
  · rw [Module.End.parityProj_apply_of_mem 𝒞 1 _ h1]
    change GradedAlgebra.proj 𝒞 (1 + 0) ((1 + 𝔵) * 1) = 𝔵
    rw [mul_one, add_zero, map_add, Algebra.SuperOpposite.proj_of_mem 𝒞 h1,
      Algebra.SuperOpposite.proj_of_mem 𝒞 hx,
      if_neg (by decide), if_pos rfl, zero_add]
  · rw [Module.End.parityProj_of_mem 𝒞 lmul_gen_mem_parityGrading_one.1, if_neg (by decide)]

/-- The grading of `End_k(Cliff(1))` is multiplicative (`parityGrading.gradedMonoid`):
`L_x ∘ L_x = L_{x²} = −1`, of parity `1 + 1 = 0`. -/
theorem lmul_gen_mul_lmul_gen :
    Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 * Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 = -1 ∧
      Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 * Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 ∈
        Module.End.parityGrading 𝒞 0 := by
  refine ⟨?_, ?_⟩
  · rw [← map_mul, CliffOne.ι_one_mul_self_eq_neg_one, map_neg, map_one]
  · have h := SetLike.GradedMul.mul_mem lmul_gen_mem_parityGrading_one.1
      lmul_gen_mem_parityGrading_one.1
    rwa [show (1 + 1 : ZMod 2) = 0 by decide] at h

/-- The projection of the superalgebra `End_k(Cliff(1))` (`parityGrading.gradedAlgebra`) onto
degree `1`, at `L_{1+x}`, sends `1` to `x`: the instance's decomposition is `parityProj`. -/
theorem proj_lmul_one_add_gen :
    GradedAlgebra.proj (Module.End.parityGrading 𝒞) 1
      (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) (1 + 𝔵)) 1 = 𝔵 := by
  have key : ∀ (d : ZMod 2) (f : Module.End ℂ (CliffordAlgebra cliffOneForm)),
      GradedAlgebra.proj (Module.End.parityGrading 𝒞) d f = Module.End.parityProj 𝒞 d f := by
    intro d f
    conv_lhs => rw [← Module.End.sum_parityProj 𝒞 f]
    rw [map_sum, Finset.sum_eq_single d (fun d' _ hd' => by
        rw [Algebra.SuperOpposite.proj_of_mem _ (Module.End.parityProj_mem 𝒞 d' f),
          if_neg (Ne.symm hd')])
      (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]),
      Algebra.SuperOpposite.proj_of_mem _ (Module.End.parityProj_mem 𝒞 d f), if_pos rfl]
  rw [key]
  exact parityProj_lmul_one_add_gen.2.1

/-- The signed right multiplication by `x`: `1 ↦ x` and `x ↦ σ(x) x = −x² = 1`; the plain right
multiplication would give `x² = −1`. -/
theorem superMulRight_gen :
    Module.End.superMulRight 𝒞 𝔵 1 = 𝔵 ∧ Module.End.superMulRight 𝒞 𝔵 𝔵 = 1 := by
  have hx : 𝔵 ∈ 𝒞 1 := ι_mem_evenOdd_one cliffOneForm 1
  refine ⟨?_, ?_⟩
  · rw [Module.End.superMulRight_of_mem 𝒞 hx, if_neg (by decide), map_one, one_mul]
  · rw [Module.End.superMulRight_of_mem 𝒞 hx, if_neg (by decide), parityAlgHom_gen, neg_mul,
      CliffOne.ι_one_mul_self_eq_neg_one, neg_neg]

/-- In `Cliff(1)ˢᵒᵖ`, `x ∘ x = −x² = 1`; the algebra map `superMulRightAlgHom` sends it to the
identity, which on `1` agrees with `R^s_x (R^s_x 1) = R^s_x x = 1`
(`superMulRight_superMul_of_mem`, `superMulRight_superMul`). -/
theorem superMulRightAlgHom_gen_mul_gen :
    Module.End.superMulRightAlgHom 𝒞
        (Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵 *
          Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) 1 = 1 ∧
      Module.End.superMulRight 𝒞 (Algebra.superMul 𝒞 𝔵 𝔵) =
        Module.End.superMulRight 𝒞 𝔵 * Module.End.superMulRight 𝒞 𝔵 ∧
      Module.End.superMulRight 𝒞 (Algebra.superMul 𝒞 (1 + 𝔵) 𝔵) =
        Module.End.superMulRight 𝒞 (1 + 𝔵) * Module.End.superMulRight 𝒞 𝔵 := by
  have hx : 𝔵 ∈ 𝒞 1 := ι_mem_evenOdd_one cliffOneForm 1
  refine ⟨?_, Module.End.superMulRight_superMul_of_mem 𝒞 hx hx,
    Module.End.superMulRight_superMul 𝒞 _ _⟩
  rw [map_mul, Module.End.mul_apply]
  change Module.End.superMulRight 𝒞 𝔵 (Module.End.superMulRight 𝒞 𝔵 1) = 1
  rw [superMulRight_gen.1, superMulRight_gen.2]

/-- The Koszul rule of `toEnd` at `x` and `x` (sign `−1`). -/
theorem lmul_mul_superMulRightAlgHom_gen :
    Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 *
        Module.End.superMulRightAlgHom 𝒞 (Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) =
      (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) •
        (Module.End.superMulRightAlgHom 𝒞 (Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) *
          Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) :=
  Module.End.lmul_mul_superMulRightAlgHom 𝒞 (⟨𝔵, ι_mem_evenOdd_one cliffOneForm 1⟩ : 𝒞 1)
    (⟨Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵, ι_mem_evenOdd_one cliffOneForm 1⟩ :
      Algebra.SuperOpposite.grading 𝒞 1)

/-- `toEnd (x ⊗ x)` sends `1 ↦ x · 1 · x = −1` and `x ↦ x σ(x) x = x`: it is `−σ`, even
(`toEnd_mem`: `x ⊗ x` has degree `1 + 1 = 0`). An unsigned `a ⊗ b ↦ (y ↦ a y b)` would send
`x` to `x x x = −x`. -/
theorem toEnd_gen_tmul_gen :
    GradedTensorProduct.toEnd 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) 1 = -1 ∧
      GradedTensorProduct.toEnd 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) 𝔵 =
        𝔵 ∧
      GradedTensorProduct.toEnd 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) ∈
        Module.End.parityGrading 𝒞 0 := by
  have hx : 𝔵 ∈ 𝒞 1 := ι_mem_evenOdd_one cliffOneForm 1
  refine ⟨?_, ?_, ?_⟩
  · rw [GradedTensorProduct.toEnd_tmul, LinearEquiv.symm_apply_apply, superMulRight_gen.1,
      CliffOne.ι_one_mul_self_eq_neg_one]
  · rw [GradedTensorProduct.toEnd_tmul, LinearEquiv.symm_apply_apply, superMulRight_gen.2,
      mul_one]
  · have hz := GradedTensorProduct.tmul_mem_tensorGrading 𝒞 (Algebra.SuperOpposite.grading 𝒞)
      hx (show Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵 ∈ Algebra.SuperOpposite.grading 𝒞 1
        from hx)
    rw [show (1 + 1 : ZMod 2) = 0 by decide] at hz
    exact GradedTensorProduct.toEnd_mem 𝒞 hz

/-- In any homogeneous basis of `Cliff(1)` (`homBasis`), the matrix of `L_x` is odd for the
parity vector of the basis (`toMatrixAlgEquiv_homBasis_mem`). -/
theorem toMatrixAlgEquiv_homBasis_lmul_gen
    [Fintype (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex ℂ (𝒞 i))]
    [DecidableEq (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex ℂ (𝒞 i))] :
    LinearMap.toMatrixAlgEquiv (GradedTensorProduct.homBasis 𝒞)
        (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ)
        (fun β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex ℂ (𝒞 i) => β.1) 1 :=
  Module.End.toMatrixAlgEquiv_homBasis_mem 𝒞 lmul_gen_mem_parityGrading_one.1

/-- `exists_algEquiv_matrix` at `Cliff(1)` (dimension `2`): the graded isomorphism
`End_k(Cliff(1)) ≅ Mat_δ(ℂ)` sends `L_x` to a nonzero matrix which is odd and not even. -/
theorem exists_algEquiv_matrix_cliffOne :
    ∃ (δ : Fin (Module.finrank ℂ (CliffordAlgebra cliffOneForm)) → ZMod 2)
      (e : Module.End ℂ (CliffordAlgebra cliffOneForm) ≃ₐ[ℂ]
        Matrix (Fin (Module.finrank ℂ (CliffordAlgebra cliffOneForm))) (Fin (Module.finrank ℂ (CliffordAlgebra cliffOneForm))) ℂ),
      e (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) ≠ 0 ∧
        e (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) ∈
          Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) δ 1 ∧
        e (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵) ∉
          Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) δ 0 := by
  have : FiniteDimensional ℂ (CliffordAlgebra cliffOneForm) :=
    Module.finite_of_finrank_pos (by rw [CliffOne.finrank_eq_two]; norm_num)
  obtain ⟨δ, e, he⟩ := Module.End.exists_algEquiv_matrix 𝒞
  refine ⟨δ, e, fun h => ?_, he 1 _ lmul_gen_mem_parityGrading_one.1, fun h0 => ?_⟩
  · have hL : Algebra.lmul ℂ (CliffordAlgebra cliffOneForm) 𝔵 = 0 := e.injective (h.trans (map_zero e).symm)
    exact lmul_gen_not_mem_parityGrading_zero (hL ▸ Submodule.zero_mem _)
  · have h := GradedTensorProduct.symm_mem (Module.End.parityGrading 𝒞)
      (Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) δ) e he 0 _ h0
    rw [e.symm_apply_apply] at h
    exact lmul_gen_not_mem_parityGrading_zero h

/-- `toEnd` is bijective at `Cliff(1)`: every `f` with `f 1 = p + q x`, `f x = r + s x` is the
image of `½(p+s) 1⊗1 + ½(q−r) x⊗1 + ½(q+r) 1⊗x + ½(s−p) x⊗x`, and
`dim (Cliff(1) ⊗̂ Cliff(1)ˢᵒᵖ) = 4 = dim End_ℂ(Cliff(1))`. -/
theorem toEnd_cliffOne_bijective : Function.Bijective (GradedTensorProduct.toEnd 𝒞) := by
  have hfin : FiniteDimensional ℂ (CliffordAlgebra cliffOneForm) :=
    Module.finite_of_finrank_pos (by rw [CliffOne.finrank_eq_two]; norm_num)
  have h1 : (1 : CliffordAlgebra cliffOneForm) ∈ 𝒞 0 := SetLike.GradedOne.one_mem
  have hx : 𝔵 ∈ 𝒞 1 := ι_mem_evenOdd_one cliffOneForm 1
  have hxx := CliffOne.ι_one_mul_self_eq_neg_one
  have σ1 : Algebra.parityAlgHom 𝒞 (1 : CliffordAlgebra cliffOneForm) = 1 := map_one _
  have σx : Algebra.parityAlgHom 𝒞 𝔵 = -𝔵 := Algebra.parityAlgHom_of_mem_one 𝒞 hx
  have hext : ∀ f g : Module.End ℂ (CliffordAlgebra cliffOneForm), f 1 = g 1 → f 𝔵 = g 𝔵 → f = g := by
    intro f g h₁ h₂
    ext y
    obtain ⟨a, b, rfl⟩ := CliffOne.exists_eq_smul_one_add_smul_ι y
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]
  have R0 : ∀ y, Module.End.superMulRight 𝒞 (1 : CliffordAlgebra cliffOneForm) y = y := fun y => by
    rw [Module.End.superMulRight_of_mem 𝒞 h1, if_pos rfl, mul_one]
  have R1 : ∀ y, Module.End.superMulRight 𝒞 𝔵 y = Algebra.parityAlgHom 𝒞 y * 𝔵 := fun y => by
    rw [Module.End.superMulRight_of_mem 𝒞 hx, if_neg (by decide)]
  have T : ∀ (a : CliffordAlgebra cliffOneForm) (b : CliffordAlgebra cliffOneForm) (y : CliffordAlgebra cliffOneForm),
      GradedTensorProduct.toEnd 𝒞 (a ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 b) y =
        a * Module.End.superMulRight 𝒞 b y := fun a b y => by
    rw [GradedTensorProduct.toEnd_tmul, LinearEquiv.symm_apply_apply]
  have hsurj : Function.Surjective (GradedTensorProduct.toEnd 𝒞) := by
    intro f
    obtain ⟨p, q, hp⟩ := CliffOne.exists_eq_smul_one_add_smul_ι (f 1)
    obtain ⟨r, s, hr⟩ := CliffOne.exists_eq_smul_one_add_smul_ι (f 𝔵)
    refine ⟨((p + s) / 2) • ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 1) +
      ((q - r) / 2) • (𝔵 ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 1) +
      ((q + r) / 2) • ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵) +
      ((s - p) / 2) • (𝔵 ᵍ⊗ₜ[ℂ] Algebra.SuperOpposite.toSuperOpposite 𝒞 𝔵), ?_⟩
    refine hext _ _ ?_ ?_
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T, R0, R1, σ1,
        one_mul, mul_one, hxx, hp]
      module
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T, R0, R1, σx,
        one_mul, mul_one, neg_mul, hxx, neg_neg, hr]
      module
  have hdom : Module.finrank ℂ (𝒞 ᵍ⊗[ℂ] Algebra.SuperOpposite.grading 𝒞) = 4 := by
    rw [← (GradedTensorProduct.of ℂ 𝒞 (Algebra.SuperOpposite.grading 𝒞)).finrank_eq,
      Module.finrank_tensorProduct,
      ← (Algebra.SuperOpposite.toSuperOpposite 𝒞).finrank_eq, CliffOne.finrank_eq_two]
  have hcod : Module.finrank ℂ (Module.End ℂ (CliffordAlgebra cliffOneForm)) = 4 := by
    rw [Module.finrank_linearMap, CliffOne.finrank_eq_two]
  have : FiniteDimensional ℂ (𝒞 ᵍ⊗[ℂ] Algebra.SuperOpposite.grading 𝒞) :=
    Module.finite_of_finrank_pos (by rw [hdom]; norm_num)
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (GradedTensorProduct.toEnd 𝒞).toLinearMap) (hdom.trans hcod.symm)).mpr hsurj

/-- `isSuperBrauerEquivalent_gradedTensor_superOpposite_of_bijective` at `Cliff(1)`:
`Cliff(1) ⊗̂ Cliff(1)ˢᵒᵖ` is super Brauer equivalent to the unit order `[ℂ]`. -/
theorem cliffOne_gradedTensor_superOpposite_isSuperBrauerEquivalent_unit :
    (cliffOneOrder.gradedTensor cliffOneOrder.superOpposite).IsSuperBrauerEquivalent
      (unitOrder.{0, 0} ℂ) := by
  have : FiniteDimensional ℂ cliffOneOrder.carrier :=
    Module.finite_of_finrank_pos (by
      rw [show Module.finrank ℂ cliffOneOrder.carrier = 2 from CliffOne.finrank_eq_two]
      norm_num)
  exact isSuperBrauerEquivalent_gradedTensor_superOpposite_of_bijective.{0, 0} cliffOneOrder
    toEnd_cliffOne_bijective


/-- `injective_of_ker_proj` at `Cliff(1)`: left multiplication `Cliff(1) → End_ℂ(Cliff(1))` is
injective (its kernel is graded: `L_y = 0` forces `y = L_y 1 = 0`). -/
theorem lmul_cliffOne_injective : Function.Injective (Algebra.lmul ℂ (CliffordAlgebra cliffOneForm)) := by
  refine Algebra.IsFermionicTopologicalOrder.injective_of_ker_proj 𝒞
    cliffOneOrder.isFermionicTopologicalOrder _ fun y hy => ?_
  have hy0 : y = 0 := by
    have h := congrArg (fun f : Module.End ℂ (CliffordAlgebra cliffOneForm) => f 1) hy
    simpa using h
  rw [hy0, map_zero, map_zero]

/-- `toEnd_injective`, `toEnd_bijective` at `Cliff(1)` (the general proof, beside the explicit
one of `toEnd_cliffOne_bijective`). -/
theorem toEnd_cliffOneOrder_bijective :
    Function.Injective (GradedTensorProduct.toEnd cliffOneOrder.grading) ∧
      Function.Bijective (GradedTensorProduct.toEnd cliffOneOrder.grading) := by
  have : FiniteDimensional ℂ cliffOneOrder.carrier :=
    Module.finite_of_finrank_pos (by
      rw [show Module.finrank ℂ cliffOneOrder.carrier = 2 from CliffOne.finrank_eq_two]
      norm_num)
  exact ⟨toEnd_injective cliffOneOrder, toEnd_bijective cliffOneOrder⟩

/-- `IsMultifusion.finiteDimensional` at `Cliff(1)` and at `Cliff(1) ⊗̂ Cliff(1)`: from the
separability idempotent alone, with the dimensions `2` and `4` read off. -/
theorem finiteDimensional_cliffOne :
    FiniteDimensional ℂ cliffOneOrder.carrier ∧
      FiniteDimensional ℂ (cliffOneOrder.gradedTensor cliffOneOrder).carrier ∧
      Module.finrank ℂ (cliffOneOrder.gradedTensor cliffOneOrder).carrier = 4 := by
  refine ⟨Algebra.IsMultifusion.finiteDimensional cliffOneOrder.isFermionicTopologicalOrder.1,
    Algebra.IsMultifusion.finiteDimensional
      (cliffOneOrder.gradedTensor cliffOneOrder).isFermionicTopologicalOrder.1, ?_⟩
  rw [finrank_gradedTensor,
    show Module.finrank ℂ cliffOneOrder.carrier = 2 from CliffOne.finrank_eq_two]

end MatrixTensorSanity
