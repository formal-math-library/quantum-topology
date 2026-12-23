import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.TensorCoherence

namespace TensorCoherenceSanity

open CliffordAlgebra GradedTensorProduct FermionicTopologicalOrder
open scoped TensorProduct

/-- The grading of `Cliff(1)` by its even and odd parts. -/
abbrev 𝒞 : ZMod 2 → Submodule ℂ (CliffordAlgebra cliffOneForm) :=
  evenOdd cliffOneForm

/-- The odd generator `x` of `Cliff(1)`. -/
abbrev 𝔵 : CliffordAlgebra cliffOneForm :=
  ι cliffOneForm (1 : ℂ)

/-- `map (involute, involute)` changes the sign of `x ⊗ 1`: the left factor is mapped. -/
theorem map_involute_gen_tmul_one :
    map 𝒞 𝒞 𝒞 𝒞 involute involute (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
      (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) =
      -(𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) := by
  refine (map_tmul 𝒞 𝒞 𝒞 𝒞 _ _ _ _ _ _).trans ?_
  rw [involute_ι, map_one (involute : CliffordAlgebra cliffOneForm →ₐ[ℂ] CliffordAlgebra cliffOneForm), GradedTensorProduct.tmul,
    GradedTensorProduct.tmul, TensorProduct.neg_tmul, map_neg]

/-- `map (involute, involute)` is multiplicative for the Koszul product and fixes the even
`x ⊗ x`: on `(1 ⊗ x)(x ⊗ 1) = −x ⊗ x` it gives `−x ⊗ x` back (the two signs cancel). -/
theorem map_involute_koszul :
    map 𝒞 𝒞 𝒞 𝒞 involute involute (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
      (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
      (((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) * (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm))) =
      -(𝔵 ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) := by
  have e := tmul_coe_mul_coe_tmul 𝒞 𝒞 (1 : CliffordAlgebra cliffOneForm) (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1)
    (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1) (1 : CliffordAlgebra cliffOneForm)
  rw [e]
  simp only [one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul]
  rw [map_neg]
  congr 1
  refine (map_tmul 𝒞 𝒞 𝒞 𝒞 _ _ _ _ _ _).trans ?_
  rw [involute_ι, GradedTensorProduct.tmul, GradedTensorProduct.tmul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_neg]

/-- `congr (involute, involute)` fixes `x ⊗ x` (the two signs cancel) and changes the sign of
`1 ⊗ x` (the right factor is mapped). -/
theorem congr_involute_values :
    congr 𝒞 𝒞 𝒞 𝒞 involuteEquiv involuteEquiv (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
        (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) (𝔵 ᵍ⊗ₜ[ℂ] 𝔵) =
        (𝔵 ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) ∧
      congr 𝒞 𝒞 𝒞 𝒞 involuteEquiv involuteEquiv
        (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
        (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵) =
        -((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) := by
  refine ⟨(congr_tmul 𝒞 𝒞 𝒞 𝒞 _ _ _ _ _ _).trans ?_, (congr_tmul 𝒞 𝒞 𝒞 𝒞 _ _ _ _ _ _).trans ?_⟩
  · change involute 𝔵 ᵍ⊗ₜ[ℂ] involute 𝔵 = _
    rw [involute_ι, GradedTensorProduct.tmul, GradedTensorProduct.tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg]
  · change involute (1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] involute 𝔵 = _
    rw [map_one (involute : CliffordAlgebra cliffOneForm →ₐ[ℂ] CliffordAlgebra cliffOneForm), involute_ι, GradedTensorProduct.tmul,
      GradedTensorProduct.tmul, TensorProduct.tmul_neg, map_neg]

/-- `map_mem` at `Cliff(1)`: the image of `x ⊗ x` lies in degree `1 + 1`. -/
theorem map_mem_cliffOne :
    map 𝒞 𝒞 𝒞 𝒞 involute involute (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
      (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) (𝔵 ᵍ⊗ₜ[ℂ] 𝔵) ∈
      TenfoldWay.tensorGrading 𝒞 𝒞 (1 + 1) :=
  map_mem 𝒞 𝒞 𝒞 𝒞 _ _ _ _
    (tmul_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1) (ι_mem_evenOdd_one _ 1))

/-- `congr_mem` at `Cliff(1)`: the image of `x ⊗ 1` lies in degree `1`. -/
theorem congr_mem_cliffOne :
    congr 𝒞 𝒞 𝒞 𝒞 involuteEquiv involuteEquiv (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h)
      (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) ∈
      TenfoldWay.tensorGrading 𝒞 𝒞 1 :=
  congr_mem 𝒞 𝒞 𝒞 𝒞 _ _ _ _ (tmul_one_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1))

theorem symm_mem_cliffOne : (involuteEquiv (Q := cliffOneForm)).symm 𝔵 ∈ 𝒞 1 :=
  symm_mem 𝒞 𝒞 involuteEquiv (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h) 1 𝔵
    (ι_mem_evenOdd_one _ 1)

/-- `map_proj` at `Cliff(1)`: the odd part of `involute (1 + x)` is `involute x = −x`. -/
theorem map_proj_cliffOne :
    GradedAlgebra.proj 𝒞 1 (involute (1 + 𝔵)) = -𝔵 := by
  rw [← map_proj 𝒞 𝒞 involute (fun _ _ h => (involute_mem_evenOdd_iff _).mpr h), map_add,
    Algebra.SuperOpposite.proj_one_one,
    Algebra.SuperOpposite.proj_of_mem 𝒞 (ι_mem_evenOdd_one _ 1), if_pos rfl, zero_add,
    involute_ι]

/-- `assocLeft` is multiplicative for the Koszul products: `(1 ⊗ x)(x ⊗ 1) = −x ⊗ x` goes to
`−x ⊗ (x ⊗ 1)`. An unsigned product would give `+`. -/
theorem assocLeft_koszul :
    assocLeft 𝒞 𝒞 𝒞 (((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) * (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm))) =
      -(𝔵 ᵍ⊗ₜ[ℂ] (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) := by
  have e := tmul_coe_mul_coe_tmul 𝒞 𝒞 (1 : CliffordAlgebra cliffOneForm) (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1)
    (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1) (1 : CliffordAlgebra cliffOneForm)
  rw [e]
  simp only [one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul]
  rw [map_neg, assocLeft_tmul]

/-- In `(Cliff(1) ⊗̂ Cliff(1)) ⊗̂ Cliff(1)`: `(1 ⊗ x)((x ⊗ 1) ⊗ 1) = −(x ⊗ 1) ⊗ x`. -/
theorem koszul_left :
    (((1 : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] 𝔵 : TenfoldWay.tensorGrading 𝒞 𝒞 ᵍ⊗[ℂ] 𝒞) *
        ((𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm))) =
      -((𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] 𝔵 :
        TenfoldWay.tensorGrading 𝒞 𝒞 ᵍ⊗[ℂ] 𝒞) := by
  have e := tmul_coe_mul_coe_tmul (TenfoldWay.tensorGrading 𝒞 𝒞) 𝒞 (1 : 𝒞 ᵍ⊗[ℂ] 𝒞)
    (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1)
    (⟨_, tmul_one_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1)⟩ :
      TenfoldWay.tensorGrading 𝒞 𝒞 1) (1 : CliffordAlgebra cliffOneForm)
  rw [e]
  simp only [one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul]

/-- In `Cliff(1) ⊗̂ (Cliff(1) ⊗̂ Cliff(1))`: `(1 ⊗ (1 ⊗ x))(x ⊗ (1 ⊗ 1)) = −x ⊗ (1 ⊗ x)`. -/
theorem koszul_right :
    (((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) * (𝔵 ᵍ⊗ₜ[ℂ] (1 : 𝒞 ᵍ⊗[ℂ] 𝒞))) =
      -(𝔵 ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) := by
  have e := tmul_coe_mul_coe_tmul 𝒞 (TenfoldWay.tensorGrading 𝒞 𝒞) (1 : CliffordAlgebra cliffOneForm)
    (⟨_, one_tmul_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1)⟩ :
      TenfoldWay.tensorGrading 𝒞 𝒞 1)
    (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1) (1 : 𝒞 ᵍ⊗[ℂ] 𝒞)
  rw [e]
  simp only [one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul]

/-- `assocHom` on the product of `koszul_left`: `−x ⊗ (1 ⊗ x)`, the value that `koszul_right`
computes in the target. -/
theorem assocHom_koszul :
    assocHom 𝒞 𝒞 𝒞 (((1 : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] 𝔵 : TenfoldWay.tensorGrading 𝒞 𝒞 ᵍ⊗[ℂ] 𝒞) *
        ((𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm))) =
      (((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) * (𝔵 ᵍ⊗ₜ[ℂ] (1 : 𝒞 ᵍ⊗[ℂ] 𝒞))) := by
  rw [koszul_left, koszul_right, map_neg, assocHom_tmul]

/-- `assoc` on the product of `koszul_left`, against `koszul_right`: the associator respects the
Koszul products, with the sign `−1` on both sides. -/
theorem assoc_koszul :
    assoc 𝒞 𝒞 𝒞 (((1 : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] 𝔵 : TenfoldWay.tensorGrading 𝒞 𝒞 ᵍ⊗[ℂ] 𝒞) *
        ((𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm))) =
      -(𝔵 ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) := by
  rw [koszul_left, map_neg, assoc_tmul]

/-- `assocLeft_mul_comm` at `Cliff(1)`: `z = x ⊗ x` of degree `1 + 1`, `c = x` odd. -/
theorem assocLeft_mul_comm_cliffOne :
    assocLeft 𝒞 𝒞 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] 𝔵) *
        ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞)) =
      (-1 : ℤˣ) ^ ((1 : ZMod 2) * (1 + 1)) •
        (((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] ((1 : CliffordAlgebra cliffOneForm) ᵍ⊗ₜ[ℂ] 𝔵 : 𝒞 ᵍ⊗[ℂ] 𝒞) :
          𝒞 ᵍ⊗[ℂ] TenfoldWay.tensorGrading 𝒞 𝒞) * assocLeft 𝒞 𝒞 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] 𝔵)) :=
  assocLeft_mul_comm 𝒞 𝒞 𝒞
    (tmul_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1) (ι_mem_evenOdd_one _ 1))
    (ι_mem_evenOdd_one _ 1)

/-- `assoc_mem` at `Cliff(1)`: `(x ⊗ 1) ⊗ x` of degree `1 + 1` goes to degree `1 + 1`. -/
theorem assoc_mem_cliffOne :
    assoc 𝒞 𝒞 𝒞 ((𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm) : 𝒞 ᵍ⊗[ℂ] 𝒞) ᵍ⊗ₜ[ℂ] 𝔵) ∈
      TenfoldWay.tensorGrading 𝒞 (TenfoldWay.tensorGrading 𝒞 𝒞) (1 + 1) :=
  assoc_mem 𝒞 𝒞 𝒞 (tmul_mem_tensorGrading _ 𝒞
    (tmul_one_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1)) (ι_mem_evenOdd_one _ 1))

/-- `(2 ⊗ x)(1 ⊗ x) = 2 ⊗ x²` in `ℂ ⊗̂ Cliff(1)`, which the left unitor turns into `−2`. -/
theorem lid_koszul :
    lid 𝒞 (((ULift.up 2 : ULift.{0} ℂ) ᵍ⊗ₜ[ℂ] 𝔵 :
        TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) ᵍ⊗[ℂ] 𝒞) * ((1 : ULift.{0} ℂ) ᵍ⊗ₜ[ℂ] 𝔵)) =
      -((2 : ℂ) • (1 : CliffordAlgebra cliffOneForm)) := by
  rw [tmul_mul_one_tmul, lid_tmul, CliffOne.ι_one_mul_self_eq_neg_one, smul_neg]

/-- `(x ⊗ 2)(x ⊗ 1) = x² ⊗ 2` in `Cliff(1) ⊗̂ ℂ` (no sign: `2` is even), which the right unitor
turns into `−2`. -/
theorem rid_koszul :
    rid 𝒞 ((𝔵 ᵍ⊗ₜ[ℂ] (ULift.up 2 : ULift.{0} ℂ) :
        𝒞 ᵍ⊗[ℂ] TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ)) * (𝔵 ᵍ⊗ₜ[ℂ] (1 : ULift.{0} ℂ))) =
      -((2 : ℂ) • (1 : CliffordAlgebra cliffOneForm)) := by
  have h2 : (ULift.up 2 : ULift.{0} ℂ) ∈ TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) 0 := by
    rw [TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  have e := tmul_coe_mul_coe_tmul 𝒞 (TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ)) 𝔵
    (⟨_, h2⟩ : TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) 0) (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : 𝒞 1)
    (1 : ULift.{0} ℂ)
  rw [e]
  simp only [uzpow_zero, one_smul, mul_one]
  rw [rid_tmul, CliffOne.ι_one_mul_self_eq_neg_one, smul_neg]

/-- `lid_mem` at `Cliff(1)`: `2 ⊗ x`, of degree `0 + 1`, goes to an odd element. -/
theorem lid_mem_cliffOne :
    lid 𝒞 ((ULift.up 2 : ULift.{0} ℂ) ᵍ⊗ₜ[ℂ] 𝔵 :
      TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) ᵍ⊗[ℂ] 𝒞) ∈ 𝒞 (0 + 1) :=
  lid_mem 𝒞 (tmul_mem_tensorGrading (TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ)) 𝒞
    (by rw [TenfoldWay.pureEvenGrading, if_pos rfl]; exact Submodule.mem_top :
      (ULift.up 2 : ULift.{0} ℂ) ∈ TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) 0)
    (ι_mem_evenOdd_one _ 1))

/-- `rid_mem` at `Cliff(1)`: `x ⊗ 2`, of degree `1 + 0`, goes to an odd element. -/
theorem rid_mem_cliffOne :
    rid 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] (ULift.up 2 : ULift.{0} ℂ) :
      𝒞 ᵍ⊗[ℂ] TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ)) ∈ 𝒞 (1 + 0) :=
  rid_mem 𝒞 (tmul_mem_tensorGrading 𝒞 (TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ))
    (ι_mem_evenOdd_one _ 1)
    (by rw [TenfoldWay.pureEvenGrading, if_pos rfl]; exact Submodule.mem_top :
      (ULift.up 2 : ULift.{0} ℂ) ∈ TenfoldWay.pureEvenGrading ℂ (ULift.{0} ℂ) 0))

/-- `comm_mem` at `Cliff(1)`: the braiding of `x ⊗ 1` has degree `1`. -/
theorem comm_mem_cliffOne :
    comm 𝒞 𝒞 (𝔵 ᵍ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) ∈ TenfoldWay.tensorGrading 𝒞 𝒞 1 :=
  comm_mem 𝒞 𝒞 (tmul_one_mem_tensorGrading 𝒞 𝒞 (ι_mem_evenOdd_one _ 1))

theorem parityAlgHom_one_add_gen :
    Algebra.parityAlgHom (evenOdd cliffOneForm) (1 + 𝔵) = 1 - 𝔵 ∧
      involute (1 + 𝔵) = (1 - 𝔵 : CliffordAlgebra cliffOneForm) := by
  refine ⟨?_, ?_⟩
  · rw [map_add, map_one, Algebra.parityAlgHom_of_mem _ (ι_mem_evenOdd_one _ 1),
      if_neg (by decide), sub_eq_add_neg]
  · rw [map_add, map_one (involute : CliffordAlgebra cliffOneForm →ₐ[ℂ] CliffordAlgebra cliffOneForm), involute_ι, sub_eq_add_neg]

/-- `parityInvolution_mul` at `Cliff(1)`: `σ(x · x) = σ(x) σ(x)`, both `−1`. -/
theorem parityInvolution_gen_mul_gen :
    LinearMap.parityInvolution (evenOdd cliffOneForm) (𝔵 * 𝔵) =
      LinearMap.parityInvolution (evenOdd cliffOneForm) 𝔵 *
        LinearMap.parityInvolution (evenOdd cliffOneForm) 𝔵 :=
  Algebra.parityInvolution_mul _ _ _

/-- `E₀₁` is odd in `Mat_{1|1}(ℂ)` (parity vector `(0, 1)`, `ℂ` purely even). -/
theorem single_zero_one_mem_parityGrading_one :
    Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1 := by
  intro i j
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [show (1 : ZMod 2) + ![(0 : ZMod 2), 1] 0 + ![(0 : ZMod 2), 1] 1 = 0 by decide,
      TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  · convert Submodule.zero_mem _
    exact Matrix.single_apply_of_ne _ _ _ _ _
      (fun h' : (0 : Fin 2) = i ∧ (1 : Fin 2) = j => h ⟨h'.1.symm, h'.2.symm⟩)

/-- `E₀₁` is not even in `Mat_{1|1}(ℂ)`: its entry `1` would lie in the odd part `0` of `ℂ`. A
reading that ignores the parity vector (all of `Mat₂(ℂ)` even) fails here. -/
theorem single_zero_one_not_mem_parityGrading_zero :
    Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∉
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 0 := by
  intro h
  have h01 := h 0 1
  rw [Matrix.single_apply_same,
    show (0 : ZMod 2) + ![(0 : ZMod 2), 1] 0 + ![(0 : ZMod 2), 1] 1 = 1 by decide,
    TenfoldWay.pureEvenGrading, if_neg (by decide), Submodule.mem_bot] at h01
  exact one_ne_zero h01

/-- The grading is multiplicative at `Mat_{1|1}(ℂ)`: `E₀₁ E₁₀ = E₀₀` is even (`1 + 1 = 0`). -/
theorem single_mul_single_mem_parityGrading_zero :
    Matrix.single (0 : Fin 2) 1 (1 : ℂ) * Matrix.single (1 : Fin 2) 0 (1 : ℂ) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 0 := by
  have h10 : Matrix.single (1 : Fin 2) 0 (1 : ℂ) ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1 := by
    intro i j
    by_cases h : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [show (1 : ZMod 2) + ![(0 : ZMod 2), 1] 1 + ![(0 : ZMod 2), 1] 0 = 0 by decide,
        TenfoldWay.pureEvenGrading, if_pos rfl]
      exact Submodule.mem_top
    · convert Submodule.zero_mem _
      exact Matrix.single_apply_of_ne _ _ _ _ _
        (fun h' : (1 : Fin 2) = i ∧ (0 : Fin 2) = j => h ⟨h'.1.symm, h'.2.symm⟩)
  have h := SetLike.GradedMul.mul_mem single_zero_one_mem_parityGrading_one h10
  rwa [show (1 + 1 : ZMod 2) = 0 by decide] at h

/-- The odd projection of `1 + E₀₁` in `Mat_{1|1}(ℂ)` is `E₀₁`: computed by `parityProj` and, for
the `GradedAlgebra` instance, by `proj_parityGrading`. -/
theorem proj_one_add_single :
    GradedAlgebra.proj (Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1]) 1
        (1 + Matrix.single (0 : Fin 2) 1 (1 : ℂ)) = Matrix.single (0 : Fin 2) 1 (1 : ℂ) := by
  have hpe : ∀ (c : ZMod 2) (x : ℂ),
      GradedAlgebra.proj (TenfoldWay.pureEvenGrading ℂ ℂ) c x = if c = 0 then x else 0 :=
    fun c x => Algebra.SuperOpposite.proj_of_mem _
      (by rw [TenfoldWay.pureEvenGrading, if_pos rfl]; exact Submodule.mem_top)
  rw [Matrix.proj_parityGrading]
  ext i j
  change GradedAlgebra.proj (TenfoldWay.pureEvenGrading ℂ ℂ) (1 + ![0, 1] i + ![0, 1] j)
    ((1 + Matrix.single (0 : Fin 2) 1 (1 : ℂ)) i j) = _
  rw [hpe]
  fin_cases i <;> fin_cases j <;> simp
  all_goals decide

/-- The even projection of `1 + E₀₁` is `1`. -/
theorem parityProj_zero_one_add_single :
    Matrix.parityProj (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 0
        (1 + Matrix.single (0 : Fin 2) 1 (1 : ℂ)) = 1 := by
  have hpe : ∀ (c : ZMod 2) (x : ℂ),
      GradedAlgebra.proj (TenfoldWay.pureEvenGrading ℂ ℂ) c x = if c = 0 then x else 0 :=
    fun c x => Algebra.SuperOpposite.proj_of_mem _
      (by rw [TenfoldWay.pureEvenGrading, if_pos rfl]; exact Submodule.mem_top)
  ext i j
  change GradedAlgebra.proj (TenfoldWay.pureEvenGrading ℂ ℂ) (0 + ![0, 1] i + ![0, 1] j)
    ((1 + Matrix.single (0 : Fin 2) 1 (1 : ℂ)) i j) = _
  rw [hpe]
  fin_cases i <;> fin_cases j <;> simp
  decide

/-- `twistDiag x = diag(x, −x)` for the parity vector `(0, 1)`: the odd index twists. -/
theorem twistDiag_gen :
    Matrix.twistDiag (evenOdd cliffOneForm) ![0, 1] 𝔵 =
      Matrix.diagonal ![𝔵, -𝔵] := by
  rw [Matrix.twistDiag_of_mem _ _ (ι_mem_evenOdd_one _ 1)]
  congr 1
  ext p
  fin_cases p
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact if_neg (by decide)

/-- `E₀₁ ⊗ x ↦ −x E₀₁`: the sign from the odd index `1` (an untwisted map `E ⊗ a ↦ a E` gives
`+x E₀₁`). -/
theorem ofGradedTensor_single_tmul_gen :
    Matrix.ofGradedTensor (evenOdd cliffOneForm) ![0, 1]
      (Matrix.single (0 : Fin 2) 1 (1 : ℂ) ᵍ⊗ₜ[ℂ] 𝔵) = Matrix.single (0 : Fin 2) 1 (-𝔵) := by
  rw [Matrix.ofGradedTensor_tmul, twistDiag_gen]
  ext p q
  rw [Matrix.mul_diagonal]
  fin_cases p <;> fin_cases q <;> simp

/-- `mapMatrix_mul_twistDiag` at `E₀₁` (odd) and `x` (odd): the sign is `(−1)^{1·1} = −1`. -/
theorem mapMatrix_mul_twistDiag_cliffOne :
    (Algebra.ofId ℂ (CliffordAlgebra cliffOneForm)).mapMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) *
        Matrix.twistDiag (evenOdd cliffOneForm) ![0, 1] 𝔵 =
      (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) • (Matrix.twistDiag (evenOdd cliffOneForm) ![0, 1] 𝔵 *
        (Algebra.ofId ℂ (CliffordAlgebra cliffOneForm)).mapMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) :=
  Matrix.mapMatrix_mul_twistDiag (evenOdd cliffOneForm) ![0, 1]
    (⟨_, single_zero_one_mem_parityGrading_one⟩ :
      Matrix.parityGrading (TenfoldWay.pureEvenGrading ℂ ℂ) ![0, 1] 1)
    (⟨𝔵, ι_mem_evenOdd_one _ 1⟩ : evenOdd cliffOneForm 1)

theorem exists_gradedTensor_congr_cliffOne :
    ∃ e : (cliffOneOrder.gradedTensor cliffOneOrder).carrier ≃ₐ[ℂ]
        (cliffOneOrder.gradedTensor cliffOneOrder).carrier,
      ∀ i, ∀ z ∈ (cliffOneOrder.gradedTensor cliffOneOrder).grading i,
        e z ∈ (cliffOneOrder.gradedTensor cliffOneOrder).grading i :=
  exists_gradedTensor_congr (A := cliffOneOrder) (A' := cliffOneOrder) (B := cliffOneOrder)
    (B' := cliffOneOrder) involuteEquiv involuteEquiv
    (fun _ _ h => (involute_mem_evenOdd_iff cliffOneForm).mpr h)
    (fun _ _ h => (involute_mem_evenOdd_iff cliffOneForm).mpr h)

/-- Associativity at `Cliff(1)`. -/
theorem exists_gradedTensor_assoc_cliffOne :
    ∃ e : ((cliffOneOrder.gradedTensor cliffOneOrder).gradedTensor cliffOneOrder).carrier ≃ₐ[ℂ]
        (cliffOneOrder.gradedTensor (cliffOneOrder.gradedTensor cliffOneOrder)).carrier,
      ∀ i, ∀ z ∈ ((cliffOneOrder.gradedTensor cliffOneOrder).gradedTensor cliffOneOrder).grading i,
        e z ∈ (cliffOneOrder.gradedTensor (cliffOneOrder.gradedTensor cliffOneOrder)).grading i :=
  exists_gradedTensor_assoc _ _ _

/-- Commutativity at `Cliff(1)` and `Cliff(1) ⊗̂ Cliff(1)`. -/
theorem exists_gradedTensor_comm_cliffOne :
    ∃ e : (cliffOneOrder.gradedTensor (cliffOneOrder.gradedTensor cliffOneOrder)).carrier ≃ₐ[ℂ]
        ((cliffOneOrder.gradedTensor cliffOneOrder).gradedTensor cliffOneOrder).carrier,
      ∀ i, ∀ z ∈ (cliffOneOrder.gradedTensor (cliffOneOrder.gradedTensor cliffOneOrder)).grading i,
        e z ∈ ((cliffOneOrder.gradedTensor cliffOneOrder).gradedTensor cliffOneOrder).grading i :=
  exists_gradedTensor_comm _ _

/-- The left unit at `Cliff(1)`. -/
theorem exists_unitOrder_gradedTensor_cliffOne :
    ∃ e : ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder).carrier ≃ₐ[ℂ] cliffOneOrder.carrier,
      ∀ i, ∀ z ∈ ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder).grading i,
        e z ∈ cliffOneOrder.grading i :=
  exists_unitOrder_gradedTensor _

/-- The right unit at `Cliff(1)`. -/
theorem exists_gradedTensor_unitOrder_cliffOne :
    ∃ e : (cliffOneOrder.gradedTensor (unitOrder.{0, 0} ℂ)).carrier ≃ₐ[ℂ] cliffOneOrder.carrier,
      ∀ i, ∀ z ∈ (cliffOneOrder.gradedTensor (unitOrder.{0, 0} ℂ)).grading i,
        e z ∈ cliffOneOrder.grading i :=
  exists_gradedTensor_unitOrder _

theorem cliffOne_isSuperBrauerEquivalent_self :
    cliffOneOrder.IsSuperBrauerEquivalent cliffOneOrder :=
  IsSuperBrauerEquivalent.of_algEquiv involuteEquiv
    (fun _ _ h => (involute_mem_evenOdd_iff cliffOneForm).mpr h)

/-- `IsSuperBrauerEquivalent.refl` at `Cliff(1) ⊗̂ Cliff(1)`. -/
theorem cliffOne_gradedTensor_refl :
    (cliffOneOrder.gradedTensor cliffOneOrder).IsSuperBrauerEquivalent
      (cliffOneOrder.gradedTensor cliffOneOrder) :=
  IsSuperBrauerEquivalent.refl _

/-- `IsSuperBrauerEquivalent.symmetric` at `Cliff(1)`: `Cliff(1) ∼ ℂ ⊗̂ Cliff(1)`, from the
left unitor's equivalence the other way round. -/
theorem cliffOne_isSuperBrauerEquivalent_unitOrder_gradedTensor :
    cliffOneOrder.IsSuperBrauerEquivalent ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder) :=
  (isSuperBrauerEquivalent_unitOrder_gradedTensor _).symmetric

/-- `isSuperBrauerEquivalent_iff` at `Cliff(1)`: the equivalence `Cliff(1) ∼ ℂ ⊗̂ Cliff(1)` read
through the parity gradings. -/
theorem cliffOne_isSuperBrauerEquivalent_iff_parity :
    ∃ (n m : ℕ) (ε : Fin n → ZMod 2) (δ : Fin m → ZMod 2)
      (e : Matrix (Fin n) (Fin n) cliffOneOrder.carrier ≃ₐ[ℂ]
        Matrix (Fin m) (Fin m) ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder).carrier),
      n ≠ 0 ∧ m ≠ 0 ∧ ∀ d, ∀ M ∈ Matrix.parityGrading cliffOneOrder.grading ε d,
        e M ∈ Matrix.parityGrading ((unitOrder.{0, 0} ℂ).gradedTensor cliffOneOrder).grading δ d :=
  isSuperBrauerEquivalent_iff.mp cliffOne_isSuperBrauerEquivalent_unitOrder_gradedTensor

end TensorCoherenceSanity
