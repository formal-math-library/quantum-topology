import Canon.Lemmas.BMW.SiteMatrix
import Canon.Lemmas.YangBaxter.Markov
import Canon.Lemmas.YangBaxter.PartialTraceBasis

/-!
# The operators of a Birman–Murakami–Wenzl braiding datum on tensor powers

For a braiding datum with index type `ι` over a field `F` and a vector space `V` with a basis
indexed by `ι`, the matrices of `Canon.Lemmas.BMW.SiteMatrix` define the braiding operator
`opX`, its inverse `opXinv` and the operator `opE` on `V ⊗ V`, and the charge operator `opμ` on
`V`. This file transports the matrix relations to relations between endomorphisms of `V ⊗ V`
and of `(V ⊗ V) ⊗ V`, in the form used by the site operators of `Canon.YangBaxter`, and
computes the partial traces of the three operators against the charge.
-/

open TensorProduct

namespace BMW

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ι F V)

/-- The operator on the tensor square of `V` with a given matrix in the basis `b ⊗ b`. -/
noncomputable def op₂ : Matrix (ι × ι) (ι × ι) F ≃ₐ[F] Module.End F (V ⊗[F] V) :=
  Matrix.toLinAlgEquiv (b.tensorProduct b)

/-- The operator on the tensor cube of `V` with a given matrix in the basis `(b ⊗ b) ⊗ b`. -/
noncomputable def op₃ : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F ≃ₐ[F]
    Module.End F ((V ⊗[F] V) ⊗[F] V) :=
  Matrix.toLinAlgEquiv ((b.tensorProduct b).tensorProduct b)

/-- The value of `op₂ b M` on a basis tensor. -/
theorem op₂_tmul (M : Matrix (ι × ι) (ι × ι) F) (y w : ι) :
    op₂ b M (b y ⊗ₜ[F] b w) = ∑ p, ∑ r, M (p, r) (y, w) • (b p ⊗ₜ[F] b r) := by
  have h := Matrix.toLinAlgEquiv_self (b.tensorProduct b) M (y, w)
  simp only [Module.Basis.tensorProduct_apply, Fintype.sum_prod_type] at h
  exact h

/-- The value of `op₃ b M` on a basis tensor. -/
theorem op₃_tmul (M : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F) (x y w : ι) :
    op₃ b M ((b x ⊗ₜ[F] b y) ⊗ₜ[F] b w) =
      ∑ p, ∑ r, ∑ s, M ((p, r), s) ((x, y), w) • ((b p ⊗ₜ[F] b r) ⊗ₜ[F] b s) := by
  have h := Matrix.toLinAlgEquiv_self ((b.tensorProduct b).tensorProduct b) M ((x, y), w)
  simp only [Module.Basis.tensorProduct_apply, Fintype.sum_prod_type] at h
  exact h

/-- An operator with matrix `M` acting on the first two of three tensor factors has the
matrix `matL M`. -/
theorem rTensor_op₂ (M : Matrix (ι × ι) (ι × ι) F) :
    LinearMap.rTensor V (op₂ b M) = op₃ b (Datum.matL M) := by
  refine ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨x, y⟩, w⟩ => ?_
  simp only [Module.Basis.tensorProduct_apply]
  rw [op₃_tmul, LinearMap.rTensor_tmul, op₂_tmul]
  simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', Datum.matL, Matrix.of_apply,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- An operator with matrix `M` acting on the last two of three tensor factors has the
matrix `matR M`. -/
theorem lTensorAssoc_op₂ (M : Matrix (ι × ι) (ι × ι) F) :
    YangBaxter.lTensorAssoc F V (op₂ b M) = op₃ b (Datum.matR M) := by
  refine ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨x, y⟩, w⟩ => ?_
  simp only [Module.Basis.tensorProduct_apply]
  rw [op₃_tmul, YangBaxter.lTensorAssoc]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  rw [op₂_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, map_smul,
    TensorProduct.assoc_symm_tmul, Datum.matR, Matrix.of_apply, ite_smul, zero_smul]
  symm
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
  · intro c _ hc
    simp only [if_neg hc, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

namespace Datum

variable (d : Datum F F ι)

/-- The braiding operator on the tensor square. -/
noncomputable def opX : Module.End F (V ⊗[F] V) := op₂ b d.matX

/-- The composite of the cap and the cup, as an operator on the tensor square. -/
noncomputable def opE : Module.End F (V ⊗[F] V) := op₂ b d.matE

/-- The inverse of the braiding operator. -/
noncomputable def opXinv : Module.End F (V ⊗[F] V) :=
  d.opX b - (d.q - d.q⁻¹) • 1 + (d.q - d.q⁻¹) • d.opE b

/-- The charge operator: the diagonal operator with entries `μ`. -/
noncomputable def opμ : Module.End F V := Matrix.toLin b b (Matrix.diagonal d.μ)

/-- The quadratic relation of the braiding operator. -/
theorem opX_mul_opX :
    d.opX b * d.opX b = 1 + (d.q - d.q⁻¹) • d.opX b - ((d.q - d.q⁻¹) * d.a⁻¹) • d.opE b := by
  simp only [opX, opE, ← map_mul, matX_mul_matX, map_sub, map_add, map_one, map_smul]

/-- The braiding operator absorbs into `E` on the left. -/
theorem opX_mul_opE : d.opX b * d.opE b = d.a⁻¹ • d.opE b := by
  simp only [opX, opE, ← map_mul, matX_mul_matE, map_smul]

/-- The braiding operator absorbs into `E` on the right. -/
theorem opE_mul_opX : d.opE b * d.opX b = d.a⁻¹ • d.opE b := by
  simp only [opX, opE, ← map_mul, matE_mul_matX, map_smul]

/-- The operator `opXinv` is a right inverse of the braiding operator. -/
theorem opX_mul_opXinv : d.opX b * d.opXinv b = 1 := by
  rw [opXinv, mul_add, mul_sub, opX_mul_opX, mul_smul_comm, mul_smul_comm, mul_one, opX_mul_opE,
    smul_smul]
  abel

/-- The operator `opXinv` is a left inverse of the braiding operator. -/
theorem opXinv_mul_opX : d.opXinv b * d.opX b = 1 := by
  rw [opXinv, add_mul, sub_mul, opX_mul_opX, smul_mul_assoc, smul_mul_assoc, one_mul, opE_mul_opX,
    smul_smul]
  abel

/-- The skein relation in the Dubrovnik form: `X - X⁻¹ = (q - q⁻¹) (1 - E)`. -/
theorem opX_sub_opXinv : d.opX b - d.opXinv b = (d.q - d.q⁻¹) • (1 - d.opE b) := by
  rw [opXinv, smul_sub]
  abel

/-- The braid relation for the braiding operator on three tensor factors. -/
theorem opX_braid :
    LinearMap.rTensor V (d.opX b) * YangBaxter.lTensorAssoc F V (d.opX b) *
        LinearMap.rTensor V (d.opX b) =
      YangBaxter.lTensorAssoc F V (d.opX b) * LinearMap.rTensor V (d.opX b) *
        YangBaxter.lTensorAssoc F V (d.opX b) := by
  simp only [opX, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matL_matX_braid]

/-- The relation `E₁ E₂ E₁ = E₁` on three tensor factors. -/
theorem opE_L_R_L :
    LinearMap.rTensor V (d.opE b) * YangBaxter.lTensorAssoc F V (d.opE b) *
        LinearMap.rTensor V (d.opE b) = LinearMap.rTensor V (d.opE b) := by
  simp only [opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_L_R_L]

/-- The relation `E₂ E₁ E₂ = E₂` on three tensor factors. -/
theorem opE_R_L_R :
    YangBaxter.lTensorAssoc F V (d.opE b) * LinearMap.rTensor V (d.opE b) *
        YangBaxter.lTensorAssoc F V (d.opE b) = YangBaxter.lTensorAssoc F V (d.opE b) := by
  simp only [opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_R_L_R]

/-- The relation `X₁ X₂ E₁ = E₂ E₁` on three tensor factors. -/
theorem opX_L_R_opE_L :
    LinearMap.rTensor V (d.opX b) * YangBaxter.lTensorAssoc F V (d.opX b) *
        LinearMap.rTensor V (d.opE b) =
      YangBaxter.lTensorAssoc F V (d.opE b) * LinearMap.rTensor V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matX_L_R_matE_L]

/-- The relation `X₂ X₁ E₂ = E₁ E₂` on three tensor factors. -/
theorem opX_R_L_opE_R :
    YangBaxter.lTensorAssoc F V (d.opX b) * LinearMap.rTensor V (d.opX b) *
        YangBaxter.lTensorAssoc F V (d.opE b) =
      LinearMap.rTensor V (d.opE b) * YangBaxter.lTensorAssoc F V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matX_R_L_matE_R]

/-- The relation `E₁ X₂ X₁ = E₁ E₂` on three tensor factors. -/
theorem opE_L_opX_R_L :
    LinearMap.rTensor V (d.opE b) * YangBaxter.lTensorAssoc F V (d.opX b) *
        LinearMap.rTensor V (d.opX b) =
      LinearMap.rTensor V (d.opE b) * YangBaxter.lTensorAssoc F V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_L_matX_R_L]

/-- The relation `E₂ X₁ X₂ = E₂ E₁` on three tensor factors. -/
theorem opE_R_opX_L_R :
    YangBaxter.lTensorAssoc F V (d.opE b) * LinearMap.rTensor V (d.opX b) *
        YangBaxter.lTensorAssoc F V (d.opX b) =
      YangBaxter.lTensorAssoc F V (d.opE b) * LinearMap.rTensor V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_R_matX_L_R]

/-- The relation `E₁ X₂ E₁ = a E₁` on three tensor factors. -/
theorem opE_L_opX_R_opE_L :
    LinearMap.rTensor V (d.opE b) * YangBaxter.lTensorAssoc F V (d.opX b) *
        LinearMap.rTensor V (d.opE b) = d.a • LinearMap.rTensor V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_L_matX_R_matE_L, map_smul]

/-- The relation `E₂ X₁ E₂ = a E₂` on three tensor factors. -/
theorem opE_R_opX_L_opE_R :
    YangBaxter.lTensorAssoc F V (d.opE b) * LinearMap.rTensor V (d.opX b) *
        YangBaxter.lTensorAssoc F V (d.opE b) = d.a • YangBaxter.lTensorAssoc F V (d.opE b) := by
  simp only [opX, opE, rTensor_op₂, lTensorAssoc_op₂, ← map_mul, matE_R_matX_L_matE_R, map_smul]

/-- The tensor square of the charge operator has a diagonal matrix. -/
theorem map_opμ_opμ : TensorProduct.map (d.opμ b) (d.opμ b) =
    op₂ b (Matrix.diagonal fun p : ι × ι => d.μ p.1 * d.μ p.2) := by
  rw [opμ, ← Matrix.toLin_kronecker, Matrix.diagonal_kronecker_diagonal]
  rfl

/-- The braiding operator commutes with the tensor square of the charge operator. -/
theorem opX_comp_map_opμ :
    d.opX b ∘ₗ TensorProduct.map (d.opμ b) (d.opμ b) =
      TensorProduct.map (d.opμ b) (d.opμ b) ∘ₗ d.opX b := by
  rw [map_opμ_opμ, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, opX, ← map_mul, ← map_mul,
    matX_mul_diagonal]

/-- The operator `E` commutes with the tensor square of the charge operator. -/
theorem opE_comp_map_opμ :
    d.opE b ∘ₗ TensorProduct.map (d.opμ b) (d.opμ b) =
      TensorProduct.map (d.opμ b) (d.opμ b) ∘ₗ d.opE b := by
  rw [map_opμ_opμ, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, opE, ← map_mul, ← map_mul,
    matE_mul_diagonal]

/-- The inverse braiding operator commutes with the tensor square of the charge operator. -/
theorem opXinv_comp_map_opμ :
    d.opXinv b ∘ₗ TensorProduct.map (d.opμ b) (d.opμ b) =
      TensorProduct.map (d.opμ b) (d.opμ b) ∘ₗ d.opXinv b := by
  rw [opXinv, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
    opX_comp_map_opμ, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_smul, opE_comp_map_opμ]
  rfl

/-- The trace of the charge operator is the loop value. -/
theorem trace_opμ : LinearMap.trace F V (d.opμ b) = d.loopValue := by
  rw [LinearMap.trace_eq_matrix_trace F b, opμ, LinearMap.toMatrix_toLin, Matrix.trace_diagonal,
    sum_μ]

/-- The matrix of the operator `op₂ b M` is `M`. -/
theorem toMatrix_op₂ (M : Matrix (ι × ι) (ι × ι) F) :
    LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) (op₂ b M) = M :=
  LinearMap.toMatrix_toLin _ _ M

/-- The charge operator on the second tensor factor has a diagonal matrix. -/
theorem lTensor_opμ : LinearMap.lTensor V (d.opμ b) =
    op₂ b (Matrix.diagonal fun p : ι × ι => d.μ p.2) := by
  have h : (LinearMap.id : V →ₗ[F] V) = Matrix.toLin b b 1 := (Matrix.toLin_one b).symm
  rw [LinearMap.lTensor, opμ, h, ← Matrix.toLin_kronecker, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul]
  rfl

variable [FiniteDimensional F V]

/-- The partial trace of the braiding against the charge is `a`. -/
theorem partialTraceRight_opX :
    YangBaxter.partialTraceRight F V V (d.opX b ∘ₗ LinearMap.lTensor V (d.opμ b)) =
      d.a • LinearMap.id := by
  apply (LinearMap.toMatrix b b).injective
  ext i i'
  rw [YangBaxter.toMatrix_partialTraceRight b b, lTensor_opμ, ← Module.End.mul_eq_comp, opX,
    ← map_mul, toMatrix_op₂]
  simp only [Matrix.mul_diagonal, matX, Matrix.of_apply, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact d.sum_X_mul_μ i i'

/-- The partial trace of `E` against the charge is the identity. -/
theorem partialTraceRight_opE :
    YangBaxter.partialTraceRight F V V (d.opE b ∘ₗ LinearMap.lTensor V (d.opμ b)) =
      LinearMap.id := by
  apply (LinearMap.toMatrix b b).injective
  ext i i'
  rw [YangBaxter.toMatrix_partialTraceRight b b, lTensor_opμ, ← Module.End.mul_eq_comp, opE,
    ← map_mul, toMatrix_op₂]
  simp only [Matrix.mul_diagonal, matE, Matrix.of_apply, LinearMap.toMatrix_id,
    Matrix.one_apply]
  exact d.sum_C_mul_D_mul_μ i i'

/-- The partial trace of the inverse braiding against the charge is `a⁻¹`. -/
theorem partialTraceRight_opXinv :
    YangBaxter.partialTraceRight F V V (d.opXinv b ∘ₗ LinearMap.lTensor V (d.opμ b)) =
      d.a⁻¹ • LinearMap.id := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rw [opXinv, LinearMap.add_comp, LinearMap.sub_comp, map_add, map_sub, partialTraceRight_opX,
    LinearMap.smul_comp, LinearMap.smul_comp, map_smul, map_smul, partialTraceRight_opE,
    Module.End.one_eq_id, LinearMap.id_comp, YangBaxter.partialTraceRight_lTensor, trace_opμ,
    loopValue, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  field_simp
  ring

end Datum

end BMW
