import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode

noncomputable section

namespace ToricCodeAgreement

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]

/-- The printed first equation of eq. (17), `T σ^α_j T⁻¹ = -σ^α_j`, for a conjugate-linear unitary
`T` of the extended space, with `σ^α_j` read as `σ̃^α_j = i b^α_j c_j` and `T⁻¹` the inverse map:
`T (σ̃^α_j (T⁻¹ ψ)) = -σ̃^α_j ψ` for all `j`, `α` and `ψ`.
It is stated as a `Prop` on a Majorana spin representation `S` and a conjugate-linear isometric
equivalence `T` of `EuclideanSpace ℂ κ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.3, unnumbered (eq. 17), p. 14. -/
def PrintedPauliLaw (S : MajoranaSpinRep J κ)
    (T : EuclideanSpace ℂ κ ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ κ) : Prop :=
  ∀ (j : J) (α : Fin 3) (ψ : EuclideanSpace ℂ κ),
    T (Matrix.toEuclideanLin (S.pauli j α) (T.symm ψ)) = -Matrix.toEuclideanLin (S.pauli j α) ψ

variable {S : MajoranaSpinRep J κ}

/-- For any conjugate-linear unitary `T`, the printed law `T σ̃ T⁻¹ = -σ̃` is the same as
`T σ̃ = -σ̃ T`, applied to every vector. -/
theorem printedPauliLaw_iff (T : EuclideanSpace ℂ κ ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ κ) :
    PrintedPauliLaw S T ↔ ∀ (j : J) (α : Fin 3) (ψ : EuclideanSpace ℂ κ),
      T (Matrix.toEuclideanLin (S.pauli j α) ψ) = -Matrix.toEuclideanLin (S.pauli j α) (T ψ) := by
  constructor
  · intro h j α ψ
    have h' := h j α (T ψ)
    rwa [LinearIsometryEquiv.symm_apply_apply] at h'
  · intro h j α ψ
    rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- A time reversal anticommutes with the spin operators `σ̃^α_j = i b^α_j c_j`, written out as
the matrix `i • b^α_j * c_j`: `T ((i b^α_j c_j) ψ) = -(i b^α_j c_j) (T ψ)`. This is the first
equation of eq. (17), derived from the laws `T b = b T`, `T c = c T` and the conjugate-linearity
of `T`. -/
theorem timeReversal_map_pauli (T : S.TimeReversal) (j : J) (α : Fin 3)
    (ψ : EuclideanSpace ℂ κ) :
    T.op (Matrix.toEuclideanLin (Complex.I • S.b j α * S.c j) ψ) =
      -Matrix.toEuclideanLin (Complex.I • S.b j α * S.c j) (T.op ψ) := by
  simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, LinearIsometryEquiv.map_smulₛₗ, T.map_b, T.map_c, Complex.conj_I,
    neg_smul]

/-- The same anticommutation stated with the module's spin operator `MajoranaSpinRep.pauli`:
`T (σ̃^α_j ψ) = -σ̃^α_j (T ψ)`. -/
theorem timeReversal_map_pauli' (T : S.TimeReversal) (j : J) (α : Fin 3)
    (ψ : EuclideanSpace ℂ κ) :
    T.op (Matrix.toEuclideanLin (S.pauli j α) ψ) =
      -Matrix.toEuclideanLin (S.pauli j α) (T.op ψ) := by
  have h := timeReversal_map_pauli T j α ψ
  rwa [smul_mul_assoc] at h

/-- Every time reversal satisfies the printed first equation of eq. (17),
`T σ̃^α_j T⁻¹ = -σ̃^α_j`. -/
theorem timeReversal_printedPauliLaw (T : S.TimeReversal) : PrintedPauliLaw S T.op :=
  (printedPauliLaw_iff T.op).2 (timeReversal_map_pauli' T)

/-- A time reversal commutes with the gauge operator `D_j = b^x_j b^y_j b^z_j c_j`:
`T (D_j ψ) = D_j (T ψ)`. -/
theorem timeReversal_map_gaugeOperator (T : S.TimeReversal) (j : J) (ψ : EuclideanSpace ℂ κ) :
    T.op (Matrix.toEuclideanLin (S.gaugeOperator j) ψ) =
      Matrix.toEuclideanLin (S.gaugeOperator j) (T.op ψ) := by
  simp only [MajoranaSpinRep.gaugeOperator, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    T.map_b, T.map_c]

/-- A time reversal maps the physical subspace `{ξ : D_j ξ = ξ for all j}` into itself, so it
restricts to the physical subspace. -/
theorem timeReversal_mem_physicalSubspace (T : S.TimeReversal) {ψ : EuclideanSpace ℂ κ}
    (hψ : WithLp.ofLp ψ ∈ S.physicalSubspace) :
    WithLp.ofLp (T.op ψ) ∈ S.physicalSubspace := by
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf,
    Module.End.mem_eigenspace_iff, one_smul] at hψ ⊢
  intro j
  have h : Matrix.toEuclideanLin (S.gaugeOperator j) ψ = ψ :=
    WithLp.ofLp_injective 2 (hψ j)
  change WithLp.ofLp (Matrix.toEuclideanLin (S.gaugeOperator j) (T.op ψ)) = WithLp.ofLp (T.op ψ)
  rw [← timeReversal_map_gaugeOperator, h]

end ToricCodeAgreement

end
