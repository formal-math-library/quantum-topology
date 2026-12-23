import Canon.AlgebraicTopology.KTheory.BottMap

open Matrix Complex
open scoped commutatorElement Real

noncomputable section

namespace Bott

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The swap `γ(z', z'') = (z'', z')` of the two summands of `V₂ = V ⊕ V`. -/
def swap : unitaryGroup (ι ⊕ ι) ℂ :=
  ⟨fromBlocks 0 1 1 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [fromBlocks_one]⟩

/-- The basepoint of `BU` goes to the constant loop: `β(1)(θ) = [1, ν(θ)] = 1`. -/
theorem bottMap_one : bottMap ι ((1 : unitaryGroup (ι ⊕ ι) ℂ) : BUStage ι) = Path.refl 1 := by
  rw [bottMap_mk]
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show ((⁅(1 : unitaryGroup (ι ⊕ ι) ℂ), nu ι (π * t)⁆ : unitaryGroup (ι ⊕ ι) ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 1
  simp only [commutatorElement_one_left, OneMemClass.coe_one]

/-- On the swap `γ` of the summands,
`β(γ)(t) = γ ν(πt) γ⁻¹ ν(−πt) = diag(e^{−2πit}, e^{2πit})`, a loop winding once around the
maximal torus. -/
theorem bottMap_swap (t : unitInterval) :
    ((bottMap ι (swap ι : BUStage ι) t : specialUnitaryGroup (ι ⊕ ι) ℂ) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) =
      diagonal (Sum.elim (fun _ => exp ((-(2 * π * t) : ℝ) * I))
        (fun _ => exp ((2 * π * t : ℝ) * I))) := by
  have hs (x : ℝ) : star (exp (x * I)) = exp ((-x : ℝ) * I) := by
    rw [Complex.star_def, ← exp_conj]; congr 1
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, ofReal_neg, neg_mul]
  rw [bottMap_mk]
  show (swap ι : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * nu ι (π * t) *
    star (swap ι : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * star (nu ι (π * t) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = _
  simp only [swap, nu, ← fromBlocks_diagonal, star_eq_conjTranspose, fromBlocks_conjTranspose,
    diagonal_conjTranspose, conjTranspose_zero, conjTranspose_one, fromBlocks_multiply, zero_mul,
    mul_zero, one_mul, mul_one, add_zero, zero_add, diagonal_mul_diagonal]
  congr 2 <;> funext i <;> simp only [Pi.star_apply, hs, ← exp_add] <;> congr 1 <;>
    (push_cast; ring)

/-- Non-instance: the swap of the summands is not in `U(V) × U(V)` (for `V ≠ 0`). -/
theorem swap_not_mem_blockSubgroup [Nonempty ι] : swap ι ∉ blockSubgroup ι := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrArg
    (fun M : unitaryGroup (ι ⊕ ι) ℂ => (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (.inl i) (.inr i))
    (Subgroup.mem_centralizer_singleton_iff.1 h)
  simp only [swap, grading, Submonoid.mk_mul_mk, mul_diagonal, fromBlocks_apply₁₂, one_apply_eq,
    Sum.elim_inr, Pi.neg_apply, Pi.one_apply, mul_neg, mul_one, diagonal_mul, Sum.elim_inl] at this
  norm_num at this

/-- The `BU` product of the basepoint with itself is the basepoint. -/
theorem stageMul_one :
    stageMul ι (((1 : unitaryGroup (ι ⊕ ι) ℂ) : BUStage ι), ((1 : unitaryGroup (ι ⊕ ι) ℂ) :
      BUStage ι)) = ((1 : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) : BUStage (ι ⊕ ι)) := by
  change ((stageMul ι).comp ⟨Prod.map QuotientGroup.mk QuotientGroup.mk, by fun_prop⟩) (1, 1) = _
  rw [stageMul]
  exact (DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) (1, 1)).trans
    (congrArg QuotientGroup.mk (map_one (blockSum ι)))

/-- Non-instance: `∗ · [γ] ≠ ∗` in `BUStage (ι ⊕ ι)`: the product sees its second factor, and the
shuffle puts `T₂(V ⊕ 0)` in the first half of `V₂ ⊕ V₂` (without it the product would be `∗`). -/
theorem stageMul_swap_ne_one [Nonempty ι] :
    stageMul ι (((1 : unitaryGroup (ι ⊕ ι) ℂ) : BUStage ι), (swap ι : BUStage ι)) ≠
      ((1 : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) : BUStage (ι ⊕ ι)) := by
  have hmk : stageMul ι (((1 : unitaryGroup (ι ⊕ ι) ℂ) : BUStage ι), (swap ι : BUStage ι)) =
      ((blockSum ι (1, swap ι) : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) : BUStage (ι ⊕ ι)) := by
    change ((stageMul ι).comp ⟨Prod.map QuotientGroup.mk QuotientGroup.mk, by fun_prop⟩)
      (1, swap ι) = _
    rw [stageMul]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) (1, swap ι)
  rw [hmk]
  intro h
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, blockSubgroup,
    Subgroup.mem_centralizer_singleton_iff] at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrArg (fun M : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ =>
    (M : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) (.inl (.inr i)) (.inr (.inr i))) h
  simp only [blockSum, reindex_apply, Equiv.sumSumSumComm_symm, swap, MonoidHom.coe_mk,
    OneHom.coe_mk, OneMemClass.coe_one, grading, Submonoid.mk_mul_mk, mul_diagonal, submatrix_apply,
    Equiv.sumSumSumComm_apply, Equiv.sumComm_apply, Function.comp_apply,
    Equiv.sumAssoc_symm_apply_inl, Sum.map_inl, Equiv.sumAssoc_apply_inl_inr, Sum.map_inr,
    Sum.swap_inl, Equiv.sumAssoc_symm_apply_inr_inr, id_eq, Equiv.sumAssoc_apply_inr,
    fromBlocks_apply₂₂, fromBlocks_apply₁₂, one_apply_eq, Sum.elim_inr, Pi.neg_apply, Pi.one_apply,
    mul_neg, mul_one, diagonal_mul, Sum.elim_inl] at this
  norm_num at this

/-- The product of loops is pointwise, in the stated order: `(ω₁ ω₂)(t) = ω₁(t) ω₂(t)` as
matrices. -/
theorem loopMul_apply (γ₁ γ₂ : Path (1 : specialUnitaryGroup (ι ⊕ ι) ℂ) 1) (t : unitInterval) :
    ((loopMul ι (γ₁, γ₂) t : specialUnitaryGroup (ι ⊕ ι) ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) =
      (γ₁ t : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * (γ₂ t : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  simp only [loopMul, ContinuousMap.coe_mk, Path.cast_coe, Path.mul_apply, Submonoid.coe_mul]

/-- The constant loop is a strict left unit, `1 · ω = ω` (false for loop concatenation). -/
theorem loopMul_refl_left (γ : Path (1 : specialUnitaryGroup (ι ⊕ ι) ℂ) 1) :
    loopMul ι (Path.refl 1, γ) = γ :=
  Path.ext (funext fun t => by
    simp only [loopMul, ContinuousMap.coe_mk, Path.cast_coe, Path.mul_apply, Path.refl_apply,
      one_mul])

section Stabilisation

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- Characterisation: `β` commutes with stabilisation, `β_{V ⊕ W} ∘ i = Ω(i) ∘ β_V` on
`U(V₂)/(U(V) × U(V))`, so the stages assemble to `β : BU → Ω SU` on the colimits. -/
theorem bottMap_stab :
    (bottMap (ι ⊕ κ)).comp (stageStab ι κ) = (loopStab ι κ).comp (bottMap ι) := by
  ext x : 1
  induction x using QuotientGroup.induction_on with | H T => ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stageStab_mk, bottMap_mk, bottMap_mk]
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show (⁅unitaryStab ι κ T, nu (ι ⊕ κ) (π * t)⁆ : unitaryGroup ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℂ).1 =
    (unitaryStab ι κ ⁅T, nu ι (π * t)⁆).1
  have hν : (nu (ι ⊕ κ) (π * t) : Matrix ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℂ) =
      reindex (Equiv.sumSumSumComm ι ι κ κ) (Equiv.sumSumSumComm ι ι κ κ)
        (fromBlocks (nu ι (π * t) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 (nu κ (π * t))) := by
    show diagonal _ = reindex _ _ (fromBlocks (diagonal _) 0 0 (diagonal _))
    rw [fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
    congr 1; funext x; rcases x with ((i | i) | (i | i)) <;> rfl
  have hκ := mem_unitaryGroup_iff.1 (nu κ (π * t)).2
  rw [star_eq_conjTranspose] at hκ
  show reindex _ _ (fromBlocks (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 1) * _ *
      star (reindex _ _ (fromBlocks (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 1)) * star _ =
    reindex _ _ (fromBlocks ((T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) *
      (nu ι (π * t) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * star (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) *
      star (nu ι (π * t) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)) 0 0 1)
  rw [hν]
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, add_zero,
    Matrix.zero_mul, Matrix.one_mul, zero_add, star_eq_conjTranspose, conjTranspose_submatrix,
    fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, Matrix.mul_one, hκ]

/-- Characterisation: the `BU` product commutes with stabilisation in both variables,
`(W₁ ⊕ W) ⊕ (W₂ ⊕ W) = (W₁ ⊕ W₂) ⊕ (W ⊕ W)` after reindexing `(V ⊕ W) ⊕ (V ⊕ W)` as
`(V ⊕ V) ⊕ (W ⊕ W)`, so the stages assemble to `BU × BU → BU`. -/
theorem stageMul_stab (x y : BUStage ι) :
    stageMul (ι ⊕ κ) (stageStab ι κ x, stageStab ι κ y) =
      stageReindex (Equiv.sumSumSumComm ι ι κ κ)
        (stageStab (ι ⊕ ι) (κ ⊕ κ) (stageMul ι (x, y))) := by
  induction x using QuotientGroup.induction_on with | H S => ?_
  induction y using QuotientGroup.induction_on with | H T => ?_
  have hmk₁ (T₁ T₂ : unitaryGroup (ι ⊕ ι) ℂ) : stageMul ι ((T₁ : BUStage ι), (T₂ : BUStage ι)) =
      ((blockSum ι (T₁, T₂) : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) : BUStage (ι ⊕ ι)) := by
    change ((stageMul ι).comp ⟨Prod.map QuotientGroup.mk QuotientGroup.mk, by fun_prop⟩)
      (T₁, T₂) = _
    rw [stageMul]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) (T₁, T₂)
  have hmk₂ (T₁ T₂ : unitaryGroup ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℂ) :
      stageMul (ι ⊕ κ) ((T₁ : BUStage (ι ⊕ κ)), (T₂ : BUStage (ι ⊕ κ))) =
        ((blockSum (ι ⊕ κ) (T₁, T₂) : unitaryGroup _ ℂ) : BUStage ((ι ⊕ κ) ⊕ (ι ⊕ κ))) := by
    change ((stageMul (ι ⊕ κ)).comp ⟨Prod.map QuotientGroup.mk QuotientGroup.mk, by fun_prop⟩)
      (T₁, T₂) = _
    rw [stageMul]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) (T₁, T₂)
  rw [stageStab_mk, stageStab_mk, hmk₂, hmk₁, stageStab_mk, stageReindex_mk]
  congr 1
  refine Subtype.ext ?_
  have hS₁ (A : unitaryGroup (ι ⊕ ι) ℂ) : (unitaryStab ι κ A).1 =
      reindex (Equiv.sumSumSumComm ι ι κ κ) (Equiv.sumSumSumComm ι ι κ κ)
        (fromBlocks A.1 0 0 1) := rfl
  have hS₂ (A : unitaryGroup ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℂ) : (unitaryStab (ι ⊕ ι) (κ ⊕ κ) A).1 =
      reindex (Equiv.sumSumSumComm (ι ⊕ ι) (ι ⊕ ι) (κ ⊕ κ) (κ ⊕ κ))
        (Equiv.sumSumSumComm (ι ⊕ ι) (ι ⊕ ι) (κ ⊕ κ) (κ ⊕ κ)) (fromBlocks A.1 0 0 1) := rfl
  have hB₁ (A B : unitaryGroup (ι ⊕ ι) ℂ) : (blockSum ι (A, B)).1 =
      reindex (Equiv.sumSumSumComm ι ι ι ι) (Equiv.sumSumSumComm ι ι ι ι)
        (fromBlocks A.1 0 0 B.1) := rfl
  have hB₂ (A B : unitaryGroup ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℂ) : (blockSum (ι ⊕ κ) (A, B)).1 =
      reindex (Equiv.sumSumSumComm (ι ⊕ κ) (ι ⊕ κ) (ι ⊕ κ) (ι ⊕ κ))
        (Equiv.sumSumSumComm (ι ⊕ κ) (ι ⊕ κ) (ι ⊕ κ) (ι ⊕ κ)) (fromBlocks A.1 0 0 B.1) := rfl
  have hR (A : unitaryGroup (((ι ⊕ ι) ⊕ (κ ⊕ κ)) ⊕ ((ι ⊕ ι) ⊕ (κ ⊕ κ))) ℂ) :
      (unitaryReindex (Equiv.sumSumSumComm ι ι κ κ) A).1 =
        reindex ((Equiv.sumSumSumComm ι ι κ κ).sumCongr (Equiv.sumSumSumComm ι ι κ κ))
          ((Equiv.sumSumSumComm ι ι κ κ).sumCongr (Equiv.sumSumSumComm ι ι κ κ)) A.1 := rfl
  rw [hB₂, hS₁, hS₁, hR, hS₂, hB₁]
  clear hB₂ hS₁ hR hS₂ hB₁
  ext i j
  rcases i with (((i | i) | (i | i)) | ((i | i) | (i | i))) <;>
    rcases j with (((j | j) | (j | j)) | ((j | j) | (j | j))) <;>
    simp only [reindex_apply, Equiv.sumSumSumComm, Equiv.sumComm_apply, Equiv.sumComm_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, submatrix_apply, Function.comp_apply, Sum.map_inl,
      Sum.map_inr,
      Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
      Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
      Equiv.sumAssoc_apply_inr, id_eq, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.swap_inl,
      Sum.swap_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

end Stabilisation

end Bott
