import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable

open CliffordAlgebra Matrix

noncomputable section

namespace SymmetryType.WideningSpinPullback

/-- `2` is invertible in `ℝ` (for `equivExterior`). -/
abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

/-- The form `∑ xᵢ²` of `Cliff⁺ₙ`. -/
abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (equivExterior (Qn n) (ι (Qn n) w)) = w := by
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι (Qn n) w)) = w
  rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

/-- `-1 ∈ Pin⁺ₙ` covers the identity of `Oₙ`. -/
theorem pinPlusCover_neg_one (n : ℕ) :
    pinPlusCover n ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ = 1 := by
  refine Subtype.ext ?_
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn n)
    (involute (-1 : CliffordAlgebra (Qn n)) * ι (Qn n) (Pi.single j 1) * -1)) i = _
  rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg, ιInv_ι, Pi.single_apply,
    OneMemClass.coe_one, one_apply]

/-- The declaration at the instance: `-1 ∈ Spin₂`, and for `H = ℤ`, `n = 2` and `ρ` trivial,
`(1, -1) ∈ SH̃₂`. Catalogue: qt-con-the-group-sh-n. -/
theorem ofAdd_one_neg_one_mem_spinPullback :
    (⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ : pinPlus 2) ∈ spinOfPinPlus 2 ∧
    (Multiplicative.ofAdd (1 : ℤ), (⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ : pinPlus 2)) ∈
      spinPullback (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) := by
  have hs : (⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ : pinPlus 2) ∈ spinOfPinPlus 2 :=
    Units.ext (show involute (-1 : CliffordAlgebra (Qn 2)) = -1 by rw [map_neg, map_one])
  exact ⟨hs, Subgroup.mem_inf.mpr ⟨(pinPlusCover_neg_one 2).symm, hs⟩⟩

/-- The dropped assumption fails at the instance: the trivial `ρ : ℤ → O₂` is not onto (`-1 ∈ O₂`
is missed). Catalogue: qt-con-the-group-sh-n. -/
theorem not_surjective_one :
    ¬ Function.Surjective (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) := by
  intro h
  obtain ⟨k, hk⟩ := h ⟨-1, by
    rw [mem_orthogonalGroup_iff]
    simp only [transpose_neg, transpose_one, mul_neg, mul_one, neg_neg]⟩
  have := congrArg (fun A : orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hk
  simp only [MonoidHom.one_apply, OneMemClass.coe_one, one_apply_eq, Matrix.neg_apply] at this
  norm_num at this

/-- The group of the instance is not compact (the source's `Hₙ` is a compact Lie group).
Catalogue: qt-con-the-group-sh-n. -/
theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  not_finite (Multiplicative ℤ)

end SymmetryType.WideningSpinPullback
