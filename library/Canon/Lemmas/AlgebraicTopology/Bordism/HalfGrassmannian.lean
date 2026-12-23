import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable

/-!
# Half-dimensional planes and their stabilisation

The planes of dimension `m` in `ℝ^{m ⊕ m}` are the levels of a model of `BO`: each is extended by a
new direction of the first summand.  Their orthogonal complements, the summands exchanged, are again
such planes, and this exchange is compatible with the extension.

## Main definitions

* `HalfGrassmannian m`: the planes of dimension `m` in `ℝ^{m ⊕ m}`, as projections.
* `HalfGrassmannian.stab`: the extension by a new direction of the first summand.
* `HalfGrassmannian.compl`: the complement, the summands exchanged.
-/

open Matrix

noncomputable section

/-- The planes of dimension `m` in `ℝ^{m ⊕ m}`, as orthogonal projections. -/
abbrev HalfGrassmannian (m : ℕ) : Type :=
  grassmannian (Fin m ⊕ Fin m) m

namespace HalfGrassmannian

variable {m : ℕ}

/-- The last direction of each summand of `ℝ^{(m+1) ⊕ (m+1)}`, put apart. -/
def lastEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) ≃ (Fin m ⊕ Fin m) ⊕ (Fin 1 ⊕ Fin 1) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)

theorem snocSum_comp_lastEquiv_symm (v : Fin m ⊕ Fin m → ℝ) (s t : ℝ) :
    snocSum v s t ∘ (lastEquiv m).symm = Sum.elim v (Sum.elim (fun _ => s) fun _ => t) := by
  funext i
  rcases i with (i | i) | i | i
  · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
  · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
  · obtain rfl := Subsingleton.elim i 0
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  · obtain rfl := Subsingleton.elim i 0
    exact Fin.snoc_last (α := fun _ => ℝ) _ _

theorem exists_eq_snocSum (w : Fin (m + 1) ⊕ Fin (m + 1) → ℝ) : ∃ v s t, w = snocSum v s t :=
  ⟨fun i => w ((lastEquiv m).symm (.inl i)), w ((lastEquiv m).symm (.inr (.inl 0))),
    w ((lastEquiv m).symm (.inr (.inr 0))), (lastEquiv m).symm.surjective.injective_comp_right <| by
      simp only [snocSum_comp_lastEquiv_symm]
      funext i
      rcases i with i | i | i
      · rfl
      all_goals obtain rfl := Subsingleton.elim i 0; rfl⟩

/-- The projection `P` of `ℝ^{m ⊕ m}`, extended by the identity in the last direction of the first
summand and by zero in that of the second. -/
def stabMatrix (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
  (fromBlocks P 0 0 (fromBlocks 1 0 0 0)).submatrix (lastEquiv m) (lastEquiv m)

theorem stabMatrix_mulVec (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (v s t) :
    stabMatrix P *ᵥ snocSum v s t = snocSum (P *ᵥ v) s 0 := by
  rw [← (lastEquiv m).symm.surjective.injective_comp_right.eq_iff, stabMatrix,
    submatrix_mulVec_equiv, snocSum_comp_lastEquiv_symm, snocSum_comp_lastEquiv_symm,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

theorem stabMatrix_mem {P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hP : P ∈ grassmannian (Fin m ⊕ Fin m) m) :
    stabMatrix P ∈ grassmannian (Fin (m + 1) ⊕ Fin (m + 1)) (m + 1 : ℕ) := by
  obtain ⟨h₁, h₂, h₃⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · simp only [stabMatrix, transpose_submatrix, fromBlocks_transpose, h₁, transpose_zero,
      transpose_one]
  · simp only [stabMatrix, IsIdempotentElem, submatrix_mul_equiv, fromBlocks_multiply, h₂.eq,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  · refine (Equiv.sum_comp (lastEquiv m) fun i => fromBlocks P 0 0 (fromBlocks 1 0 0 0) i i).trans
      ?_
    have h₄ : ∑ i, P (.inl i) (.inl i) + ∑ i, P (.inr i) (.inr i) = ((m : ℤ) : ℝ) :=
      (Fintype.sum_sum_type _).symm.trans h₃
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, one_apply_eq,
      Matrix.zero_apply, h₄, Finset.univ_unique, Finset.sum_const, Finset.card_singleton]
    push_cast
    ring

/-- The plane `P ⊕ ℝ`, with the last direction of the first summand. -/
def stab (m : ℕ) : C(HalfGrassmannian m, HalfGrassmannian (m + 1)) :=
  ⟨fun P => ⟨stabMatrix P.1, stabMatrix_mem P.2⟩, ((continuous_subtype_val.matrix_fromBlocks
    continuous_const continuous_const continuous_const).matrix_submatrix _ _).subtype_mk _⟩

/-- The half-dimensional planes with their tautological bundles. -/
def tower : VirtualBundleTower.{0} 0 where
  X := HalfGrassmannian
  V _ := ⟨Subtype.val, continuous_subtype_val⟩
  mem m P := (add_zero (m : ℤ)).symm ▸ P.2
  f := stab
  compat _ P v s t := stabMatrix_mulVec P.1 v s t

/-- The orthogonal complement of a half-dimensional plane, with the summands of `ℝ^{m ⊕ m}`
exchanged. -/
def compl (m : ℕ) : C(HalfGrassmannian m, HalfGrassmannian m) :=
  ⟨fun P => ⟨tower.neg.V m P, by simpa using tower.neg.mem m P⟩,
    (tower.neg.V m).continuous.subtype_mk _⟩

theorem compl_stab (P : HalfGrassmannian m) : compl (m + 1) (stab m P) = stab m (compl m P) := by
  refine Subtype.ext (ext_iff_mulVec.2 fun w => ?_)
  obtain ⟨v, s, t, rfl⟩ := exists_eq_snocSum w
  exact (tower.neg.compat m P v s t).trans (stabMatrix_mulVec _ v s t).symm

theorem compl_compl (P : HalfGrassmannian m) : compl m (compl m P) = P := by
  refine Subtype.ext ?_
  change (1 - (1 - P.1).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)).submatrix
    (Equiv.sumComm _ _) (Equiv.sumComm _ _) = P.1
  ext i j
  simp [Matrix.sub_apply, one_apply, Sum.swap_leftInverse.injective.eq_iff]

end HalfGrassmannian
