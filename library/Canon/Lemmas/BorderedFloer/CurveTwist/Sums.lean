/-
The twist of a sum of type D structures.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Cancel
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding

/-!
# Sums of type D structures

The twist of a finite sum of type D structures is the sum of the twists, and sums respect homotopy
equivalence.

## Main definitions

* `BorderedFloer.CurveTwist.sumTypeD`: the sum.

## Main results

* `BorderedFloer.CurveTwist.isHomotopyEquivalent_twist_sumTypeD`
* `BorderedFloer.CurveTwist.isHomotopyEquivalent_sumTypeD`
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification CurveUniqueness

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {G G' : κ → Type*} [∀ c, Fintype (G c)]
  [∀ c, DecidableEq (G c)] [∀ c, Fintype (G' c)] [∀ c, DecidableEq (G' c)]

/-- The sum of finitely many type D structures. -/
def sumTypeD (N : ∀ c, TypeD (G c)) : TypeD ((c : κ) × G c) where
  idem x := (N x.1).idem x.2
  δ := Matrix.blockDiagonal' fun c => (N c).δ
  idem_mul_δ_mul_idem := by
    rintro ⟨c, x⟩ ⟨d, y⟩
    rcases eq_or_ne c d with rfl | hcd
    · simp [(N c).idem_mul_δ_mul_idem]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hcd]
  δ_mul_δ := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [TypeD.δ_mul_δ]
    exact Matrix.blockDiagonal'_zero

/-- A family of compatible matrices is compatible with the sums. -/
theorem isCompatible_blockDiagonal' {N : ∀ c, TypeD (G c)} {N' : ∀ c, TypeD (G' c)}
    {f : ∀ c, Matrix (G c) (G' c) TorusAlgebra} (hf : ∀ c, (N c).IsCompatible (N' c) (f c)) :
    (sumTypeD N).IsCompatible (sumTypeD N') (Matrix.blockDiagonal' f) := by
  rintro ⟨c, x⟩ ⟨d, y⟩
  rcases eq_or_ne c d with rfl | hcd
  · simpa [sumTypeD] using hf c x y
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hcd]

/-- The identity of a sum. -/
theorem idMatrix_sumTypeD (N : ∀ c, TypeD (G c)) :
    (sumTypeD N).idMatrix = Matrix.blockDiagonal' fun c => (N c).idMatrix :=
  (Matrix.blockDiagonal'_diagonal fun c x => ι ((N c).idem x)).symm

/-- Sums of homotopy equivalent structures are homotopy equivalent. -/
theorem isHomotopyEquivalent_sumTypeD {N : ∀ c, TypeD (G c)} {N' : ∀ c, TypeD (G' c)}
    (h : ∀ c, (N c).IsHomotopyEquivalent (N' c)) :
    (sumTypeD N).IsHomotopyEquivalent (sumTypeD N') := by
  choose f g p q hf hg hp hq h₁ h₂ h₃ h₄ using h
  refine ⟨_, _, _, _, isCompatible_blockDiagonal' hf, isCompatible_blockDiagonal' hg,
    isCompatible_blockDiagonal' hp, isCompatible_blockDiagonal' hq, ?_, ?_, ?_, ?_⟩
  · simp only [sumTypeD, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
    rw [← Matrix.blockDiagonal'_zero]; exact congrArg _ (funext h₁)
  · simp only [sumTypeD, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
    rw [← Matrix.blockDiagonal'_zero]; exact congrArg _ (funext h₂)
  · rw [idMatrix_sumTypeD]
    simp only [sumTypeD, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
    exact congrArg _ (funext h₃)
  · rw [idMatrix_sumTypeD]
    simp only [sumTypeD, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
    exact congrArg _ (funext h₄)

omit [Fintype κ] [∀ c, Fintype (G c)] [∀ c, DecidableEq (G c)] [∀ c, Fintype (G' c)]
  [∀ c, DecidableEq (G' c)] in
/-- The coefficient matrices of a sum. -/
theorem block_blockDiagonal' (f : ∀ c, Matrix (G c) (G' c) TorusAlgebra) (a b : Fin 4) :
    block (Matrix.blockDiagonal' f) a b = Matrix.blockDiagonal' fun c => block (f c) a b := by
  ext ⟨c, x⟩ ⟨d, y⟩
  rcases eq_or_ne c d with rfl | hcd
  · simp [block]
  · simp [block, Matrix.blockDiagonal'_apply_ne _ _ _ hcd]

/-- The twist commutes with sums. -/
theorem isHomotopyEquivalent_twist_sumTypeD (N : ∀ c, TypeD (G c)) :
    (twist (sumTypeD N)).IsHomotopyEquivalent (sumTypeD fun c => twist (N c)) := by
  let e : ((c : κ) × TwistGen (N c).idem) ≃ TwistGen (sumTypeD N).idem :=
    { toFun := fun u => match u with
        | ⟨c, .inl x⟩ => .inl ⟨c, x⟩
        | ⟨c, .inr r⟩ => .inr ⟨⟨c, r.1⟩, r.2⟩
      invFun := fun u => match u with
        | .inl x => ⟨x.1, .inl x.2⟩
        | .inr r => ⟨r.1.1, .inr ⟨r.1.2, r.2⟩⟩
      left_inv := by rintro ⟨c, x | r⟩ <;> rfl
      right_inv := by rintro (x | r) <;> rfl }
  refine CurveExistence.isHomotopyEquivalent_symm (isHomotopyEquivalent_of_renaming e
    (by rintro ⟨c, x | r⟩ <;> rfl) fun u v => ?_)
  have hD : ∀ a b, block (sumTypeD N).δ a b = Matrix.blockDiagonal' fun c => block (N c).δ a b :=
    fun a b => block_blockDiagonal' _ a b
  have hs₁ : ∀ x, e.symm (.inl x) = ⟨x.1, .inl x.2⟩ := fun _ => rfl
  have hs₂ : ∀ r, e.symm (.inr r) = ⟨r.1.1, .inr ⟨r.1.2, r.2⟩⟩ := fun _ => rfl
  have key : twistδ (sumTypeD N) =
      (Matrix.blockDiagonal' fun c => twistδ (N c)).submatrix e.symm e.symm := by
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · ext x y
      show _ = block (Matrix.blockDiagonal' fun c => twistδ (N c)) _ _ (e.symm x) (e.symm y)
      rw [block_blockDiagonal']
      simp only [twistδ, hD, block_ofParts_00, block_ofParts_11, block_ofParts_01,
        block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03,
        ← Matrix.blockDiagonal'_mul]
      rcases x with ⟨c, x⟩ | ⟨⟨c, x⟩, hx⟩ <;> rcases y with ⟨d, y⟩ | ⟨⟨d, y⟩, hy⟩ <;>
        simp only [hs₁, hs₂] <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          mul_transpose_incl_apply, incl_mul_apply, Matrix.zero_apply] <;>
        rcases eq_or_ne c d with rfl | hcd <;>
        simp (disch := assumption) only [Matrix.blockDiagonal'_apply_eq, Matrix.zero_apply,
          fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, mul_transpose_incl_apply,
          incl_mul_apply, Matrix.blockDiagonal'_apply_ne] <;>
        simp_all [incl, Sigma.ext_iff]
  show twistδ (sumTypeD N) (e u) (e v) = Matrix.blockDiagonal' (fun c => twistδ (N c)) u v
  rw [key, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]

end BorderedFloer.CurveTwist
