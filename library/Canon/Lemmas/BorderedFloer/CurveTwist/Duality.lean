/-
The duality of type D structures that reverses the arrows.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Sums
import Canon.Lemmas.BorderedFloer.CurveTwist.WordArcs

/-!
# Duality

The anti-automorphism of the torus algebra that reverses the order of the sides exchanges the
idempotents and turns a type D structure with the arrows reversed into one again.  On words it
exchanges the two directions and replaces a local system by its inverse transpose.

## Main definitions

* `BorderedFloer.CurveTwist.dual`: the dual structure.

## Main results

* `BorderedFloer.CurveTwist.isHomotopyEquivalent_dual`: invariance.
* `BorderedFloer.CurveTwist.dualMatrix_wordArrows`: the dual of a word.
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification CurveUniqueness CurvePairing

variable {G G' G'' : Type*}

/-- The transpose with the order of the sides reversed. -/
def dualMatrix (f : Matrix G G' TorusAlgebra) : Matrix G' G TorusAlgebra :=
  ofParts (block f 1 1)ᵀ (block f 0 0)ᵀ (block f 2 3)ᵀ (block f 1 2)ᵀ (block f 0 1)ᵀ
    (block f 1 3)ᵀ (block f 0 2)ᵀ (block f 0 3)ᵀ

/-- The coefficient matrices of a dual. -/
theorem block_dualMatrix (f : Matrix G G' TorusAlgebra) (a b : Fin 4) :
    block (dualMatrix f) a b = (block f (Fin.rev b) (Fin.rev a))ᵀ := by
  rcases lt_or_ge b a with h | h
  · rw [block_eq_zero_of_lt _ h, block_eq_zero_of_lt _ (Fin.rev_lt_rev.2 h), Matrix.transpose_zero]
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd h (by decide)
      | simp [dualMatrix, block_22, block_33, show Fin.rev (0 : Fin 4) = 3 from rfl,
          show Fin.rev (1 : Fin 4) = 2 from rfl, show Fin.rev (2 : Fin 4) = 1 from rfl,
          show Fin.rev (3 : Fin 4) = 0 from rfl]

/-- The dual of a product is the product of the duals in the other order. -/
theorem dualMatrix_mul [Fintype G'] (f : Matrix G G' TorusAlgebra)
    (g : Matrix G' G'' TorusAlgebra) :
    dualMatrix (f * g) = dualMatrix g * dualMatrix f := by
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [dualMatrix, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
      block_mul_02, block_mul_13, block_mul_03, block_ofParts_00, block_ofParts_11,
      block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13,
      block_ofParts_03, Matrix.transpose_add, Matrix.transpose_mul] <;> abel

/-- The dual is additive. -/
theorem dualMatrix_add (f g : Matrix G G' TorusAlgebra) :
    dualMatrix (f + g) = dualMatrix f + dualMatrix g := by
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [dualMatrix]

/-- The dual of zero is zero. -/
theorem dualMatrix_zero : dualMatrix (0 : Matrix G G' TorusAlgebra) = 0 := by
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [dualMatrix]

variable [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- The dual of a compatible matrix is compatible with the exchanged idempotents. -/
theorem isSupported_dualMatrix {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    (hf : N.IsCompatible N' f) (a b : Fin 4) :
    IsSupported (fun y => N'.idem y + 1) (fun x => N.idem x + 1) (sideIdem a) (sideIdem b)
      (block (dualMatrix f) a b) := fun y x h => by
  rw [block_dualMatrix, Matrix.transpose_apply] at h
  obtain ⟨hx, hy⟩ := idem_of_block_ne_zero hf h
  have key : ∀ s : Fin 4, sideIdem (Fin.rev s) + 1 = sideIdem s := by decide
  exact ⟨by show N'.idem y + 1 = _; rw [hy, key], by show N.idem x + 1 = _; rw [hx, key]⟩

/-- The dual type D structure. -/
def dual (N : TypeD G) : TypeD G where
  idem x := N.idem x + 1
  δ := dualMatrix N.δ
  idem_mul_δ_mul_idem := ι_mul_mul_ι_of_isSupported (isSupported_dualMatrix isCompatible_δ)
  δ_mul_δ := by rw [← dualMatrix_mul, N.δ_mul_δ, dualMatrix_zero]

/-- The dual of the identity is the identity. -/
theorem dualMatrix_idMatrix (N : TypeD G) : dualMatrix N.idMatrix = (dual N).idMatrix := by
  have hblock : ∀ a b, block (dualMatrix N.idMatrix) a b = block (dual N).idMatrix a b :=
    fun a b => by
      rw [block_dualMatrix, show N.idMatrix = Matrix.diagonal fun x => ι (N.idem x) from rfl,
        show (dual N).idMatrix = Matrix.diagonal fun x => ι (N.idem x + 1) from rfl,
        block_diagonal_ι, block_diagonal_ι, Matrix.diagonal_transpose]
      refine congrArg Matrix.diagonal (funext fun x => if_congr ?_ rfl rfl)
      generalize N.idem x = z
      revert a b z
      decide
  exact matrix_ext (hblock _ _) (hblock _ _) (hblock _ _) (hblock _ _) (hblock _ _) (hblock _ _)
    (hblock _ _) (hblock _ _)

/-- **Duality respects homotopy equivalence.** -/
theorem isHomotopyEquivalent_dual {N : TypeD G} {N' : TypeD G'} (h : N.IsHomotopyEquivalent N') :
    (dual N).IsHomotopyEquivalent (dual N') := by
  obtain ⟨f, g, p, q, hf, hg, hp, hq, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨dualMatrix g, dualMatrix f, dualMatrix p, dualMatrix q,
    ι_mul_mul_ι_of_isSupported (isSupported_dualMatrix hg),
    ι_mul_mul_ι_of_isSupported (isSupported_dualMatrix hf),
    ι_mul_mul_ι_of_isSupported (isSupported_dualMatrix hp),
    ι_mul_mul_ι_of_isSupported (isSupported_dualMatrix hq), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dual, ← dualMatrix_mul, ← dualMatrix_add]
  · rw [add_comm, h₂, dualMatrix_zero]
  · rw [add_comm, h₁, dualMatrix_zero]
  · rw [h₃, dualMatrix_add, dualMatrix_add, dualMatrix_idMatrix]
    simp only [dual]
    abel
  · rw [h₄, dualMatrix_add, dualMatrix_add, dualMatrix_idMatrix]
    simp only [dual]
    abel

/-- A sum dualises to the sum of the duals. -/
theorem isHomotopyEquivalent_dual_sumTypeD {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : κ → Type*} [∀ c, Fintype (F c)] [∀ c, DecidableEq (F c)] (N : ∀ c, TypeD (F c)) :
    (dual (sumTypeD N)).IsHomotopyEquivalent (sumTypeD fun c => dual (N c)) := by
  refine isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun _ => rfl) fun x y => ?_
  have key : dualMatrix (Matrix.blockDiagonal' fun c => (N c).δ) =
      Matrix.blockDiagonal' fun c => dualMatrix (N c).δ := by
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [dualMatrix, block_blockDiagonal', Matrix.blockDiagonal'_transpose]
  exact (congrFun (congrFun key x) y).symm

variable {k n : ℕ} {w : Fin (k + 1) → ZMod 4}

/-- Exchanging the two directions keeps words reduced. -/
theorem isReducedWord_exchange (hw : IsReducedWord w) : IsReducedWord fun i => 1 - w i := by
  intro i h
  refine hw i ?_
  have key : ∀ a b : ZMod 4, 1 - b = 1 - a + 2 → b = a + 2 := by decide
  exact key _ _ h

/-- **The dual of a word has the two directions exchanged and the inverse transposed local
system.** -/
theorem dualMatrix_wordArrows (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) :
    dualMatrix (wordArrows w Φ) =
      wordArrows (fun i => 1 - w i) (transposeUnit Φ⁻¹) := by
  have hin : ∀ (d : ZMod 4) (a : Fin 4), Fin.rev a = inSide d ↔ a = inSide (1 - d) := by decide
  have hout : ∀ (d : ZMod 4) (a : Fin 4), Fin.rev a = outSide d ↔ a = outSide (1 - d) := by decide
  have hA : ∀ i : Fin (k + 1), arcMatrix (transposeUnit Φ⁻¹) i =
      transposeUnit (arcMatrix Φ i)⁻¹ := fun i => by
    unfold arcMatrix
    split_ifs
    · rfl
    · rw [inv_one]; exact Units.ext Matrix.transpose_one.symm
  have h : ∀ a b, block (dualMatrix (wordArrows w Φ)) a b =
      block (wordArrows (fun i => 1 - w i) (transposeUnit Φ⁻¹)) a b := fun a b => by
    rw [block_dualMatrix]
    ext x y
    simp only [block, Matrix.transpose_apply, Matrix.map_apply, coe_wordArrows hw,
      coe_wordArrows (isReducedWord_exchange hw)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine if_congr ?_ ?_ rfl
      · rw [hout, hin, Fin.rev_lt_rev]
        tauto
      · rw [hA]; rfl
    · refine if_congr ?_ ?_ rfl
      · rw [hout, hin, Fin.rev_lt_rev]
        tauto
      · rw [hA]
        show _ = ((transposeUnit (arcMatrix Φ i)⁻¹)⁻¹).1 y.2 x.2
        exact (congrArg (fun M : GL (Fin n) (ZMod 2) => M.1 x.2 y.2) (inv_inv (arcMatrix Φ i))).symm
  exact matrix_ext (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _)

end BorderedFloer.CurveTwist
