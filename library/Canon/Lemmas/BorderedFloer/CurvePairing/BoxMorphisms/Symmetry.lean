/-
The glued complex is symmetric in two nice structures and additive in the second one.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Glue
import Canon.Lemmas.BorderedFloer.CurveTwist.Sums

/-!
# Symmetry and additivity of gluing

Transposing the coefficient matrices exchanges the two structures of a glued complex when both are
nice, and the complex with a sum is the product of the complexes with the summands.

## Main statements

* `BorderedFloer.CurvePairing.finrank_glueHomology_comm`: symmetry.
* `BorderedFloer.CurvePairing.finrank_glueHomology_sumTypeD`: additivity.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open Matrix TorusAlgebra CurveClassification CurveTwist

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- The transposed pairs of generators. -/
def idemPairsTranspose {m n : Type*} (i : m → ZMod 2) (j : n → ZMod 2) :
    idemPairs i j ≃ₗ[ZMod 2] idemPairs j i where
  toFun f := ⟨f.1ᵀ, fun x y h => f.2 y x (Ne.symm h)⟩
  invFun f := ⟨f.1ᵀ, fun x y h => f.2 y x (Ne.symm h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Gluing two nice structures is symmetric.** -/
theorem finrank_glueHomology_comm {N : TypeD G} {X : TypeD G'} (hN : IsNice N) (hX : IsNice X) :
    Module.finrank (ZMod 2) (homology (glueDiff N X)) =
      Module.finrank (ZMod 2) (homology (glueDiff X N)) := by
  refine finrank_homology_congr (idemPairsTranspose N.idem X.idem) _ _ fun f => Subtype.ext ?_
  show (glueTotal N X f.1)ᵀ = glueTotal X N f.1ᵀ
  simp only [glueTotal, glueMap, innerDiff, LinearMap.coe_mk, AddHom.coe_mk, hN.block_02,
    hN.block_13, hN.block_03, hX.block_02, hX.block_13, hX.block_03, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_zero, Matrix.mul_assoc, add_zero]
  abel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ c, Fintype (F c)]
  [∀ c, DecidableEq (F c)]

omit [∀ c, DecidableEq (F c)] in
/-- A matrix times a block diagonal one, in one block of columns. -/
theorem mul_blockDiagonal'_apply {m : Type*} (f : Matrix m ((c : κ) × F c) (ZMod 2))
    (M : ∀ c, Matrix (F c) (F c) (ZMod 2)) (x : m) (c : κ) (a : F c) :
    (f * Matrix.blockDiagonal' M) x ⟨c, a⟩ =
      ((Matrix.of fun x a => f x ⟨c, a⟩) * M c : Matrix m (F c) (ZMod 2)) x a := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.mul_apply,
    Finset.sum_eq_single c (fun d _ hd => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hd])
      (by simp)]
  simp

/-- The pairs with a sum, by the summands. -/
def idemPairsSigma {m : Type*} (i : m → ZMod 2) (j : ∀ c, F c → ZMod 2) :
    idemPairs i (fun y : (c : κ) × F c => j y.1 y.2) ≃ₗ[ZMod 2] ∀ c, idemPairs i (j c) where
  toFun f c := ⟨Matrix.of fun x a => f.1 x ⟨c, a⟩, fun x a h => f.2 x ⟨c, a⟩ h⟩
  invFun u := ⟨Matrix.of fun x y => (u y.1).1 x y.2, fun x y h => (u y.1).2 x y.2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Gluing is additive in the second structure.** -/
theorem finrank_glueHomology_sumTypeD (N : TypeD G) (M : ∀ c, TypeD (F c)) :
    Module.finrank (ZMod 2) (homology (glueDiff N (sumTypeD M))) =
      ∑ c, Module.finrank (ZMod 2) (homology (glueDiff N (M c))) := by
  refine finrank_homology_pi (idemPairsSigma N.idem fun c => (M c).idem) _ fun f c =>
    Subtype.ext (Matrix.ext fun x a => ?_)
  let S (g : Matrix G ((c : κ) × F c) (ZMod 2)) : Matrix G (F c) (ZMod 2) :=
    Matrix.of fun z b => g z ⟨c, b⟩
  show S (glueTotal N (sumTypeD M) f.1) x a = glueTotal N (M c) (S f.1) x a
  refine congrFun (congrFun ?_ x) a
  have hA : ∀ (A : Matrix G G (ZMod 2)) g, S (A * g) = A * S g := fun _ _ => rfl
  have hadd : ∀ g g', S (g + g') = S g + S g' := fun _ _ => rfl
  have hB : ∀ g k l, S (g * block (sumTypeD M).δ k l) = S g * block (M c).δ k l := fun g k l =>
    Matrix.ext fun z b => by
      show (g * block (Matrix.blockDiagonal' fun c => (M c).δ) k l) z ⟨c, b⟩ = _
      rw [block_blockDiagonal']
      exact mul_blockDiagonal'_apply g _ z c b
  simp only [glueTotal, glueMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, hA, hadd, hB]
  rfl

end BorderedFloer.CurvePairing
